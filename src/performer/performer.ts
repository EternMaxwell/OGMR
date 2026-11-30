/**
 * The OGMR Performer: one target-independent runtime for every world.
 * It knows nothing about any engine or about what concepts *mean*; it routes energy through the
 * spell structure and talks to the world only through the Adapter port.
 */
import { canonicalizeMagic } from '../format/canonical.ts';
import { MinHeap } from '../util/heap.ts';
import type { LexiconRegistry } from '../format/lexicon.ts';
import type { Route, SenseRoute } from '../format/resolve.ts';
import { CARRIER_OVERHEAD, DEFAULT_LIMITS, INSTANT, QUANTUM, childSlot, joinFactor, senseStrength, type Role, type SafetyLimits } from '../format/spec.ts';
import type { Cast, Channel, ConceptRef, EmitNode, Magic, ModifierDecl, ModifyNode, ReactNode, RelayNode, SpellNode, CarrierNode } from '../format/types.ts';
import { clamp, finiteOr } from '../util/math.ts';
import { add, addScaled, cross, dot, isFiniteVec, len, norm, perpendicular, rejectFrom, rotate, scale, sub, type Vec3, ZERO } from '../util/vec.ts';
import { BindingPlan } from './binding.ts';
import { regionVolume } from './kit.ts';
import { Ledger } from './ledger.ts';
import type { Adapter, CarrierHandle, CarrierState, Hit, ModifierApplication, ModifierHandle, Region, WorldCapabilities } from './port.ts';

export interface PerformerEvent {
  run: number;
  t: number;
  type: 'activate' | 'fire' | 'carrier-spawn' | 'carrier-contact' | 'carrier-end' | 'modifier-apply' | 'modifier-revoke' | 'arrive' | 'join' | 'join-timeout' | 'done' | 'cancel';
  spell?: number;
  /** Complete-tree slot of the node in its spell, so a host can look the node up for presentation. */
  slot?: number;
  /** The instance (carrier, emitter, modifier or react) the event concerns, as in `MagicRun.view()`. */
  id?: number;
  role?: Role;
  pos?: Vec3;
  /** The frame's forward direction, on activations (where a cone points). */
  forward?: Vec3;
  energy?: number;
  /** On `arrive`: the port the energy left (a link's source), so hosts can show the wiring at work. */
  from?: { spell: number; port: number };
  detail?: string;
}

/**
 * What a run has in flight right now: a read-only snapshot for hosts to present the magic (draw a
 * projectile, an area, a ward). Positions are world positions; ids are stable for an instance's life,
 * so a host can match visuals from frame to frame. `spell` and `slot` locate the node in `run.magic`.
 */
export interface RunView {
  t: number;
  carriers: Array<{ id: number; spell: number; slot: number; pos: Vec3; vel: Vec3; radius: number; native: boolean; held: number }>;
  /** `parts`: the world concepts it delivers, each with its sign (-1: a negative amount, such as cooling) and share. */
  emitters: Array<{ id: number; spell: number; slot: number; pos: Vec3; forward: Vec3; radius: number; coneCos: number; parts: Array<{ concept: ConceptRef; sign: number; share: number }>; rate: number; remaining: number; emulated: boolean }>;
  modifiers: Array<{ id: number; spell: number; slot: number; pos: Vec3; forward: Vec3; radius: number; coneCos: number; concept: ConceptRef; strength: number; remaining: number; endsAt: number }>;
  reacts: Array<{ id: number; spell: number; slot: number; pos: Vec3; forward: Vec3; radius: number; coneCos: number; trigger: ReactNode['trigger']; ready: number; remaining: number; endsAt: number }>;
  joins: Array<{ spell: number; pos: Vec3; held: number; arrivals: number }>;
}

export interface PerformerOptions {
  registry: LexiconRegistry;
  adapter: Adapter;
  limits?: Partial<SafetyLimits>;
  onEvent?: (e: PerformerEvent) => void;
}

export interface RunStats {
  activations: number;
  deliveries: number;
  fires: number;
  carriersSpawned: number;
  maxCarriersAlive: number;
  modifiersApplied: number;
  modifiersRevoked: number;
  /** Modifiers approximated by deliveries (R10) because the world cannot apply them. */
  modifiersEmulated: number;
  adapterErrors: number;
  limitHits: number;
}

export interface MagicRun {
  readonly id: number;
  readonly magic: Magic;
  readonly plan: BindingPlan;
  readonly ledger: Ledger;
  readonly done: boolean;
  readonly cancelled: boolean;
  /** Seconds since cast. */
  readonly t: number;
  readonly stats: RunStats;
  /** Largest relative ledger imbalance observed at any tick (should be ~1e-12). */
  readonly maxImbalance: number;
  held(): number;
  /** What is in flight now, for presentation. */
  view(): RunView;
}

interface Frame {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
  /** The body a carrier struck, for frames born at a contact: senses can target it alone. */
  subject?: unknown;
}

/** A child held by a carrier until its moment comes. `per` is what one contact fires. */
interface HeldChild {
  node: SpellNode;
  energy: number;
  per: number;
}

interface CarrierInst {
  id: number;
  spell: number;
  slot: number;
  pos: Vec3;
  vel: Vec3;
  radius: number;
  gravityScale: number;
  accel: number;
  steer: number;
  range: number;
  seek: ConceptRef | null;
  restitution: number;
  bouncesLeft: number;
  piercesLeft: number;
  endAt: number;
  alive: boolean;
  lastForward: Vec3;
  normal: Vec3;
  endFrame: Frame | null;
  endChildren: HeldChild[];
  expireChildren: HeldChild[];
  contactChildren: HeldChild[];
  /** Realised carrier modifiers (native carriers only): energy spent over the carrier's life. */
  mods: Array<{ target: ConceptRef; energy: number; rate: number; sign: number }>;
  /** Bodies this carrier will not strike again (pierced, or the one it was launched from). */
  ignore: unknown[];
  /** Handle of a native carrier, or null when the Performer simulates it. */
  native: CarrierHandle | null;
}

type FrameSrc = { frame: Frame } | { carrier: CarrierInst };

interface Pending {
  at: number;
  seq: number;
  spell: number;
  node: SpellNode;
  src: FrameSrc;
  energy: number;
}

interface Part {
  target: ConceptRef;
  frac: number;
  sign: number;
}

/** Where and how a delivery lands: an emit node, or the region of an emulated modifier. */
interface Shape {
  radius: number;
  coneCos: number;
  falloff: number;
  dir: readonly [number, number, number];
  bias?: Vec3;
}

interface EmitterInst {
  id: number;
  spell: number;
  slot: number;
  /** An emulated modifier (R10) rather than an emit node. */
  emulated: boolean;
  shape: Shape;
  src: FrameSrc;
  parts: Part[];
  remaining: number;
  rate: number;
  born: number;
  duration: number;
  growth: number;
}

interface ModifierInst {
  id: number;
  spell: number;
  slot: number;
  handle: ModifierHandle;
  target: ConceptRef;
  strength: number;
  energy: number;
  rate: number;
  endAt: number;
  pos: Vec3;
  region: Region;
}

interface ReactInst {
  id: number;
  spell: number;
  slot: number;
  node: ReactNode;
  src: FrameSrc;
  e0: number;
  remaining: number;
  endAt: number;
  /**
   * Readiness in [0, 1]. It recharges at 1/cooldown per second. When it is full (or the watch ends)
   * and the trigger has strength s > 0, a fire spends everything above the floor 1 - s (at most 1)
   * and delivers s x spent of perFire. A full-strength trigger therefore fires perFire once per
   * cooldown; under any constant trigger the energy rate is exactly s x perFire / cooldown, whatever
   * the tick rate; and the final evaluation makes fire counts continuous in duration / cooldown.
   */
  ready: number;
  /** Time up to which readiness has been recharged. */
  lastT: number;
  sense: SenseRoute | null;
}

interface JoinState {
  arrivals: Set<string>;
  /** Energy that has arrived, before the fade. Held energy is raw x scale. */
  raw: number;
  /** Current joinFactor of this join (1 while young, fading to 0 at its lifetime). */
  scale: number;
  pos: Vec3;
  vel: Vec3;
  fwd: Vec3;
  normal: Vec3;
  firstAt: number;
}

const GOLDEN = Math.PI * (3 - Math.sqrt(5));

/** Where a frame source is now: a fixed frame, a live carrier, or where a carrier ended. */
function frameAt(src: FrameSrc): Frame {
  if ('frame' in src) return src.frame;
  const c = src.carrier;
  if (!c.alive && c.endFrame) return c.endFrame;
  return { pos: c.pos, vel: c.vel, forward: norm(c.vel, c.lastForward), normal: c.normal };
}

/** An emitter's region radius now: growth moves it geometrically from radius to radius x growth. */
function grownRadius(em: EmitterInst, t: number): number {
  return em.growth === 1 ? em.shape.radius : em.shape.radius * em.growth ** clamp((t - em.born) / em.duration, 0, 1);
}

/** Map a normalised strength in [-1,1] onto a modifier's algebra. */
export function modifierValue(d: ModifierDecl, s: number): number {
  const [lo, hi] = d.bounds;
  const n = d.neutral;
  if (d.algebra === 'multiplicative') return s >= 0 ? n * (hi / n) ** s : n * (lo / n) ** -s;
  return n + (s >= 0 ? s * (hi - n) : -s * (lo - n));
}

class Run implements MagicRun {
  readonly id: number;
  readonly magic: Magic;
  readonly plan: BindingPlan;
  readonly ledger: Ledger;
  readonly source: unknown;
  readonly origin: Vec3;
  readonly planeNormal: Vec3 | null;
  readonly eps: number;
  readonly slotOf = new Map<SpellNode, number>();
  readonly incoming = new Map<number, Set<string>>();
  readonly out = new Map<string, Array<{ to: number; weight: number }>>();
  readonly stats: RunStats = {
    activations: 0,
    deliveries: 0,
    fires: 0,
    carriersSpawned: 0,
    maxCarriersAlive: 0,
    modifiersApplied: 0,
    modifiersRevoked: 0,
    modifiersEmulated: 0,
    adapterErrors: 0,
    limitHits: 0,
  };
  t = 0;
  done = false;
  cancelled = false;
  maxImbalance = 0;
  /** Scheduled activations, by (time, insertion order); `queued` is the energy they hold. */
  readonly queue = new MinHeap<Pending>((a, b) => a.at < b.at || (a.at === b.at && a.seq < b.seq));
  queued = 0;
  carriers: CarrierInst[] = [];
  emitters: EmitterInst[] = [];
  modifiers: ModifierInst[] = [];
  reacts: ReactInst[] = [];
  joins = new Map<number, JoinState>();
  tickActivations = 0;
  tickDeliveries = 0;
  nextInstance = 1;

  constructor(id: number, magic: Magic, plan: BindingPlan, budget: number, cast: Cast, dims: 2 | 3, normal: Vec3) {
    this.id = id;
    this.magic = magic;
    this.plan = plan;
    this.ledger = new Ledger(budget);
    this.source = cast.source;
    this.origin = cast.origin;
    this.planeNormal = dims === 2 ? normal : null;
    this.eps = Math.max(budget * QUANTUM, 1e-12);
    magic.spells.forEach((s) => {
      const walk = (n: SpellNode, slot: number): void => {
        this.slotOf.set(n, slot);
        if (n.role === 'carrier' || n.role === 'react') n.children.forEach((c, k) => walk(c, childSlot(slot, k)));
      };
      if (s.root) walk(s.root, 0);
    });
    // The magic's wiring: what leaves each port, and the edges into each spell (for 'all' joins).
    for (const l of magic.links) {
      const key = `${l.from.spell}:${l.from.port}`;
      const out = this.out.get(key) ?? [];
      out.push({ to: l.to, weight: l.weight });
      this.out.set(key, out);
      const set = this.incoming.get(l.to) ?? new Set<string>();
      set.add(key);
      this.incoming.set(l.to, set);
    }
  }

  flatV(v: Vec3): Vec3 {
    return this.planeNormal ? rejectFrom(v, this.planeNormal) : v;
  }
  flatP(p: Vec3): Vec3 {
    return this.planeNormal ? sub(p, scale(this.planeNormal, dot(sub(p, this.origin), this.planeNormal))) : p;
  }

  held(): number {
    let h = this.queued;
    for (const c of this.carriers) if (c.alive) for (const e of [...c.endChildren, ...c.expireChildren, ...c.contactChildren, ...c.mods]) h += e.energy;
    for (const e of this.emitters) h += e.remaining;
    for (const m of this.modifiers) h += m.energy;
    for (const r of this.reacts) h += r.remaining;
    for (const j of this.joins.values()) h += j.raw * j.scale;
    return h;
  }

  view(): RunView {
    const held = (c: CarrierInst): number => [...c.endChildren, ...c.expireChildren, ...c.contactChildren, ...c.mods].reduce((s, e) => s + e.energy, 0);
    return {
      t: this.t,
      carriers: this.carriers.filter((c) => c.alive).map((c) => ({ id: c.id, spell: c.spell, slot: c.slot, pos: c.pos, vel: c.vel, radius: c.radius, native: c.native !== null, held: held(c) })),
      emitters: this.emitters.map((em) => {
        const f = frameAt(em.src);
        return {
          id: em.id, spell: em.spell, slot: em.slot, pos: f.pos, forward: f.forward, radius: grownRadius(em, this.t), coneCos: em.shape.coneCos,
          parts: em.parts.map((p) => ({ concept: p.target, sign: p.sign < 0 ? -1 : 1, share: p.frac })), rate: em.rate, remaining: em.remaining, emulated: em.emulated,
        };
      }),
      modifiers: this.modifiers.map((m) => ({
        id: m.id, spell: m.spell, slot: m.slot, pos: m.region.center, forward: m.region.forward, radius: m.region.radius, coneCos: m.region.coneCos,
        concept: m.target, strength: m.strength, remaining: m.energy, endsAt: m.endAt,
      })),
      reacts: this.reacts.map((r) => {
        const f = frameAt(r.src);
        return { id: r.id, spell: r.spell, slot: r.slot, pos: f.pos, forward: f.forward, radius: r.node.radius, coneCos: r.node.coneCos, trigger: r.node.trigger, ready: r.ready, remaining: r.remaining, endsAt: r.endAt };
      }),
      joins: [...this.joins].map(([spell, j]) => ({ spell, pos: j.pos, held: j.raw * j.scale, arrivals: j.arrivals.size })),
    };
  }
}

export class Performer {
  readonly caps: WorldCapabilities;
  readonly limits: SafetyLimits;
  private readonly reg: LexiconRegistry;
  private readonly adapter: Adapter;
  private readonly onEvent: ((e: PerformerEvent) => void) | undefined;
  private readonly runs: Run[] = [];
  private nextId = 1;
  private seq = 0;
  private readonly gravity: Vec3;

  constructor(opts: PerformerOptions) {
    this.reg = opts.registry;
    this.adapter = opts.adapter;
    this.onEvent = opts.onEvent;
    // Hosts may tighten limits but never loosen them past the spec defaults.
    const l = { ...DEFAULT_LIMITS };
    for (const [k, v] of Object.entries(opts.limits ?? {}) as Array<[keyof SafetyLimits, number]>)
      if (Number.isFinite(v) && v >= 0) l[k] = Math.min(v, DEFAULT_LIMITS[k]);
    this.limits = l;
    this.caps = this.adapter.capabilities();
    this.gravity = isFiniteVec(this.caps.gravity) ? this.caps.gravity : ZERO;
  }

  get busy(): boolean {
    return this.runs.some((r) => !r.done);
  }

  /** Project, canonicalise and start a magic. Only an explicit lexicon pin mismatch is refused. */
  perform(input: unknown, cast: Cast): MagicRun {
    const magic = canonicalizeMagic(input, this.reg);
    for (const [id, h] of Object.entries(magic.pins ?? {}))
      if (this.reg.hash(id) !== h) throw new Error(`lexicon pin mismatch for '${id}': magic was authored against a different version`);
    const budget = clamp(finiteOr(cast.budget, 0), 0, this.limits.maxBudget);
    const origin: Vec3 = isFiniteVec(cast.origin) ? cast.origin : ZERO;
    let forward = norm(isFiniteVec(cast.forward) ? cast.forward : [1, 0, 0]);
    let normal = norm(isFiniteVec(cast.normal) ? cast.normal : [0, 0, 1], perpendicular(forward));
    normal = norm(rejectFrom(normal, forward), perpendicular(forward));
    if (this.caps.dims === 2) forward = norm(rejectFrom(forward, normal), perpendicular(normal));
    const plan = new BindingPlan(this.reg, this.caps).prepare(magic);
    const run = new Run(this.nextId++, magic, plan, budget, { ...cast, origin }, this.caps.dims, normal);
    const frame: Frame = { pos: origin, vel: ZERO, forward, normal };
    let used = 0;
    magic.spells.forEach((s, i) => {
      const e = budget * (magic.entry[i] ?? 0);
      used += magic.entry[i] ?? 0;
      if (s.root) this.schedule(run, i, s.root, { frame }, e);
      else run.ledger.dissipate('empty-spell', e);
    });
    run.ledger.dissipate('entry-sink', budget * (1 - used));
    this.runs.push(run);
    this.drain(run); // zero-onset entries take effect at t = 0
    this.finishTick(run);
    return run;
  }

  tick(dtIn: number): void {
    const dt = clamp(finiteOr(dtIn, 0), 0, 1);
    for (const run of this.runs) if (!run.done) this.step(run, dt);
    for (let i = this.runs.length - 1; i >= 0; i--) if (this.runs[i]!.done) this.runs.splice(i, 1);
  }

  cancel(handle: MagicRun): void {
    const run = this.runs.find((r) => r.id === handle.id);
    if (run && !run.done) this.abort(run, 'cancelled');
  }

  // ---- scheduling ------------------------------------------------------------------------

  private emit(run: Run, e: Omit<PerformerEvent, 'run' | 't'>): void {
    this.onEvent?.({ run: run.id, t: run.t, ...e });
  }

  private schedule(run: Run, spell: number, node: SpellNode, src: FrameSrc, energy: number): void {
    if (!(energy > 0)) return;
    run.queue.push({ at: run.t + node.onset, seq: this.seq++, spell, node, src, energy });
    run.queued += energy;
  }

  private frameOf(_run: Run, src: FrameSrc): Frame {
    return frameAt(src);
  }

  private hostDead(src: FrameSrc): boolean {
    return 'carrier' in src && !src.carrier.alive;
  }

  private step(run: Run, dt: number): void {
    run.t += dt;
    run.tickActivations = 0;
    run.tickDeliveries = 0;
    this.drain(run);
    this.updateCarriers(run, dt);
    this.drain(run);
    this.updateEmitters(run, dt);
    this.updateModifiers(run, dt);
    this.updateReacts(run);
    this.drain(run);
    this.joinTimeouts(run);
    if (run.t >= this.limits.maxDuration) this.abort(run, 'max-duration');
    this.finishTick(run);
  }

  private finishTick(run: Run): void {
    const imb = run.ledger.imbalance(run.held());
    if (imb > run.maxImbalance) run.maxImbalance = imb;
    if (
      !run.done &&
      run.queue.size === 0 &&
      run.emitters.length === 0 &&
      run.modifiers.length === 0 &&
      run.reacts.length === 0 &&
      run.joins.size === 0 &&
      !run.carriers.some((c) => c.alive)
    ) {
      run.done = true;
      this.emit(run, { type: 'done' });
    }
  }

  private drain(run: Run): void {
    while (run.queue.size && run.queue.peek()!.at <= run.t + 1e-9) {
      const p = run.queue.pop()!;
      run.queued = run.queue.size ? run.queued - p.energy : 0;
      if (++run.tickActivations > this.limits.maxActivationsPerTick) {
        run.stats.limitHits++;
        run.ledger.dissipate('limit:activations', p.energy);
        continue;
      }
      this.activate(run, p);
    }
  }

  private processes(run: Run): number {
    return run.emitters.length + run.modifiers.length + run.reacts.length;
  }

  private activate(run: Run, p: Pending): void {
    if (p.energy < run.eps) {
      run.ledger.dissipate('quantum', p.energy);
      return;
    }
    run.stats.activations++;
    const frame = this.frameOf(run, p.src);
    this.emit(run, { type: 'activate', spell: p.spell, slot: run.slotOf.get(p.node), role: p.node.role, pos: frame.pos, forward: frame.forward, energy: p.energy });
    switch (p.node.role) {
      case 'emit':
        return this.startEmit(run, p, p.node, frame);
      case 'modify':
        return this.startModify(run, p, p.node, frame);
      case 'carrier':
        return this.spawnCarriers(run, p, p.node, frame);
      case 'react':
        return this.startReact(run, p, p.node);
      case 'relay':
        return this.relay(run, p, p.node, frame);
    }
  }

  // ---- emit ------------------------------------------------------------------------------

  private startEmit(run: Run, p: Pending, node: EmitNode, frame: Frame): void {
    const parts: Part[] = [];
    let wsum = 0;
    let routed = 0;
    for (const ch of node.channels) {
      wsum += ch.weight;
      const res = run.plan.route(ch.concept);
      for (const r of res.routes) parts.push({ target: r.target, frac: ch.weight * r.weight, sign: ch.value * r.sign });
      routed += ch.weight * res.efficiency;
      run.ledger.dissipate('unsupported', p.energy * ch.weight * (1 - res.efficiency));
    }
    run.ledger.dissipate('channel-sink', p.energy * (1 - wsum));
    const live = p.energy * routed;
    if (!(routed > 0)) return;
    for (const part of parts) part.frac /= routed;
    if (node.duration <= INSTANT) return this.deliver(run, node, parts, live, frame);
    if (this.processes(run) >= this.limits.maxProcesses) {
      run.stats.limitHits++;
      return run.ledger.dissipate('limit:processes', live);
    }
    run.emitters.push({
      id: run.nextInstance++, spell: p.spell, slot: run.slotOf.get(node) ?? 0, emulated: false,
      shape: node, src: p.src, parts, remaining: live, rate: live / node.duration, born: run.t, duration: node.duration, growth: node.growth,
    });
  }

  private deliver(run: Run, node: Shape, parts: readonly Part[], essence: number, frame: Frame): void {
    const region: Region = { center: frame.pos, radius: node.radius, coneCos: node.coneCos, forward: frame.forward };
    for (const part of parts) {
      const e = essence * part.frac;
      if (!(e > 0)) continue;
      if (++run.tickDeliveries > this.limits.maxDeliveriesPerTick) {
        run.stats.limitHits++;
        run.ledger.dissipate('limit:deliveries', e);
        continue;
      }
      const cost = this.reg.costOf(part.target);
      const amount = (part.sign * e) / cost;
      let absorbed = 0;
      try {
        const rc = this.adapter.deliver({
          concept: part.target, amount, region, falloff: node.falloff, dir: node.dir, normal: frame.normal, source: run.source,
          ...(node.bias ? { bias: node.bias } : {}),
        });
        absorbed = clamp(finiteOr(rc?.absorbed, 0), 0, Math.abs(amount));
      } catch {
        run.stats.adapterErrors++;
      }
      run.stats.deliveries++;
      const ea = Math.min(e, absorbed * cost);
      run.ledger.deliver(part.target, ea, frame.pos, run.t, part.sign);
      run.ledger.dissipate('unabsorbed', e - ea);
    }
  }

  private updateEmitters(run: Run, dt: number): void {
    const keep: EmitterInst[] = [];
    for (const em of run.emitters) {
      if (this.hostDead(em.src)) {
        run.ledger.dissipate('host-ended', em.remaining);
        continue;
      }
      const chunk = Math.min(em.remaining, em.rate * dt);
      em.remaining -= chunk;
      // Growth: the radius moves geometrically from radius to radius x growth over the emission.
      const grown = em.growth === 1 ? em.shape : { ...em.shape, radius: grownRadius(em, run.t) };
      this.deliver(run, grown, em.parts, chunk, this.frameOf(run, em.src));
      if (em.remaining > run.eps * 1e-6) keep.push(em);
      else run.ledger.dissipate('quantum', em.remaining);
    }
    run.emitters = keep;
  }

  // ---- modify ----------------------------------------------------------------------------

  private startModify(run: Run, p: Pending, node: ModifyNode, frame: Frame): void {
    const region: Region = { center: frame.pos, radius: node.radius, coneCos: node.coneCos, forward: frame.forward };
    const volume = regionVolume(node.radius, node.coneCos);
    let wsum = 0;
    for (const ch of node.channels) {
      wsum += ch.weight;
      const eCh = p.energy * ch.weight;
      const res = run.plan.route(ch.concept);
      run.ledger.dissipate('unsupported', eCh * (1 - res.efficiency));
      for (const r of res.routes) {
        const e = eCh * r.weight;
        if (r.steps[0] === 'emulate') {
          this.startEmulation(run, p, node, frame, ch, r, e, volume);
          continue;
        }
        const decl = this.reg.energetic(r.target);
        if (!decl || decl.kind !== 'modifier' || !this.adapter.applyModifier) {
          run.ledger.dissipate('unsupported', e);
          continue;
        }
        const strength = clamp(ch.value * r.sign, -1, 1);
        const rate = decl.cost * Math.abs(strength) * volume;
        if (!(rate > 0) || this.processes(run) >= this.limits.maxProcesses) {
          if (rate > 0) run.stats.limitHits++;
          run.ledger.dissipate(rate > 0 ? 'limit:processes' : 'unused', e);
          continue;
        }
        const dur = Math.min(node.duration, e / rate);
        const used = rate * dur;
        run.ledger.dissipate('unused', e - used);
        let handle: ModifierHandle | null = null;
        try {
          handle = this.adapter.applyModifier({ concept: r.target, value: modifierValue(decl, strength), strength, region, source: run.source }) ?? null;
        } catch {
          run.stats.adapterErrors++;
        }
        if (handle === null) {
          run.ledger.dissipate('unabsorbed', used);
          continue;
        }
        run.stats.modifiersApplied++;
        const id = run.nextInstance++;
        const slot = run.slotOf.get(node) ?? 0;
        run.modifiers.push({ id, spell: p.spell, slot, handle, target: r.target, strength, energy: used, rate, endAt: run.t + dur, pos: frame.pos, region });
        this.emit(run, { type: 'modifier-apply', spell: p.spell, slot, id, pos: frame.pos, energy: used, detail: r.target });
      }
    }
    run.ledger.dissipate('channel-sink', p.energy * (1 - wsum));
  }

  /**
   * R10: a modifier this world cannot apply is approximated by continuous deliveries of a quantity.
   * It spends the same essence at the same rate, over the same region and time, as the native
   * modifier would. The signed strength flips the direction (vector quantities) or the amount.
   */
  private startEmulation(run: Run, p: Pending, node: ModifyNode, frame: Frame, ch: Channel, r: Route, e: number, volume: number): void {
    const asked = this.reg.energetic(ch.concept);
    const q = this.reg.energetic(r.target);
    const strength = clamp(ch.value, -1, 1);
    // The route carries r.weight of the essence, so it spends r.weight of the native rate: same duration.
    const rate = r.weight * (asked?.kind === 'modifier' ? asked.cost : Number.NaN) * Math.abs(strength) * volume;
    if (q?.kind !== 'quantity' || !r.dir || !(rate > 0)) return run.ledger.dissipate(rate > 0 ? 'unsupported' : 'unused', e);
    if (this.processes(run) >= this.limits.maxProcesses) {
      run.stats.limitHits++;
      return run.ledger.dissipate('limit:processes', e);
    }
    const dur = Math.min(node.duration, e / rate);
    const used = rate * dur;
    run.ledger.dissipate('unused', e - used);
    const s = (strength < 0 ? -1 : 1) * r.sign;
    const flip = q.vector ? s : 1;
    const down = norm(run.flatV(this.gravity), ZERO);
    const shape: Shape = {
      radius: node.radius, coneCos: node.coneCos, falloff: 0,
      dir: [flip * r.dir[0], flip * r.dir[1], flip * r.dir[2]],
      bias: scale(down, flip * r.dir[3]),
    };
    const parts: Part[] = [{ target: r.target, frac: 1, sign: q.vector ? 1 : s }];
    const snap: Frame = { ...frame };
    run.stats.modifiersEmulated++;
    const id = run.nextInstance++;
    const slot = run.slotOf.get(node) ?? 0;
    this.emit(run, { type: 'modifier-apply', spell: p.spell, slot, id, pos: frame.pos, energy: used, detail: `emulated ${ch.concept} via ${r.target}` });
    if (dur <= INSTANT) return this.deliver(run, shape, parts, used, snap);
    run.emitters.push({ id, spell: p.spell, slot, emulated: true, shape, src: { frame: snap }, parts, remaining: used, rate: used / dur, born: run.t, duration: dur, growth: 1 });
  }

  private revoke(run: Run, m: ModifierInst): void {
    try {
      this.adapter.revokeModifier?.(m.handle);
    } catch {
      run.stats.adapterErrors++;
    }
    run.stats.modifiersRevoked++;
    this.emit(run, { type: 'modifier-revoke', spell: m.spell, slot: m.slot, id: m.id, pos: m.pos, detail: m.target });
  }

  private updateModifiers(run: Run, dt: number): void {
    const keep: ModifierInst[] = [];
    for (const m of run.modifiers) {
      const spend = Math.min(m.energy, m.rate * dt);
      m.energy -= spend;
      run.ledger.deliver(m.target, spend, m.pos, run.t, m.strength);
      if (run.t >= m.endAt - 1e-9 || m.energy <= run.eps * 1e-6) {
        run.ledger.deliver(m.target, m.energy, m.pos, run.t, m.strength);
        m.energy = 0;
        this.revoke(run, m);
      } else keep.push(m);
    }
    run.modifiers = keep;
  }

  // ---- carriers --------------------------------------------------------------------------

  /**
   * Instance directions. They depend on the REAL count c (not the integer number of instances k),
   * so directions move continuously as c varies; a newly appearing fractional instance has ~0 energy.
   */
  private directions(run: Run, frame: Frame, node: CarrierNode, k: number): Vec3[] {
    const n = frame.normal;
    const c = node.count;
    let f = rotate(norm(frame.forward), n, node.yaw);
    if (node.pitch !== 0) {
      // Pitch turns toward "up": the frame normal in 3D; in 2D, against the world's in-plane gravity
      // (a side view). A 2D world without in-plane gravity (a top-down map) has no up.
      let up: Vec3 | null = null;
      if (this.caps.dims === 3) up = norm(rejectFrom(n, f), perpendicular(f));
      else {
        const g = run.flatV(this.gravity);
        if (len(g) > 1e-9) {
          const side = cross(n, f);
          up = norm(rejectFrom(scale(g, -1), f), dot(side, g) <= 0 ? side : scale(side, -1));
        }
      }
      if (up) f = norm(add(scale(f, Math.cos(node.pitch)), scale(up, Math.sin(node.pitch))));
    }
    f = norm(run.flatV(f), frame.forward);
    if (node.spread < 1e-9) return Array.from({ length: k }, () => f);
    if (this.caps.dims === 2) {
      // Fan from -spread to +spread: blend an open fan (spread << pi) into an even ring (spread = pi).
      const t = node.spread / Math.PI;
      return Array.from({ length: k }, (_, i) => {
        const fan = node.spread * ((2 * i + 1) / c - 1);
        const ring = (2 * Math.PI * i) / c;
        return rotate(f, n, (1 - t) * fan + t * ring);
      });
    }
    const u = norm(rejectFrom(n, f), perpendicular(f));
    const v = cross(f, u);
    const cosS = Math.cos(node.spread);
    const t = node.spread / Math.PI;
    return Array.from({ length: k }, (_, i) => {
      const z = 1 - ((i + 0.5) / c) * (1 - cosS);
      const r = Math.sqrt(Math.max(0, 1 - z * z));
      const phi = i * GOLDEN;
      const cone = norm(add(scale(f, z), add(scale(u, r * Math.cos(phi)), scale(v, r * Math.sin(phi)))));
      if (node.fan <= 0) return cone;
      // The same fan as in 2D, turned about the frame normal (a horizontal volley, a wall of rock).
      const flat = rotate(f, n, (1 - t) * node.spread * ((2 * i + 1) / c - 1) + t * ((2 * Math.PI * i) / c));
      return norm(add(scale(cone, 1 - node.fan), scale(flat, node.fan)), flat);
    });
  }

  private spawnCarriers(run: Run, p: Pending, node: CarrierNode, frame: Frame): void {
    const overhead = p.energy * CARRIER_OVERHEAD;
    run.ledger.dissipate('launch', overhead);
    const payload = p.energy - overhead;
    const full = Math.floor(node.count + 1e-9);
    const frac = node.count - full;
    const weights = [...Array.from({ length: full }, () => 1), ...(frac > 1e-6 ? [frac] : [])];
    const wsum = weights.reduce((a, b) => a + b, 0);
    const dirs = this.directions(run, frame, node, weights.length);
    const shareSum = node.children.reduce((a, c) => a + c.share, 0);
    const modShare = node.modifiers.reduce((a, c) => a + c.weight, 0);
    // Contact children share their energy evenly over every contact the carrier may make.
    const contactDen = 1 + node.bounces + node.pierce;
    weights.forEach((w, i) => {
      const e = (payload * w) / wsum;
      if (run.carriers.filter((c) => c.alive).length >= this.limits.maxCarriers) {
        run.stats.limitHits++;
        return run.ledger.dissipate('limit:carriers', e);
      }
      const dir = dirs[i]!;
      const c: CarrierInst = {
        id: run.nextInstance++,
        spell: p.spell,
        slot: run.slotOf.get(node) ?? 0,
        pos: run.flatP(frame.pos),
        vel: run.flatV(scale(dir, node.speed)),
        radius: node.bodyRadius,
        gravityScale: node.gravityScale,
        accel: node.accel,
        steer: node.steer,
        range: node.range,
        // A seek concept is looked for as what the world senses it by (its sense route, which may cross
        // a bridge into the world's family); a concept with no route is passed on as written.
        seek: node.seek === null ? null : (run.plan.senseRoute(node.seek)?.terms[0]!.target ?? node.seek),
        restitution: node.restitution,
        bouncesLeft: Math.floor(node.bounces + 1e-9),
        piercesLeft: Math.floor(node.pierce + 1e-9),
        endAt: run.t + node.duration,
        alive: true,
        lastForward: dir,
        normal: frame.normal,
        endFrame: null,
        endChildren: [],
        expireChildren: [],
        contactChildren: [],
        mods: [],
        // A carrier launched from a contact does not strike the body it was launched from again.
        ignore: frame.subject === undefined ? [] : [frame.subject],
        native: null,
      };
      this.launchCarrier(run, c, node, e * modShare);
      const kids = e * (1 - modShare);
      for (const child of node.children) {
        const ec = kids * child.share;
        if (child.when === 'start') this.schedule(run, p.spell, child, { carrier: c }, ec);
        else if (child.when === 'end') c.endChildren.push({ node: child, energy: ec, per: ec });
        else if (child.when === 'expire') c.expireChildren.push({ node: child, energy: ec, per: ec });
        else c.contactChildren.push({ node: child, energy: ec, per: ec / contactDen });
      }
      run.carriers.push(c);
      run.stats.carriersSpawned++;
      run.ledger.dissipate('sink', kids * (1 - shareSum));
      this.emit(run, { type: 'carrier-spawn', spell: p.spell, slot: c.slot, id: c.id, pos: c.pos, energy: e, detail: c.native !== null ? 'native' : undefined });
    });
    run.stats.maxCarriersAlive = Math.max(run.stats.maxCarriersAlive, run.carriers.filter((c) => c.alive).length);
  }

  /**
   * Hand the carrier to the world when it moves carriers natively, and book its carrier modifiers.
   * Carrier modifiers are realised only by native carriers, and only for concepts the world grounds
   * as carrier modifiers; everything else dissipates as 'unsupported'.
   */
  private launchCarrier(run: Run, c: CarrierInst, node: CarrierNode, eMods: number): void {
    const mods: Array<{ target: ConceptRef; energy: number; app: ModifierApplication }> = []; // app.strength carries the sign
    const wsum = node.modifiers.reduce((a, x) => a + x.weight, 0);
    let unsupported = 0;
    for (const ch of node.modifiers) {
      const em = wsum > 0 ? (eMods * ch.weight) / wsum : 0;
      const res = run.plan.carrierRoute(ch.concept);
      unsupported += em * (1 - res.efficiency);
      for (const r of res.routes) {
        const decl = this.reg.energetic(r.target);
        if (decl?.kind !== 'modifier') {
          unsupported += em * r.weight;
          continue;
        }
        const strength = clamp(ch.value * r.sign, -1, 1);
        const region: Region = { center: c.pos, radius: c.radius, coneCos: -1, forward: c.lastForward };
        mods.push({ target: r.target, energy: em * r.weight, app: { concept: r.target, value: modifierValue(decl, strength), strength, region, source: run.source } });
      }
    }
    if (this.adapter.launchCarrier) {
      try {
        c.native =
          this.adapter.launchCarrier({
            pos: c.pos, vel: c.vel, normal: c.normal, bodyRadius: c.radius, gravityScale: c.gravityScale, accel: c.accel, bounces: node.bounces,
            restitution: c.restitution, pierce: node.pierce, steer: c.steer, range: c.range, seek: c.seek, home: run.origin, modifiers: mods.map((m) => m.app), source: run.source,
          }) ?? null;
      } catch {
        run.stats.adapterErrors++;
        c.native = null;
      }
    }
    const life = Math.max(c.endAt - run.t, INSTANT);
    for (const m of mods) {
      if (c.native === null) unsupported += m.energy;
      else c.mods.push({ target: m.target, energy: m.energy, rate: m.energy / life, sign: m.app.strength });
    }
    run.ledger.dissipate('unsupported', unsupported);
  }

  /** Fire every contact child's per-contact share in the contact frame. */
  private fireContact(run: Run, c: CarrierInst, frame: Frame): void {
    for (const h of c.contactChildren) {
      const e = Math.min(h.energy, h.per);
      h.energy -= e;
      this.schedule(run, c.spell, h.node, { frame }, e);
    }
  }

  /**
   * What a contact means: a body is pierced while pierces remain, a surface is bounced off while
   * bounces remain, and anything else ends the carrier.
   */
  private contactKind(c: CarrierInst, hit: Hit): 'pierce' | 'bounce' | 'end' {
    if (hit.kind === 'body' && c.piercesLeft >= 1) return 'pierce';
    if (hit.kind !== 'body' && c.bouncesLeft >= 1) return 'bounce';
    return 'end';
  }

  private endCarrier(run: Run, c: CarrierInst, why: 'contact' | 'expire', subject?: unknown): void {
    c.alive = false;
    c.endFrame = { pos: c.pos, vel: c.vel, forward: norm(c.vel, c.lastForward), normal: c.normal, ...(subject !== undefined ? { subject } : {}) };
    for (const ec of c.endChildren) this.schedule(run, c.spell, ec.node, { frame: c.endFrame }, ec.energy);
    for (const ec of c.expireChildren) {
      if (why === 'expire') this.schedule(run, c.spell, ec.node, { frame: c.endFrame }, ec.energy);
      else run.ledger.dissipate('expire-missed', ec.energy);
    }
    for (const h of c.contactChildren) run.ledger.dissipate('contact-unused', h.energy);
    for (const m of c.mods) run.ledger.dissipate('unused', m.energy);
    c.endChildren = [];
    c.expireChildren = [];
    c.contactChildren = [];
    c.mods = [];
    this.release(run, c);
    this.emit(run, { type: 'carrier-end', spell: c.spell, slot: c.slot, id: c.id, pos: c.pos, detail: why });
  }

  private release(run: Run, c: CarrierInst): void {
    if (c.native === null) return;
    try {
      this.adapter.releaseCarrier?.(c.native);
    } catch {
      run.stats.adapterErrors++;
    }
    c.native = null;
  }

  private validHit(h: Hit | null | undefined): h is Hit {
    return !!h && isFiniteVec(h.point) && isFiniteVec(h.normal) && Number.isFinite(h.t) && (h.kind === undefined || h.kind === 'surface' || h.kind === 'body');
  }

  /** Turn a simulated carrier toward (steer > 0) or away from (steer < 0) the located target. */
  private steerCarrier(run: Run, c: CarrierInst, dt: number): void {
    if (c.steer === 0) return;
    const speed = len(c.vel);
    if (speed < 1e-9) return;
    let target: Vec3 | null = null;
    if (this.adapter.locate) {
      try {
        const t = this.adapter.locate({ concept: c.seek, region: { center: c.pos, radius: c.range, coneCos: -1, forward: norm(c.vel, c.lastForward) }, source: run.source, ignore: c.ignore });
        target = t && isFiniteVec(t) ? t : null;
      } catch {
        run.stats.adapterErrors++;
      }
    }
    // The caster (seek null) is wherever the world says; a world that cannot say has it where the cast began.
    if (!target && c.seek === null) target = run.origin;
    if (!target) return;
    const cur = scale(c.vel, 1 / speed);
    const want = norm(run.flatV(sub(target, c.pos)), cur);
    const angle = Math.acos(clamp(dot(cur, want), -1, 1));
    const axisRaw = cross(cur, want);
    // A target dead ahead or behind gives no turn axis: turn about the frame normal (a level turn in 3D).
    const level = norm(rejectFrom(c.normal, cur), perpendicular(cur));
    const axis = len(axisRaw) > 1e-9 ? norm(axisRaw) : (run.planeNormal ?? level);
    // Toward: close the angle, never overshoot. Away: open it, up to pointing straight away.
    const turn = c.steer > 0 ? Math.min(angle, c.steer * dt) : -Math.min(Math.PI - angle, -c.steer * dt);
    c.vel = run.flatV(scale(norm(rotate(cur, axis, turn), cur), speed));
  }

  private updateCarriers(run: Run, dt: number): void {
    const g = run.flatV(this.gravity);
    for (const c of run.carriers) {
      if (!c.alive) continue;
      if (c.native !== null) this.trackNative(run, c);
      else this.simulateCarrier(run, c, dt, g);
      // Carrier modifiers spend their energy over the carrier's life (native carriers only).
      if (c.alive)
        for (const m of c.mods) {
          const spend = Math.min(m.energy, m.rate * dt);
          m.energy -= spend;
          run.ledger.deliver(m.target, spend, c.pos, run.t, m.sign);
        }
    }
    run.carriers = run.carriers.filter((c) => c.alive);
  }

  private simulateCarrier(run: Run, c: CarrierInst, dt: number, g: Vec3): void {
    this.steerCarrier(run, c, dt);
    const v0 = c.accel !== 0 ? scale(c.vel, Math.exp(c.accel * dt)) : c.vel;
    const v1 = run.flatV(addScaled(v0, g, c.gravityScale * dt));
    const p1 = run.flatP(addScaled(c.pos, v1, dt));
    let hit: Hit | null = null;
    if (len(sub(p1, c.pos)) > 1e-12) {
      try {
        const h = this.adapter.probe(c.pos, p1, c.radius, run.source, c.ignore);
        hit = this.validHit(h) ? h : null;
      } catch {
        run.stats.adapterErrors++;
      }
    }
    if (len(v1) > 1e-9) c.lastForward = norm(v1);
    c.vel = v1;
    if (!hit) {
      c.pos = p1;
    } else {
      const back = norm(hit.normal, scale(c.lastForward, -1));
      const at = run.flatP(addScaled(hit.point, back, c.radius + 1e-3));
      const kind = this.contactKind(c, hit);
      this.fireContact(run, c, { pos: at, vel: c.vel, forward: norm(c.vel, c.lastForward), normal: c.normal, ...(hit.id !== undefined ? { subject: hit.id } : {}) });
      if (kind === 'pierce') {
        c.piercesLeft--;
        if (hit.id !== undefined) c.ignore.push(hit.id);
        c.pos = p1;
      } else if (kind === 'bounce') {
        c.bouncesLeft--;
        c.vel = run.flatV(scale(addScaled(c.vel, back, -2 * dot(c.vel, back)), c.restitution));
        if (len(c.vel) > 1e-9) c.lastForward = norm(c.vel);
        c.pos = at;
      } else {
        c.pos = at;
        return this.endCarrier(run, c, 'contact', hit.id);
      }
      this.emit(run, { type: 'carrier-contact', spell: c.spell, slot: c.slot, id: c.id, pos: at, detail: kind });
    }
    if (run.t >= c.endAt - 1e-9) this.endCarrier(run, c, 'expire');
  }

  /** Native carriers: the world reports where the carrier went and what it struck; the Performer decides what each contact means. */
  private trackNative(run: Run, c: CarrierInst): void {
    let state: CarrierState | null = null;
    try {
      state = this.adapter.trackCarrier?.(c.native!) ?? null;
    } catch {
      run.stats.adapterErrors++;
    }
    if (!state || !isFiniteVec(state.pos) || !isFiniteVec(state.vel)) return this.endCarrier(run, c, 'contact');
    c.pos = run.flatP(state.pos);
    c.vel = run.flatV(state.vel);
    if (len(c.vel) > 1e-9) c.lastForward = norm(c.vel);
    for (const hit of Array.isArray(state.contacts) ? state.contacts : []) {
      if (!this.validHit(hit)) continue;
      const kind = this.contactKind(c, hit);
      const at = run.flatP(hit.point);
      this.fireContact(run, c, { pos: at, vel: c.vel, forward: norm(c.vel, c.lastForward), normal: c.normal, ...(hit.id !== undefined ? { subject: hit.id } : {}) });
      if (kind === 'end') {
        c.pos = at;
        return this.endCarrier(run, c, 'contact', hit.id);
      }
      if (kind === 'pierce') {
        c.piercesLeft--;
        if (hit.id !== undefined) c.ignore.push(hit.id);
      } else c.bouncesLeft--;
      this.emit(run, { type: 'carrier-contact', spell: c.spell, slot: c.slot, id: c.id, pos: at, detail: kind });
    }
    if (state.stopped) return this.endCarrier(run, c, 'contact');
    if (run.t >= c.endAt - 1e-9) this.endCarrier(run, c, 'expire');
  }

  // ---- react -----------------------------------------------------------------------------

  private startReact(run: Run, p: Pending, node: ReactNode): void {
    if (this.processes(run) >= this.limits.maxProcesses) {
      run.stats.limitHits++;
      return run.ledger.dissipate('limit:processes', p.energy);
    }
    const sense = node.trigger === 'sense' && node.sensor ? run.plan.senseRoute(node.sensor) : null;
    run.reacts.push({ id: run.nextInstance++, spell: p.spell, slot: run.slotOf.get(node) ?? 0, node, src: p.src, e0: p.energy, remaining: p.energy, endAt: run.t + node.duration, ready: 1, lastT: run.t, sense });
  }

  /** Trigger strength in [0, 1]: 1 for periodic, a smooth ramp over the threshold band for sense. */
  private triggerStrength(run: Run, r: ReactInst, frame: Frame): number {
    if (r.node.trigger === 'periodic') return 1;
    if (!r.sense) return 0; // insensible: never fires
    // A split bridge reads several targets (§4.3): the reading is their factor-weighted sum.
    let raw = 0;
    for (const term of r.sense.terms) {
      let v = Number.NaN;
      try {
        v = this.adapter.sense({
          concept: term.target,
          region: { center: frame.pos, radius: r.node.radius, coneCos: r.node.coneCos, forward: frame.forward },
          source: run.source,
          ...(frame.subject !== undefined ? { subject: frame.subject } : {}),
        });
      } catch {
        run.stats.adapterErrors++;
      }
      raw += finiteOr(v, 0) * term.factor;
    }
    return senseStrength(raw, r.node.threshold, r.node.polarity);
  }

  private updateReacts(run: Run): void {
    const keep: ReactInst[] = [];
    for (const r of run.reacts) {
      const dead = this.hostDead(r.src);
      if (dead || r.remaining < run.eps) {
        run.ledger.dissipate(dead ? 'host-ended' : 'react-expired', r.remaining);
        continue;
      }
      const now = Math.min(run.t, r.endAt);
      const avail = r.ready + Math.max(0, now - r.lastT) / r.node.cooldown;
      r.lastT = now;
      r.ready = Math.min(1, avail); // an idle react never holds more than full readiness
      const final = run.t >= r.endAt - 1e-9;
      if (avail >= 1 - 1e-9 || final) {
        const frame = this.frameOf(run, r.src);
        const s = this.triggerStrength(run, r, frame);
        // Spend everything above the floor 1 - s (at most one full fire), deliver s x spent.
        const spent = Math.min(1, Math.max(0, avail - (1 - s)));
        if (s * spent > 1e-9) {
          r.ready = avail - spent;
          this.fire(run, r, frame, s * spent);
        }
      }
      if (final) run.ledger.dissipate('react-expired', r.remaining);
      else keep.push(r);
    }
    run.reacts = keep;
  }

  /** Fire `amount` (a fraction of perFire) into the children. */
  private fire(run: Run, r: ReactInst, frame: Frame, amount: number): void {
    const e = Math.min(r.remaining, amount * r.node.perFire * r.e0);
    r.remaining -= e;
    run.stats.fires++;
    const turn = r.node.sweep * (run.t - (r.endAt - r.node.duration));
    const snap: Frame = turn === 0 ? { ...frame } : { ...frame, forward: norm(run.flatV(rotate(frame.forward, frame.normal, turn)), frame.forward) };
    let shares = 0;
    for (const child of r.node.children) {
      shares += child.share;
      this.schedule(run, r.spell, child, { frame: snap }, e * child.share);
    }
    run.ledger.dissipate('sink', e * (1 - shares));
    this.emit(run, { type: 'fire', spell: r.spell, slot: r.slot, id: r.id, pos: frame.pos, energy: e, detail: amount < 1 - 1e-9 ? `partial ${+amount.toFixed(4)}` : undefined });
  }

  // ---- relays and joins ------------------------------------------------------------------

  /** A relay sends its energy along the magic's links from its port; what no link takes dissipates. */
  private relay(run: Run, p: Pending, node: RelayNode, frame: Frame): void {
    const key = `${p.spell}:${node.port}`;
    let used = 0;
    const from = { spell: p.spell, port: node.port };
    for (const t of run.out.get(key) ?? []) {
      used += t.weight;
      this.arrive(run, t.to, key, from, frame, p.energy * t.weight);
    }
    run.ledger.dissipate('relay-sink', p.energy * (1 - used));
  }

  private arrive(run: Run, j: number, key: string, from: { spell: number; port: number }, frame: Frame, e: number): void {
    const sp = run.magic.spells[j];
    if (!sp?.root) return run.ledger.dissipate('empty-spell', e);
    this.emit(run, { type: 'arrive', spell: j, from, pos: frame.pos, energy: e });
    if (sp.join === 'each') return this.schedule(run, j, sp.root, { frame }, e);
    let open = run.joins.get(j);
    if (open && !this.fadeJoin(run, j, open)) open = undefined;
    const js: JoinState = open ?? { arrivals: new Set(), raw: 0, scale: 1, pos: ZERO, vel: ZERO, fwd: ZERO, normal: frame.normal, firstAt: run.t };
    run.joins.set(j, js);
    js.arrivals.add(key);
    // A late arrival joins an already-fading pool: it keeps the pool's current fraction.
    js.raw += e;
    run.ledger.dissipate('join-late', e * (1 - js.scale));
    js.pos = addScaled(js.pos, frame.pos, e);
    js.vel = addScaled(js.vel, frame.vel, e);
    js.fwd = addScaled(js.fwd, frame.forward, e);
    // Arrivals only come along links into j, so the join is complete when every incoming port has arrived.
    if (js.arrivals.size >= (run.incoming.get(j)?.size ?? 0)) {
      const R = js.raw;
      const E = R * js.scale;
      const fr: Frame = R > 0 ? { pos: scale(js.pos, 1 / R), vel: scale(js.vel, 1 / R), forward: norm(js.fwd, frame.forward), normal: js.normal } : frame;
      run.joins.delete(j);
      this.emit(run, { type: 'join', spell: j, pos: fr.pos, energy: E });
      this.schedule(run, j, sp.root, { frame: fr }, E);
    }
  }

  /** Bring a join's fade up to the current time. Returns false (and closes it) once fully faded. */
  private fadeJoin(run: Run, j: number, js: JoinState): boolean {
    const s = joinFactor(run.t - js.firstAt, run.magic.spells[j]?.window ?? 0);
    if (s < js.scale) {
      run.ledger.dissipate('join-late', js.raw * (js.scale - s));
      js.scale = s;
    }
    if (js.scale > 1e-12) return true;
    run.ledger.dissipate('join-timeout', js.raw * js.scale);
    js.scale = 0;
    run.joins.delete(j);
    this.emit(run, { type: 'join-timeout', spell: j, energy: js.raw });
    return false;
  }

  private joinTimeouts(run: Run): void {
    for (const [j, js] of [...run.joins]) this.fadeJoin(run, j, js);
  }

  // ---- cancellation ----------------------------------------------------------------------

  private abort(run: Run, reason: string): void {
    for (const m of run.modifiers) {
      this.revoke(run, m);
      run.ledger.dissipate(reason, m.energy);
    }
    for (const e of run.emitters) run.ledger.dissipate(reason, e.remaining);
    for (const r of run.reacts) run.ledger.dissipate(reason, r.remaining);
    for (const p of run.queue.values()) run.ledger.dissipate(reason, p.energy);
    for (const j of run.joins.values()) run.ledger.dissipate(reason, j.raw * j.scale);
    for (const c of run.carriers) if (c.alive) for (const e of [...c.endChildren, ...c.expireChildren, ...c.contactChildren, ...c.mods]) run.ledger.dissipate(reason, e.energy);
    run.modifiers = [];
    run.emitters = [];
    run.reacts = [];
    run.queue.clear();
    run.queued = 0;
    run.joins.clear();
    for (const c of run.carriers) {
      c.alive = false;
      c.endChildren = [];
      c.expireChildren = [];
      c.contactChildren = [];
      c.mods = [];
      this.release(run, c);
    }
    run.carriers = [];
    run.cancelled = true;
    this.emit(run, { type: 'cancel', detail: reason });
    this.finishTick(run);
  }
}
