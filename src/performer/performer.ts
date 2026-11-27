/**
 * The OGMR Performer: one target-independent runtime for every world.
 * It knows nothing about any engine or about what concepts *mean*; it routes energy through the
 * spell structure and talks to the world only through the Adapter port.
 */
import { canonicalizeMagic } from '../format/canonical.ts';
import type { LexiconRegistry } from '../format/lexicon.ts';
import type { Route, SenseRoute } from '../format/resolve.ts';
import { CARRIER_OVERHEAD, DEFAULT_LIMITS, INSTANT, QUANTUM, childSlot, joinFactor, senseStrength, type Role, type SafetyLimits } from '../format/spec.ts';
import type { Cast, Channel, ConceptRef, EmitNode, Magic, ModifierDecl, ModifyNode, ReactNode, RelayNode, SpellNode, CarrierNode } from '../format/types.ts';
import { clamp, finiteOr } from '../util/math.ts';
import { add, addScaled, cross, dot, isFiniteVec, len, norm, perpendicular, rejectFrom, rotate, scale, sub, type Vec3, ZERO } from '../util/vec.ts';
import { BindingPlan } from './binding.ts';
import { regionVolume } from './kit.ts';
import { Ledger } from './ledger.ts';
import type { Adapter, Hit, ModifierHandle, Region, WorldCapabilities } from './port.ts';

export interface PerformerEvent {
  run: number;
  t: number;
  type: 'activate' | 'fire' | 'carrier-spawn' | 'carrier-end' | 'modifier-apply' | 'modifier-revoke' | 'arrive' | 'join' | 'join-timeout' | 'done' | 'cancel';
  spell?: number;
  role?: Role;
  pos?: Vec3;
  energy?: number;
  detail?: string;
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
}

interface Frame {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
}

interface CarrierInst {
  spell: number;
  pos: Vec3;
  vel: Vec3;
  radius: number;
  gravityScale: number;
  endAt: number;
  alive: boolean;
  lastForward: Vec3;
  normal: Vec3;
  endFrame: Frame | null;
  endChildren: Array<{ node: SpellNode; energy: number }>;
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
  spell: number;
  shape: Shape;
  src: FrameSrc;
  parts: Part[];
  remaining: number;
  rate: number;
}

interface ModifierInst {
  handle: ModifierHandle;
  target: ConceptRef;
  energy: number;
  rate: number;
  endAt: number;
  pos: Vec3;
}

interface ReactInst {
  spell: number;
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
  queue: Pending[] = [];
  carriers: CarrierInst[] = [];
  emitters: EmitterInst[] = [];
  modifiers: ModifierInst[] = [];
  reacts: ReactInst[] = [];
  joins = new Map<number, JoinState>();
  tickActivations = 0;
  tickDeliveries = 0;

  constructor(id: number, magic: Magic, plan: BindingPlan, budget: number, cast: Cast, dims: 2 | 3, normal: Vec3) {
    this.id = id;
    this.magic = magic;
    this.plan = plan;
    this.ledger = new Ledger(budget);
    this.source = cast.source;
    this.origin = cast.origin;
    this.planeNormal = dims === 2 ? normal : null;
    this.eps = Math.max(budget * QUANTUM, 1e-12);
    magic.spells.forEach((s, i) => {
      const walk = (n: SpellNode, slot: number): void => {
        this.slotOf.set(n, slot);
        if (n.role === 'relay')
          for (const t of n.targets) {
            const set = this.incoming.get(t.spell) ?? new Set<string>();
            set.add(`${i}:${slot}`);
            this.incoming.set(t.spell, set);
          }
        if (n.role === 'carrier' || n.role === 'react') n.children.forEach((c, k) => walk(c, childSlot(slot, k)));
      };
      if (s.root) walk(s.root, 0);
    });
  }

  flatV(v: Vec3): Vec3 {
    return this.planeNormal ? rejectFrom(v, this.planeNormal) : v;
  }
  flatP(p: Vec3): Vec3 {
    return this.planeNormal ? sub(p, scale(this.planeNormal, dot(sub(p, this.origin), this.planeNormal))) : p;
  }

  held(): number {
    let h = 0;
    for (const p of this.queue) h += p.energy;
    for (const c of this.carriers) if (c.alive) for (const e of c.endChildren) h += e.energy;
    for (const e of this.emitters) h += e.remaining;
    for (const m of this.modifiers) h += m.energy;
    for (const r of this.reacts) h += r.remaining;
    for (const j of this.joins.values()) h += j.raw * j.scale;
    return h;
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
    const p: Pending = { at: run.t + node.onset, seq: this.seq++, spell, node, src, energy };
    let lo = 0;
    let hi = run.queue.length;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      const q = run.queue[mid]!;
      if (q.at < p.at || (q.at === p.at && q.seq < p.seq)) lo = mid + 1;
      else hi = mid;
    }
    run.queue.splice(lo, 0, p);
  }

  private frameOf(run: Run, src: FrameSrc): Frame {
    if ('frame' in src) return src.frame;
    const c = src.carrier;
    if (!c.alive && c.endFrame) return c.endFrame;
    return { pos: c.pos, vel: c.vel, forward: norm(c.vel, c.lastForward), normal: c.normal };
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
      run.queue.length === 0 &&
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
    while (run.queue.length && run.queue[0]!.at <= run.t + 1e-9) {
      const p = run.queue.shift()!;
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
    this.emit(run, { type: 'activate', spell: p.spell, role: p.node.role, pos: frame.pos, energy: p.energy });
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
    run.emitters.push({ spell: p.spell, shape: node, src: p.src, parts, remaining: live, rate: live / node.duration });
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
      run.ledger.deliver(part.target, ea, frame.pos, run.t);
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
      this.deliver(run, em.shape, em.parts, chunk, this.frameOf(run, em.src));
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
        run.modifiers.push({ handle, target: r.target, energy: used, rate, endAt: run.t + dur, pos: frame.pos });
        this.emit(run, { type: 'modifier-apply', spell: p.spell, pos: frame.pos, energy: used, detail: r.target });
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
    this.emit(run, { type: 'modifier-apply', spell: p.spell, pos: frame.pos, energy: used, detail: `emulated ${ch.concept} via ${r.target}` });
    if (dur <= INSTANT) return this.deliver(run, shape, parts, used, snap);
    run.emitters.push({ spell: p.spell, shape, src: { frame: snap }, parts, remaining: used, rate: used / dur });
  }

  private revoke(run: Run, m: ModifierInst): void {
    try {
      this.adapter.revokeModifier?.(m.handle);
    } catch {
      run.stats.adapterErrors++;
    }
    run.stats.modifiersRevoked++;
    this.emit(run, { type: 'modifier-revoke', pos: m.pos, detail: m.target });
  }

  private updateModifiers(run: Run, dt: number): void {
    const keep: ModifierInst[] = [];
    for (const m of run.modifiers) {
      const spend = Math.min(m.energy, m.rate * dt);
      m.energy -= spend;
      run.ledger.deliver(m.target, spend, m.pos, run.t);
      if (run.t >= m.endAt - 1e-9 || m.energy <= run.eps * 1e-6) {
        run.ledger.deliver(m.target, m.energy, m.pos, run.t);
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
    if (this.caps.dims === 3 && node.pitch !== 0) {
      const up = norm(rejectFrom(n, f), perpendicular(f));
      f = norm(add(scale(f, Math.cos(node.pitch)), scale(up, Math.sin(node.pitch))));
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
    return Array.from({ length: k }, (_, i) => {
      const z = 1 - ((i + 0.5) / c) * (1 - cosS);
      const r = Math.sqrt(Math.max(0, 1 - z * z));
      const phi = i * GOLDEN;
      return norm(add(scale(f, z), add(scale(u, r * Math.cos(phi)), scale(v, r * Math.sin(phi)))));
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
    weights.forEach((w, i) => {
      const e = (payload * w) / wsum;
      if (run.carriers.filter((c) => c.alive).length >= this.limits.maxCarriers) {
        run.stats.limitHits++;
        return run.ledger.dissipate('limit:carriers', e);
      }
      const dir = dirs[i]!;
      const c: CarrierInst = {
        spell: p.spell,
        pos: run.flatP(frame.pos),
        vel: run.flatV(scale(dir, node.speed)),
        radius: node.bodyRadius,
        gravityScale: node.gravityScale,
        endAt: run.t + node.duration,
        alive: true,
        lastForward: dir,
        normal: frame.normal,
        endFrame: null,
        endChildren: [],
      };
      run.carriers.push(c);
      run.stats.carriersSpawned++;
      for (const child of node.children) {
        const ec = e * child.share;
        if (child.when === 'start') this.schedule(run, p.spell, child, { carrier: c }, ec);
        else c.endChildren.push({ node: child, energy: ec });
      }
      run.ledger.dissipate('sink', e * (1 - shareSum));
      this.emit(run, { type: 'carrier-spawn', spell: p.spell, pos: c.pos, energy: e });
    });
    run.stats.maxCarriersAlive = Math.max(run.stats.maxCarriersAlive, run.carriers.filter((c) => c.alive).length);
  }

  private endCarrier(run: Run, c: CarrierInst, why: string): void {
    c.alive = false;
    c.endFrame = { pos: c.pos, vel: c.vel, forward: norm(c.vel, c.lastForward), normal: c.normal };
    for (const ec of c.endChildren) this.schedule(run, c.spell, ec.node, { frame: c.endFrame }, ec.energy);
    c.endChildren = [];
    this.emit(run, { type: 'carrier-end', spell: c.spell, pos: c.pos, detail: why });
  }

  private validHit(h: Hit | null | undefined): h is Hit {
    return !!h && isFiniteVec(h.point) && isFiniteVec(h.normal) && Number.isFinite(h.t);
  }

  private updateCarriers(run: Run, dt: number): void {
    const g = run.flatV(this.gravity);
    for (const c of run.carriers) {
      if (!c.alive) continue;
      const v1 = run.flatV(addScaled(c.vel, g, c.gravityScale * dt));
      const p1 = run.flatP(addScaled(c.pos, v1, dt));
      let hit: Hit | null = null;
      if (len(sub(p1, c.pos)) > 1e-12) {
        try {
          const h = this.adapter.probe(c.pos, p1, c.radius, run.source);
          hit = this.validHit(h) ? h : null;
        } catch {
          run.stats.adapterErrors++;
        }
      }
      if (len(v1) > 1e-9) c.lastForward = norm(v1);
      c.vel = v1;
      if (hit) {
        const back = norm(hit.normal, scale(c.lastForward, -1));
        c.pos = run.flatP(addScaled(hit.point, back, c.radius + 1e-3));
        this.endCarrier(run, c, 'contact');
      } else {
        c.pos = p1;
        if (run.t >= c.endAt - 1e-9) this.endCarrier(run, c, 'expire');
      }
    }
    run.carriers = run.carriers.filter((c) => c.alive || c.endChildren.length > 0);
  }

  // ---- react -----------------------------------------------------------------------------

  private startReact(run: Run, p: Pending, node: ReactNode): void {
    if (this.processes(run) >= this.limits.maxProcesses) {
      run.stats.limitHits++;
      return run.ledger.dissipate('limit:processes', p.energy);
    }
    const sense = node.trigger === 'sense' && node.sensor ? run.plan.senseRoute(node.sensor) : null;
    run.reacts.push({ spell: p.spell, node, src: p.src, e0: p.energy, remaining: p.energy, endAt: run.t + node.duration, ready: 1, lastT: run.t, sense });
  }

  /** Trigger strength in [0, 1]: 1 for periodic, a smooth ramp over the threshold band for sense. */
  private triggerStrength(run: Run, r: ReactInst, frame: Frame): number {
    if (r.node.trigger === 'periodic') return 1;
    if (!r.sense) return 0; // insensible: never fires
    let raw = Number.NaN;
    try {
      raw = this.adapter.sense({
        concept: r.sense.target,
        region: { center: frame.pos, radius: r.node.radius, coneCos: r.node.coneCos, forward: frame.forward },
        source: run.source,
      });
    } catch {
      run.stats.adapterErrors++;
    }
    return senseStrength(finiteOr(raw, 0) * r.sense.factor, r.node.threshold, r.node.polarity);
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
    const snap: Frame = { ...frame };
    let shares = 0;
    for (const child of r.node.children) {
      shares += child.share;
      this.schedule(run, r.spell, child, { frame: snap }, e * child.share);
    }
    run.ledger.dissipate('sink', e * (1 - shares));
    this.emit(run, { type: 'fire', spell: r.spell, pos: frame.pos, energy: e, detail: amount < 1 - 1e-9 ? `partial ${+amount.toFixed(4)}` : undefined });
  }

  // ---- relays and joins ------------------------------------------------------------------

  private relay(run: Run, p: Pending, node: RelayNode, frame: Frame): void {
    const key = `${p.spell}:${run.slotOf.get(node) ?? -1}`;
    let used = 0;
    for (const t of node.targets) {
      used += t.weight;
      this.arrive(run, t.spell, key, frame, p.energy * t.weight);
    }
    run.ledger.dissipate('relay-sink', p.energy * (1 - used));
  }

  private arrive(run: Run, j: number, key: string, frame: Frame, e: number): void {
    const sp = run.magic.spells[j];
    if (!sp?.root) return run.ledger.dissipate('empty-spell', e);
    this.emit(run, { type: 'arrive', spell: j, pos: frame.pos, energy: e });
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
    const need = run.incoming.get(j) ?? new Set<string>();
    if ([...need].every((k) => js.arrivals.has(k))) {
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
    for (const p of run.queue) run.ledger.dissipate(reason, p.energy);
    for (const j of run.joins.values()) run.ledger.dissipate(reason, j.raw * j.scale);
    for (const c of run.carriers) if (c.alive) for (const e of c.endChildren) run.ledger.dissipate(reason, e.energy);
    run.modifiers = [];
    run.emitters = [];
    run.reacts = [];
    run.queue = [];
    run.joins.clear();
    for (const c of run.carriers) {
      c.alive = false;
      c.endChildren = [];
    }
    run.carriers = [];
    run.cancelled = true;
    this.emit(run, { type: 'cancel', detail: reason });
    this.finishTick(run);
  }
}
