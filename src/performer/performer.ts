/**
 * The OGMR Performer (`0013` / Edition 11): one target- and dimension-independent runtime.
 *
 * - Zero `Vec3`, zero `dims`, zero geometry, zero hardcoded volume or physics.
 * - Executes unbounded `Magic` graphs (`defs` + `instances` + `links` + `join: each|all`) whose
 *   definitions are bounded `<= SPELL_NODES` Information-Flow DAG `Spell`s.
 * - Strictly monotone conserved `Flux` ledger (`budget = delivered + dissipated + held` to < 1e-9).
 * - Billing: M2 (`modulate` rate = `cost * |strength| * costScale`) and P3 (smooth budget-scaled
 *   effective strength for `propagate` modifiers and `emit`/`gate` aspects).
 */
import { canonicalizeMagic } from '../format/canonical.ts';
import type { LexiconRegistry } from '../format/lexicon.ts';
import type { SenseRoute } from '../format/resolve.ts';
import {
  DEFAULT_LIMITS, INSTANT, PROPAGATE_OVERHEAD, QUANTUM, joinFactor, senseStrength,
  type Role, type SafetyLimits,
} from '../format/spec.ts';
import type {
  Cast, Channel, ConceptRef, EmitNode, FlowEdge, FlowNode, GateNode, Magic, ModulationDecl,
  ModulateNode, PortNode, PropagateNode, ScopeUse,
} from '../format/types.ts';
import { MinHeap } from '../util/heap.ts';
import { clamp, finiteOr } from '../util/math.ts';
import { BindingPlan } from './binding.ts';
import { Ledger } from './ledger.ts';
import type {
  Adapter, CarrierHandle, CarrierState, ModifierHandle, ResolvedAspect, WorldCapabilities,
} from './port.ts';

export interface PerformerEvent<L = unknown> {
  run: number;
  t: number;
  type:
    | 'activate'
    | 'fire'
    | 'carrier-spawn'
    | 'carrier-contact'
    | 'carrier-end'
    | 'modifier-apply'
    | 'modifier-revoke'
    | 'arrive'
    | 'join'
    | 'join-timeout'
    | 'done'
    | 'cancel';
  /** Magic instance index (0 .. magic.instances.length - 1). */
  instance?: number;
  /** Internal node index inside `magic.defs[magic.instances[instance].spell].nodes`. */
  node?: number;
  id?: number;
  role?: Role;
  locus?: L;
  flux?: number;
  from?: { instance: number; port: number };
  detail?: string;
}

export interface RunView<L = unknown> {
  t: number;
  carriers: Array<{ id: number; instance: number; node: number; locus: L; held: number }>;
  emitters: Array<{
    id: number;
    instance: number;
    node: number;
    locus: L;
    scope?: ScopeUse;
    parts: Array<{ concept: ConceptRef; sign: number; share: number }>;
    progress: number;
    rate: number;
    remaining: number;
  }>;
  modifiers: Array<{
    id: number;
    instance: number;
    node: number;
    locus: L;
    scope?: ScopeUse;
    concept: ConceptRef;
    strength: number;
    remaining: number;
    endsAt: number;
  }>;
  gates: Array<{
    id: number;
    instance: number;
    node: number;
    locus: L;
    scope?: ScopeUse;
    trigger: GateNode['trigger'];
    ready: number;
    remaining: number;
    endsAt: number;
  }>;
  joins: Array<{ instance: number; locus: L; held: number; arrivals: number }>;
}

export interface PerformerOptions<L = unknown> {
  registry: LexiconRegistry;
  adapter: Adapter<L>;
  limits?: Partial<SafetyLimits>;
  onEvent?: (e: PerformerEvent<L>) => void;
  /** Record individual deliveries in `run.ledger.records` (default true; disable for huge scale runs). */
  recordTrace?: boolean;
}

export interface RunStats {
  activations: number;
  deliveries: number;
  fires: number;
  carriersSpawned: number;
  maxCarriersAlive: number;
  modifiersApplied: number;
  modifiersRevoked: number;
  adapterErrors: number;
  limitHits: number;
}

export interface MagicRun<L = unknown> {
  readonly id: number;
  readonly magic: Magic;
  readonly plan: BindingPlan;
  readonly ledger: Ledger<L>;
  readonly done: boolean;
  readonly cancelled: boolean;
  readonly t: number;
  readonly stats: RunStats;
  readonly maxImbalance: number;
  held(): number;
  view(): RunView<L>;
}

/** Map a normalised strength in [-1, 1] onto a modulation's algebra. */
export function modifierValue(d: ModulationDecl, s: number): number {
  const [lo, hi] = d.bounds;
  const n = d.neutral;
  if (d.algebra === 'multiplicative') return s >= 0 ? n * (hi / n) ** s : n * (lo / n) ** -s;
  return n + (s >= 0 ? s * (hi - n) : -s * (lo - n));
}

interface Burn {
  target: ConceptRef;
  flux: number;
  rate: number;
  sign: number;
}

interface HeldEdge {
  to: number;
  flux: number;
  per: number;
}

interface CarrierInst<L> {
  id: number;
  instance: number;
  node: number;
  locus: L;
  endLocus: L | null;
  endAt: number;
  alive: boolean;
  endEdges: HeldEdge[];
  expireEdges: HeldEdge[];
  contactEdges: HeldEdge[];
  burns: Burn[];
  handle: CarrierHandle | null;
}

type LocusSrc<L> = { locus: L } | { carrier: CarrierInst<L> };

interface Pending<L> {
  at: number;
  seq: number;
  instance: number;
  nodeIdx: number;
  node: FlowNode;
  src: LocusSrc<L>;
  flux: number;
}

interface Part {
  target: ConceptRef;
  frac: number;
  sign: number;
}

interface EmitterInst<L> {
  id: number;
  instance: number;
  node: number;
  scope?: ScopeUse;
  aspects: ResolvedAspect[];
  src: LocusSrc<L>;
  parts: Part[];
  burns: Burn[];
  remaining: number;
  rate: number;
  born: number;
  duration: number;
}

interface ModifierInst<L> {
  id: number;
  instance: number;
  node: number;
  handle: ModifierHandle;
  target: ConceptRef;
  strength: number;
  flux: number;
  rate: number;
  endAt: number;
  src: LocusSrc<L>;
  locus: L;
  scope?: ScopeUse;
}

interface GateInst<L> {
  id: number;
  instance: number;
  nodeIdx: number;
  node: GateNode;
  scope?: ScopeUse;
  aspects: ResolvedAspect[];
  burns: Burn[];
  src: LocusSrc<L>;
  e0: number;
  remaining: number;
  born: number;
  endAt: number;
  ready: number;
  lastT: number;
  sense: SenseRoute | null;
}

interface JoinState<L> {
  arrivals: Set<string>;
  entries: Array<{ locus: L; weight: number }>;
  raw: number;
  scale: number;
  firstAt: number;
  lastLocus: L;
}

function locusAt<L>(src: LocusSrc<L>): L {
  if ('locus' in src) return src.locus;
  return !src.carrier.alive && src.carrier.endLocus !== null ? src.carrier.endLocus : src.carrier.locus;
}

class Run<L> implements MagicRun<L> {
  readonly id: number;
  readonly magic: Magic;
  readonly plan: BindingPlan;
  readonly ledger: Ledger<L>;
  readonly source: unknown;
  readonly eps: number;
  /** Outgoing Magic links by `"instance:port"`. */
  readonly out = new Map<string, Array<{ to: number; weight: number }>>();
  /** Incoming Magic edge keys per instance (for `join: 'all'`). */
  readonly incoming = new Map<number, Set<string>>();
  /** Per SpellDef index -> per node index -> outgoing FlowEdges. */
  readonly defOut: FlowEdge[][][];
  readonly stats: RunStats = {
    activations: 0,
    deliveries: 0,
    fires: 0,
    carriersSpawned: 0,
    maxCarriersAlive: 0,
    modifiersApplied: 0,
    modifiersRevoked: 0,
    adapterErrors: 0,
    limitHits: 0,
  };
  t = 0;
  done = false;
  cancelled = false;
  maxImbalance = 0;
  readonly queue = new MinHeap<Pending<L>>((a, b) => a.at < b.at || (a.at === b.at && a.seq < b.seq));
  queued = 0;
  carriers: CarrierInst<L>[] = [];
  emitters: EmitterInst<L>[] = [];
  modifiers: ModifierInst<L>[] = [];
  gates: GateInst<L>[] = [];
  joins = new Map<number, JoinState<L>>();
  tickActivations = 0;
  tickDeliveries = 0;
  nextInstance = 1;

  constructor(id: number, magic: Magic, plan: BindingPlan, budget: number, source: unknown, recordTrace: boolean) {
    this.id = id;
    this.magic = magic;
    this.plan = plan;
    this.ledger = new Ledger<L>(budget, recordTrace);
    this.source = source;
    this.eps = Math.max(budget * QUANTUM, 1e-12);
    this.defOut = magic.defs.map((d) => {
      const byNode: FlowEdge[][] = d.nodes.map(() => []);
      for (const e of d.edges) byNode[e.from]!.push(e);
      return byNode;
    });
    for (const l of magic.links) {
      const key = `${l.from.instance}:${l.from.port}`;
      const list = this.out.get(key) ?? [];
      list.push({ to: l.to, weight: l.weight });
      this.out.set(key, list);
      const set = this.incoming.get(l.to) ?? new Set<string>();
      set.add(key);
      this.incoming.set(l.to, set);
    }
    magic.instances.forEach((inst, i) => {
      if (inst.join === 'all' && (magic.entry[i] ?? 0) > 0 && (this.incoming.get(i)?.size ?? 0) > 0) {
        this.incoming.get(i)!.add('entry');
      }
    });
  }

  edgesOf(instance: number, nodeIdx: number): readonly FlowEdge[] {
    const defIdx = this.magic.instances[instance]!.spell;
    return this.defOut[defIdx]![nodeIdx] ?? [];
  }

  defOf(instance: number) {
    return this.magic.defs[this.magic.instances[instance]!.spell]!;
  }

  held(): number {
    let h = this.queued;
    for (const c of this.carriers) {
      if (!c.alive) continue;
      for (const e of c.endEdges) h += e.flux;
      for (const e of c.expireEdges) h += e.flux;
      for (const e of c.contactEdges) h += e.flux;
      for (const b of c.burns) h += b.flux;
    }
    for (const em of this.emitters) {
      h += em.remaining;
      for (const b of em.burns) h += b.flux;
    }
    for (const m of this.modifiers) h += m.flux;
    for (const g of this.gates) {
      h += g.remaining;
      for (const b of g.burns) h += b.flux;
    }
    for (const j of this.joins.values()) h += j.raw * j.scale;
    return h;
  }

  view(): RunView<L> {
    const carrierHeld = (c: CarrierInst<L>): number =>
      c.endEdges.reduce((s, e) => s + e.flux, 0) +
      c.expireEdges.reduce((s, e) => s + e.flux, 0) +
      c.contactEdges.reduce((s, e) => s + e.flux, 0) +
      c.burns.reduce((s, b) => s + b.flux, 0);
    return {
      t: this.t,
      carriers: this.carriers
        .filter((c) => c.alive)
        .map((c) => ({ id: c.id, instance: c.instance, node: c.node, locus: c.locus, held: carrierHeld(c) })),
      emitters: this.emitters.map((em) => ({
        id: em.id,
        instance: em.instance,
        node: em.node,
        locus: locusAt(em.src),
        ...(em.scope ? { scope: em.scope } : {}),
        parts: em.parts.map((p) => ({ concept: p.target, sign: p.sign < 0 ? -1 : 1, share: p.frac })),
        progress: em.duration > 0 ? clamp((this.t - em.born) / em.duration, 0, 1) : 1,
        rate: em.rate,
        remaining: em.remaining,
      })),
      modifiers: this.modifiers.map((m) => ({
        id: m.id,
        instance: m.instance,
        node: m.node,
        locus: m.locus,
        ...(m.scope ? { scope: m.scope } : {}),
        concept: m.target,
        strength: m.strength,
        remaining: m.flux,
        endsAt: m.endAt,
      })),
      gates: this.gates.map((g) => ({
        id: g.id,
        instance: g.instance,
        node: g.nodeIdx,
        locus: locusAt(g.src),
        ...(g.scope ? { scope: g.scope } : {}),
        trigger: g.node.trigger,
        ready: g.ready,
        remaining: g.remaining,
        endsAt: g.endAt,
      })),
      joins: [...this.joins].map(([instance, j]) => ({
        instance,
        locus: j.lastLocus,
        held: j.raw * j.scale,
        arrivals: j.arrivals.size,
      })),
    };
  }
}

export class Performer<L = unknown> {
  readonly caps: WorldCapabilities;
  readonly limits: SafetyLimits;
  private readonly reg: LexiconRegistry;
  private readonly adapter: Adapter<L>;
  private readonly onEvent: ((e: PerformerEvent<L>) => void) | undefined;
  private readonly recordTrace: boolean;
  private readonly runs: Run<L>[] = [];
  private nextId = 1;
  private seq = 0;

  constructor(opts: PerformerOptions<L>) {
    this.reg = opts.registry;
    this.adapter = opts.adapter;
    this.onEvent = opts.onEvent;
    this.recordTrace = opts.recordTrace ?? true;
    const l = { ...DEFAULT_LIMITS };
    for (const [k, v] of Object.entries(opts.limits ?? {}) as Array<[keyof SafetyLimits, number]>) {
      if (Number.isFinite(v) && v >= 0) l[k] = Math.min(v, DEFAULT_LIMITS[k]);
    }
    this.limits = l;
    this.caps = this.adapter.capabilities();
  }

  get busy(): boolean {
    return this.runs.some((r) => !r.done);
  }

  /** Project, canonicalise and start a Magic. Only an explicit lexicon pin mismatch is refused. */
  perform(input: unknown, cast: Cast<L>): MagicRun<L> {
    const magic = canonicalizeMagic(input, this.reg);
    for (const [id, h] of Object.entries(magic.pins ?? {})) {
      if (this.reg.hash(id) !== h) throw new Error(`lexicon pin mismatch for '${id}': magic was authored against a different version`);
    }
    const budget = clamp(finiteOr(cast.budget, 0), 0, this.limits.maxBudget);
    const plan = new BindingPlan(this.reg, this.caps, typeof this.adapter.launchCarrier === 'function').prepare(magic);
    const run = new Run<L>(this.nextId++, magic, plan, budget, cast.source, this.recordTrace);
    let used = 0;
    magic.instances.forEach((inst, i) => {
      const w = magic.entry[i] ?? 0;
      used += w;
      if (w > 0) {
        if (inst.join === 'all' && run.incoming.get(i)?.has('entry')) {
          this.arrive(run, i, 'entry', { instance: -1, port: -1 }, { locus: cast.locus }, budget * w);
        } else {
          this.enterInstance(run, i, { locus: cast.locus }, budget * w);
        }
      }
    });
    run.ledger.dissipate('entry-sink', budget * (1 - used));
    this.runs.push(run);
    this.drain(run);
    this.finishTick(run);
    return run;
  }

  tick(dtIn: number): void {
    const dt = clamp(finiteOr(dtIn, 0), 0, 1);
    for (const run of this.runs) if (!run.done) this.step(run, dt);
    for (let i = this.runs.length - 1; i >= 0; i--) if (this.runs[i]!.done) this.runs.splice(i, 1);
  }

  cancel(handle: MagicRun<L>): void {
    const run = this.runs.find((r) => r.id === handle.id);
    if (run && !run.done) this.abort(run, 'cancelled');
  }

  // ---- scheduling --------------------------------------------------------------------------

  private emitEvent(run: Run<L>, e: Omit<PerformerEvent<L>, 'run' | 't'>): void {
    this.onEvent?.({ run: run.id, t: run.t, ...e });
  }

  private enterInstance(run: Run<L>, instance: number, src: LocusSrc<L>, flux: number): void {
    if (!(flux > 0)) return;
    const def = run.defOf(instance);
    if (!def.nodes.length) return run.ledger.dissipate('empty-spell', flux);
    let used = 0;
    def.nodes.forEach((n, ni) => {
      const w = def.entry[ni] ?? 0;
      used += w;
      if (w > 0) this.schedule(run, instance, ni, n, src, flux * w);
    });
    run.ledger.dissipate('spell-entry-sink', flux * (1 - used));
  }

  private schedule(run: Run<L>, instance: number, nodeIdx: number, node: FlowNode, src: LocusSrc<L>, flux: number): void {
    if (!(flux > 0)) return;
    run.queue.push({ at: run.t + node.onset, seq: this.seq++, instance, nodeIdx, node, src, flux });
    run.queued += flux;
  }

  private hostDead(src: LocusSrc<L>): boolean {
    return 'carrier' in src && !src.carrier.alive;
  }

  private step(run: Run<L>, dt: number): void {
    run.t += dt;
    run.tickActivations = 0;
    run.tickDeliveries = 0;
    this.drain(run);
    this.updateCarriers(run, dt);
    this.drain(run);
    this.updateEmitters(run, dt);
    this.updateModifiers(run, dt);
    this.updateGates(run, dt);
    this.drain(run);
    this.joinTimeouts(run);
    if (run.t >= this.limits.maxDuration) this.abort(run, 'max-duration');
    this.finishTick(run);
  }

  private finishTick(run: Run<L>): void {
    const imb = run.ledger.imbalance(run.held());
    if (imb > run.maxImbalance) run.maxImbalance = imb;
    if (
      !run.done &&
      run.queue.size === 0 &&
      run.emitters.length === 0 &&
      run.modifiers.length === 0 &&
      run.gates.length === 0 &&
      run.joins.size === 0 &&
      !run.carriers.some((c) => c.alive)
    ) {
      run.done = true;
      this.emitEvent(run, { type: 'done' });
    }
  }

  private drain(run: Run<L>): void {
    while (run.queue.size && run.queue.peek()!.at <= run.t + 1e-9) {
      const p = run.queue.pop()!;
      run.queued = run.queue.size ? run.queued - p.flux : 0;
      if (++run.tickActivations > this.limits.maxActivationsPerTick) {
        run.stats.limitHits++;
        run.ledger.dissipate('limit:activations', p.flux);
        continue;
      }
      this.activate(run, p);
    }
  }

  private processes(run: Run<L>): number {
    return run.emitters.length + run.modifiers.length + run.gates.length;
  }

  private activate(run: Run<L>, p: Pending<L>): void {
    if (p.flux < run.eps) {
      run.ledger.dissipate('quantum', p.flux);
      return;
    }
    run.stats.activations++;
    const locus = locusAt(p.src);
    this.emitEvent(run, { type: 'activate', instance: p.instance, node: p.nodeIdx, role: p.node.role, locus, flux: p.flux });
    switch (p.node.role) {
      case 'emit':
        return this.startEmit(run, p, p.node, locus);
      case 'modulate':
        return this.startModulate(run, p, p.node, locus);
      case 'propagate':
        return this.startPropagate(run, p, p.node, locus);
      case 'gate':
        return this.startGate(run, p, p.node);
      case 'port':
        return this.relayPort(run, p, p.node);
    }
  }

  // ---- P3 budget-scaled modulation aspect pricing (shared across emit, gate, propagate) ----

  private resolveAspectsP3(
    run: Run<L>,
    channels: readonly Channel[],
    eMods: number,
    life: number,
  ): { resolved: ResolvedAspect[]; burns: Burn[]; unsupported: number; unused: number } {
    if (!channels.length || !(eMods > 0)) return { resolved: [], burns: [], unsupported: 0, unused: eMods };
    const wsum = channels.reduce((a, c) => a + c.weight, 0);
    if (!(wsum > 0)) return { resolved: [], burns: [], unsupported: 0, unused: eMods };
    const resolved: ResolvedAspect[] = [];
    const burns: Burn[] = [];
    let unsupported = 0;
    let unused = 0;
    for (const ch of channels) {
      const em = (eMods * ch.weight) / wsum;
      const res = run.plan.aspectRoute(ch.concept);
      unsupported += em * (1 - res.efficiency);
      for (const r of res.routes) {
        const alloc = em * r.weight;
        const decl = this.reg.flux(r.target);
        if (!decl || decl.kind !== 'modulation') {
          unsupported += alloc;
          continue;
        }
        const rawStr = clamp(ch.value * r.sign, -1, 1);
        const needed = decl.cost * Math.abs(rawStr) * life;
        let effStr = rawStr;
        let used = 0;
        if (needed <= 1e-15) {
          unused += alloc;
        } else if (alloc >= needed) {
          used = needed;
          unused += alloc - needed;
        } else {
          const scale = alloc / needed;
          effStr = rawStr * scale;
          used = alloc;
        }
        resolved.push({ concept: r.target, value: modifierValue(decl, effStr), strength: effStr });
        if (used > 0) burns.push({ target: r.target, flux: used, rate: used / life, sign: effStr });
      }
    }
    return { resolved, burns, unsupported, unused };
  }

  private stepBurns(run: Run<L>, burns: Burn[], dt: number, locus: L): void {
    for (const b of burns) {
      if (!(b.flux > 0)) continue;
      const spend = Math.min(b.flux, b.rate * dt);
      b.flux -= spend;
      run.ledger.deliver(b.target, spend, locus, run.t, b.sign);
    }
  }

  // ---- emit --------------------------------------------------------------------------------

  private startEmit(run: Run<L>, p: Pending<L>, node: EmitNode, locus: L): void {
    const isCont = node.duration > INSTANT;
    if (isCont && this.processes(run) >= this.limits.maxProcesses) {
      run.stats.limitHits++;
      return run.ledger.dissipate('limit:processes', p.flux);
    }
    const aspectShare = node.aspects.reduce((a, c) => a + c.weight, 0);
    const eAspects = p.flux * aspectShare;
    const eBody = p.flux * (1 - aspectShare);
    const life = Math.max(node.duration, INSTANT);
    const asp = this.resolveAspectsP3(run, node.aspects, eAspects, life);
    run.ledger.dissipate('unsupported', asp.unsupported);
    run.ledger.dissipate('unused', asp.unused);

    const parts: Part[] = [];
    let wsum = 0;
    let routed = 0;
    for (const ch of node.channels) {
      wsum += ch.weight;
      const res = run.plan.route(ch.concept);
      for (const r of res.routes) parts.push({ target: r.target, frac: ch.weight * r.weight, sign: ch.value * r.sign });
      routed += ch.weight * res.efficiency;
      run.ledger.dissipate('unsupported', eBody * ch.weight * (1 - res.efficiency));
    }
    run.ledger.dissipate('channel-sink', eBody * (1 - wsum));
    const live = eBody * routed;
    const scope = run.plan.resolveScopeUse(node.scope);

    if (!isCont) {
      for (const b of asp.burns) run.ledger.deliver(b.target, b.flux, locus, run.t, b.sign);
      if (!(routed > 0)) return;
      for (const part of parts) part.frac /= routed;
      return this.deliver(run, scope, asp.resolved, parts, live, locus, 0, 0);
    }

    if (!(routed > 0)) {
      for (const b of asp.burns) run.ledger.dissipate('unused', b.flux);
      return;
    }
    for (const part of parts) part.frac /= routed;
    run.emitters.push({
      id: run.nextInstance++,
      instance: p.instance,
      node: p.nodeIdx,
      ...(scope ? { scope } : {}),
      aspects: asp.resolved,
      src: p.src,
      parts,
      burns: asp.burns,
      remaining: live,
      rate: live / node.duration,
      born: run.t,
      duration: node.duration,
    });
  }

  private deliver(
    run: Run<L>,
    scope: ScopeUse | undefined,
    aspects: readonly ResolvedAspect[],
    parts: readonly Part[],
    flux: number,
    locus: L,
    progress: number,
    elapsed: number,
  ): void {
    for (const part of parts) {
      const e = flux * part.frac;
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
          concept: part.target,
          amount,
          locus,
          ...(scope ? { scope } : {}),
          aspects,
          progress,
          elapsed,
          source: run.source,
        });
        absorbed = clamp(finiteOr(rc?.absorbed, 0), 0, Math.abs(amount));
      } catch {
        run.stats.adapterErrors++;
      }
      run.stats.deliveries++;
      const ea = Math.min(e, absorbed * cost);
      run.ledger.deliver(part.target, ea, locus, run.t, part.sign);
      run.ledger.dissipate('unabsorbed', e - ea);
    }
  }

  private updateEmitters(run: Run<L>, dt: number): void {
    const keep: EmitterInst<L>[] = [];
    for (const em of run.emitters) {
      if (this.hostDead(em.src)) {
        run.ledger.dissipate('host-ended', em.remaining);
        for (const b of em.burns) run.ledger.dissipate('host-ended', b.flux);
        continue;
      }
      const locus = locusAt(em.src);
      const chunk = Math.min(em.remaining, em.rate * dt);
      em.remaining -= chunk;
      const elapsed = run.t - em.born;
      const progress = clamp(elapsed / em.duration, 0, 1);
      this.deliver(run, em.scope, em.aspects, em.parts, chunk, locus, progress, elapsed);
      this.stepBurns(run, em.burns, dt, locus);
      if (em.remaining > run.eps * 1e-6) {
        keep.push(em);
      } else {
        run.ledger.dissipate('quantum', em.remaining);
        for (const b of em.burns) run.ledger.deliver(b.target, b.flux, locus, run.t, b.sign);
      }
    }
    run.emitters = keep;
  }

  // ---- modulate (M2 billing: adapter-supplied costScale, default 1) ------------------------

  private startModulate(run: Run<L>, p: Pending<L>, node: ModulateNode, locus: L): void {
    const scope = run.plan.resolveScopeUse(node.scope);
    let wsum = 0;
    for (const ch of node.channels) {
      wsum += ch.weight;
      const eCh = p.flux * ch.weight;
      const res = run.plan.route(ch.concept);
      run.ledger.dissipate('unsupported', eCh * (1 - res.efficiency));
      for (const r of res.routes) {
        const e = eCh * r.weight;
        const decl = this.reg.flux(r.target);
        if (!decl || decl.kind !== 'modulation' || !this.adapter.applyModifier) {
          run.ledger.dissipate('unsupported', e);
          continue;
        }
        const strength = clamp(ch.value * r.sign, -1, 1);
        const baseRate = decl.cost * Math.abs(strength);
        if (!(baseRate > 0) || this.processes(run) >= this.limits.maxProcesses) {
          if (baseRate > 0) run.stats.limitHits++;
          run.ledger.dissipate(baseRate > 0 ? 'limit:processes' : 'unused', e);
          continue;
        }
        let handle: ModifierHandle | null = null;
        let costScale = 1;
        try {
          const applied = this.adapter.applyModifier({
            concept: r.target,
            value: modifierValue(decl, strength),
            strength,
            locus,
            ...(scope ? { scope } : {}),
            source: run.source,
          });
          if (typeof applied === 'number') {
            handle = applied;
          } else if (applied && typeof applied === 'object' && typeof applied.handle === 'number') {
            handle = applied.handle;
            if (typeof applied.costScale === 'number' && Number.isFinite(applied.costScale) && applied.costScale > 0) {
              costScale = applied.costScale;
            }
          }
        } catch {
          run.stats.adapterErrors++;
        }
        if (handle === null) {
          run.ledger.dissipate('unabsorbed', e);
          continue;
        }
        const rate = baseRate * costScale;
        const dur = Math.min(node.duration, e / rate);
        const used = rate * dur;
        run.ledger.dissipate('unused', e - used);
        if (dur <= 1e-12 || used <= 0) {
          try {
            this.adapter.revokeModifier?.(handle);
          } catch {
            run.stats.adapterErrors++;
          }
          run.ledger.dissipate('unused', used);
          continue;
        }
        run.stats.modifiersApplied++;
        const id = run.nextInstance++;
        run.modifiers.push({
          id,
          instance: p.instance,
          node: p.nodeIdx,
          handle,
          target: r.target,
          strength,
          flux: used,
          rate,
          endAt: run.t + dur,
          src: p.src,
          locus,
          ...(scope ? { scope } : {}),
        });
        this.emitEvent(run, { type: 'modifier-apply', instance: p.instance, node: p.nodeIdx, id, locus, flux: used, detail: r.target });
      }
    }
    run.ledger.dissipate('channel-sink', p.flux * (1 - wsum));
  }

  private revoke(run: Run<L>, m: ModifierInst<L>): void {
    try {
      this.adapter.revokeModifier?.(m.handle);
    } catch {
      run.stats.adapterErrors++;
    }
    run.stats.modifiersRevoked++;
    this.emitEvent(run, { type: 'modifier-revoke', instance: m.instance, node: m.node, id: m.id, locus: m.locus, detail: m.target });
  }

  private updateModifiers(run: Run<L>, dt: number): void {
    const keep: ModifierInst<L>[] = [];
    for (const m of run.modifiers) {
      if (this.hostDead(m.src)) {
        run.ledger.dissipate('host-ended', m.flux);
        m.flux = 0;
        this.revoke(run, m);
        continue;
      }
      if ('carrier' in m.src) {
        m.locus = locusAt(m.src);
        try {
          this.adapter.moveModifier?.(m.handle, m.locus);
        } catch {
          run.stats.adapterErrors++;
        }
      }
      const spend = Math.min(m.flux, m.rate * dt);
      m.flux -= spend;
      run.ledger.deliver(m.target, spend, m.locus, run.t, m.strength);
      if (run.t >= m.endAt - 1e-9 || m.flux <= run.eps * 1e-6) {
        run.ledger.deliver(m.target, m.flux, m.locus, run.t, m.strength);
        m.flux = 0;
        this.revoke(run, m);
      } else {
        keep.push(m);
      }
    }
    run.modifiers = keep;
  }

  // ---- propagate (opaque Locus carriers + P3 budget-scaled modifiers) ----------------------

  private startPropagate(run: Run<L>, p: Pending<L>, node: PropagateNode, locus: L): void {
    if (typeof this.adapter.launchCarrier !== 'function') return run.ledger.dissipate('unsupported', p.flux);
    const overhead = p.flux * PROPAGATE_OVERHEAD;
    run.ledger.dissipate('launch', overhead);
    const payload = p.flux - overhead;

    const full = Math.floor(node.count + 1e-9);
    const frac = node.count - full;
    const weights = [...Array.from({ length: full }, () => 1), ...(frac > 1e-6 ? [frac] : [])];
    const wsum = weights.reduce((a, b) => a + b, 0);

    const outEdges = run.edgesOf(p.instance, p.nodeIdx);
    const edgeSum = outEdges.reduce((a, e) => a + e.weight, 0);
    const modShare = node.modifiers.reduce((a, c) => a + c.weight, 0);
    const scope = run.plan.resolveScopeUse(node.scope);
    const life = Math.max(node.duration, INSTANT);
    const def = run.defOf(p.instance);

    weights.forEach((w, i) => {
      const e = (payload * w) / wsum;
      if (run.carriers.filter((c) => c.alive).length >= this.limits.maxCarriers) {
        run.stats.limitHits++;
        return run.ledger.dissipate('limit:carriers', e);
      }
      const p3 = this.resolveAspectsP3(run, node.modifiers, e * modShare, life);
      let handle: CarrierHandle | null = null;
      try {
        handle =
          this.adapter.launchCarrier!({
            locus,
            index: i,
            count: node.count,
            ...(scope ? { scope } : {}),
            modifiers: p3.resolved,
            source: run.source,
          }) ?? null;
      } catch {
        run.stats.adapterErrors++;
      }
      if (handle === null) return run.ledger.dissipate('unabsorbed', e);

      run.ledger.dissipate('unsupported', p3.unsupported);
      run.ledger.dissipate('unused', p3.unused);

      const c: CarrierInst<L> = {
        id: run.nextInstance++,
        instance: p.instance,
        node: p.nodeIdx,
        locus,
        endLocus: null,
        endAt: run.t + node.duration,
        alive: true,
        endEdges: [],
        expireEdges: [],
        contactEdges: [],
        burns: p3.burns,
        handle,
      };
      const kids = e * (1 - modShare);
      for (const ed of outEdges) {
        const ec = kids * ed.weight;
        if (ed.event === 'start') {
          const target = def.nodes[ed.to];
          if (target) this.schedule(run, p.instance, ed.to, target, { carrier: c }, ec);
          else run.ledger.dissipate('sink', ec);
        } else if (ed.event === 'end') {
          c.endEdges.push({ to: ed.to, flux: ec, per: ec });
        } else if (ed.event === 'expire') {
          c.expireEdges.push({ to: ed.to, flux: ec, per: ec });
        } else {
          c.contactEdges.push({ to: ed.to, flux: ec, per: ec * node.perContact });
        }
      }
      run.carriers.push(c);
      run.stats.carriersSpawned++;
      run.ledger.dissipate('sink', kids * (1 - edgeSum));
      this.emitEvent(run, { type: 'carrier-spawn', instance: p.instance, node: p.nodeIdx, id: c.id, locus: c.locus, flux: e });
    });
    run.stats.maxCarriersAlive = Math.max(run.stats.maxCarriersAlive, run.carriers.filter((c) => c.alive).length);
  }

  private fireContact(run: Run<L>, c: CarrierInst<L>, contactLocus: L): void {
    const def = run.defOf(c.instance);
    for (const h of c.contactEdges) {
      const e = Math.min(h.flux, h.per);
      h.flux -= e;
      const target = def.nodes[h.to];
      if (target) this.schedule(run, c.instance, h.to, target, { locus: contactLocus }, e);
      else run.ledger.dissipate('sink', e);
    }
  }

  private endCarrier(run: Run<L>, c: CarrierInst<L>, why: 'contact' | 'expire', finalLocus: L): void {
    c.alive = false;
    c.endLocus = finalLocus;
    const def = run.defOf(c.instance);
    for (const h of c.endEdges) {
      const target = def.nodes[h.to];
      if (target) this.schedule(run, c.instance, h.to, target, { locus: finalLocus }, h.flux);
      else run.ledger.dissipate('sink', h.flux);
    }
    for (const h of c.expireEdges) {
      if (why === 'expire') {
        const target = def.nodes[h.to];
        if (target) this.schedule(run, c.instance, h.to, target, { locus: finalLocus }, h.flux);
        else run.ledger.dissipate('sink', h.flux);
      } else {
        run.ledger.dissipate('expire-missed', h.flux);
      }
    }
    for (const h of c.contactEdges) run.ledger.dissipate('contact-unused', h.flux);
    for (const b of c.burns) run.ledger.dissipate('unused', b.flux);
    c.endEdges = [];
    c.expireEdges = [];
    c.contactEdges = [];
    c.burns = [];
    this.release(run, c);
    this.emitEvent(run, { type: 'carrier-end', instance: c.instance, node: c.node, id: c.id, locus: finalLocus, detail: why });
  }

  private release(run: Run<L>, c: CarrierInst<L>): void {
    if (c.handle === null) return;
    try {
      this.adapter.releaseCarrier?.(c.handle);
    } catch {
      run.stats.adapterErrors++;
    }
    c.handle = null;
  }

  private updateCarriers(run: Run<L>, dt: number): void {
    for (const c of run.carriers) {
      if (!c.alive) continue;
      this.track(run, c);
      if (c.alive) this.stepBurns(run, c.burns, dt, c.locus);
    }
    run.carriers = run.carriers.filter((c) => c.alive);
  }

  private track(run: Run<L>, c: CarrierInst<L>): void {
    let state: CarrierState<L> | null = null;
    try {
      state = this.adapter.trackCarrier?.(c.handle!) ?? null;
    } catch {
      run.stats.adapterErrors++;
    }
    if (!state) return this.endCarrier(run, c, 'contact', c.locus);
    c.locus = state.locus;
    let lastContactLocus: L | null = null;
    for (const hit of Array.isArray(state.contacts) ? state.contacts : []) {
      this.fireContact(run, c, hit.locus);
      this.emitEvent(run, {
        type: 'carrier-contact',
        instance: c.instance,
        node: c.node,
        id: c.id,
        locus: hit.locus,
        detail: hit.detail ?? 'contact',
      });
      lastContactLocus = hit.locus;
    }
    if (state.stopped) {
      if (lastContactLocus !== null) this.drain(run);
      const endLocus = lastContactLocus ?? c.locus;
      c.locus = endLocus;
      return this.endCarrier(run, c, 'contact', endLocus);
    }
    if (run.t >= c.endAt - 1e-9) this.endCarrier(run, c, 'expire', c.locus);
  }

  // ---- gate (formerly react) ---------------------------------------------------------------

  private startGate(run: Run<L>, p: Pending<L>, node: GateNode): void {
    if (this.processes(run) >= this.limits.maxProcesses) {
      run.stats.limitHits++;
      return run.ledger.dissipate('limit:processes', p.flux);
    }
    const aspectShare = node.aspects.reduce((a, c) => a + c.weight, 0);
    const eAspects = p.flux * aspectShare;
    const eBody = p.flux * (1 - aspectShare);
    const life = Math.max(node.duration, INSTANT);
    const asp = this.resolveAspectsP3(run, node.aspects, eAspects, life);
    run.ledger.dissipate('unsupported', asp.unsupported);
    run.ledger.dissipate('unused', asp.unused);

    const sense = node.trigger === 'sense' && node.sensor ? run.plan.senseRoute(node.sensor) : null;
    const scope = run.plan.resolveScopeUse(node.scope);
    const g: GateInst<L> = {
      id: run.nextInstance++,
      instance: p.instance,
      nodeIdx: p.nodeIdx,
      node,
      ...(scope ? { scope } : {}),
      aspects: asp.resolved,
      burns: asp.burns,
      src: p.src,
      e0: eBody,
      remaining: eBody,
      born: run.t,
      endAt: run.t + node.duration,
      ready: 1,
      lastT: run.t,
      sense,
    };
    // Instant gates (duration <= INSTANT, e.g. contact sense-checks like Crit-on-Wet) evaluate
    // immediately in activation order (symmetric with instant `emit`), before sibling `end` bursts
    // queued later in the same tick can destroy or alter the sensed target.
    if (node.duration <= INSTANT) {
      const locus = locusAt(g.src);
      const s = this.triggerStrength(run, g, locus);
      const spent = Math.min(1, Math.max(0, s));
      if (s * spent > 1e-9) this.fireGate(run, g, locus, s * spent);
      run.ledger.dissipate('react-expired', g.remaining);
      for (const b of g.burns) run.ledger.deliver(b.target, b.flux, locus, run.t, b.sign);
      return;
    }
    run.gates.push(g);
  }

  private triggerStrength(run: Run<L>, g: GateInst<L>, locus: L): number {
    if (g.node.trigger === 'periodic') return 1;
    if (!g.sense) return 0;
    let raw = 0;
    const elapsed = run.t - g.born;
    for (const term of g.sense.terms) {
      let v = Number.NaN;
      try {
        v = this.adapter.sense({
          concept: term.target,
          locus,
          ...(g.scope ? { scope: g.scope } : {}),
          aspects: g.aspects,
          elapsed,
          source: run.source,
        });
      } catch {
        run.stats.adapterErrors++;
      }
      raw += finiteOr(v, 0) * term.factor;
    }
    return senseStrength(raw, g.node.threshold, g.node.polarity);
  }

  private updateGates(run: Run<L>, dt: number): void {
    const keep: GateInst<L>[] = [];
    for (const g of run.gates) {
      const dead = this.hostDead(g.src);
      if (dead || g.remaining < run.eps) {
        const why = dead ? 'host-ended' : 'react-expired';
        run.ledger.dissipate(why, g.remaining);
        for (const b of g.burns) run.ledger.dissipate(why, b.flux);
        continue;
      }
      const locus = locusAt(g.src);
      this.stepBurns(run, g.burns, dt, locus);
      const now = Math.min(run.t, g.endAt);
      const avail = g.ready + Math.max(0, now - g.lastT) / g.node.cooldown;
      g.lastT = now;
      g.ready = Math.min(1, avail);
      const final = run.t >= g.endAt - 1e-9;
      if (avail >= 1 - 1e-9 || final) {
        const s = this.triggerStrength(run, g, locus);
        const spent = Math.min(1, Math.max(0, avail - (1 - s)));
        if (s * spent > 1e-9) {
          g.ready = avail - spent;
          this.fireGate(run, g, locus, s * spent);
        }
      }
      if (final) {
        run.ledger.dissipate('react-expired', g.remaining);
        for (const b of g.burns) run.ledger.deliver(b.target, b.flux, locus, run.t, b.sign);
      } else {
        keep.push(g);
      }
    }
    run.gates = keep;
  }

  private fireGate(run: Run<L>, g: GateInst<L>, locus: L, amount: number): void {
    const e = Math.min(g.remaining, amount * g.node.perFire * g.e0);
    g.remaining -= e;
    run.stats.fires++;
    let firedLocus = locus;
    if (g.aspects.length && this.adapter.evolveLocus) {
      try {
        firedLocus = this.adapter.evolveLocus(locus, g.aspects, Math.max(0, run.t - g.born));
      } catch {
        run.stats.adapterErrors++;
      }
    }
    const def = run.defOf(g.instance);
    const edges = run.edgesOf(g.instance, g.nodeIdx);
    let shares = 0;
    for (const ed of edges) {
      shares += ed.weight;
      const target = def.nodes[ed.to];
      if (target) this.schedule(run, g.instance, ed.to, target, { locus: firedLocus }, e * ed.weight);
      else run.ledger.dissipate('sink', e * ed.weight);
    }
    run.ledger.dissipate('sink', e * (1 - shares));
    this.emitEvent(run, {
      type: 'fire',
      instance: g.instance,
      node: g.nodeIdx,
      id: g.id,
      locus: firedLocus,
      flux: e,
      ...(amount < 1 - 1e-9 ? { detail: `partial ${+amount.toFixed(4)}` } : {}),
    });
  }

  // ---- port & Magic instance joins (join:'all' lives exclusively here!) --------------------

  private relayPort(run: Run<L>, p: Pending<L>, node: PortNode): void {
    const key = `${p.instance}:${node.port}`;
    let used = 0;
    const from = { instance: p.instance, port: node.port };
    for (const t of run.out.get(key) ?? []) {
      used += t.weight;
      this.arrive(run, t.to, key, from, p.src, p.flux * t.weight);
    }
    run.ledger.dissipate('relay-sink', p.flux * (1 - used));
  }

  private arrive(run: Run<L>, j: number, key: string, from: { instance: number; port: number }, src: LocusSrc<L>, flux: number): void {
    const inst = run.magic.instances[j];
    const def = inst ? run.magic.defs[inst.spell] : undefined;
    if (!inst || !def?.nodes.length) return run.ledger.dissipate('empty-spell', flux);
    const locus = locusAt(src);
    this.emitEvent(run, { type: 'arrive', instance: j, from, locus, flux });
    if (inst.join === 'each') return this.enterInstance(run, j, src, flux);

    let open = run.joins.get(j);
    if (open && !this.fadeJoin(run, j, open)) open = undefined;
    const js: JoinState<L> = open ?? { arrivals: new Set(), entries: [], raw: 0, scale: 1, firstAt: run.t, lastLocus: locus };
    run.joins.set(j, js);
    js.arrivals.add(key);
    js.entries.push({ locus, weight: flux });
    js.lastLocus = locus;
    js.raw += flux;
    run.ledger.dissipate('join-late', flux * (1 - js.scale));

    if (js.arrivals.size >= (run.incoming.get(j)?.size ?? 0)) {
      const E = js.raw * js.scale;
      let merged: L = locus;
      if (this.adapter.mergeLoci) {
        try {
          merged = this.adapter.mergeLoci(js.entries);
        } catch {
          run.stats.adapterErrors++;
        }
      }
      run.joins.delete(j);
      this.emitEvent(run, { type: 'join', instance: j, locus: merged, flux: E });
      this.enterInstance(run, j, { locus: merged }, E);
    }
  }

  private fadeJoin(run: Run<L>, j: number, js: JoinState<L>): boolean {
    const s = joinFactor(run.t - js.firstAt, run.magic.instances[j]?.window ?? 0);
    if (s < js.scale) {
      run.ledger.dissipate('join-late', js.raw * (js.scale - s));
      js.scale = s;
    }
    if (js.scale > 1e-12) return true;
    run.ledger.dissipate('join-timeout', js.raw * js.scale);
    js.scale = 0;
    run.joins.delete(j);
    this.emitEvent(run, { type: 'join-timeout', instance: j, locus: js.lastLocus, flux: js.raw });
    return false;
  }

  private joinTimeouts(run: Run<L>): void {
    for (const [j, js] of [...run.joins]) this.fadeJoin(run, j, js);
  }

  // ---- cancellation ------------------------------------------------------------------------

  private abort(run: Run<L>, reason: string): void {
    for (const m of run.modifiers) {
      this.revoke(run, m);
      run.ledger.dissipate(reason, m.flux);
    }
    for (const em of run.emitters) {
      run.ledger.dissipate(reason, em.remaining);
      for (const b of em.burns) run.ledger.dissipate(reason, b.flux);
    }
    for (const g of run.gates) {
      run.ledger.dissipate(reason, g.remaining);
      for (const b of g.burns) run.ledger.dissipate(reason, b.flux);
    }
    for (const p of run.queue.values()) run.ledger.dissipate(reason, p.flux);
    for (const j of run.joins.values()) run.ledger.dissipate(reason, j.raw * j.scale);
    for (const c of run.carriers) {
      if (!c.alive) continue;
      for (const e of [...c.endEdges, ...c.expireEdges, ...c.contactEdges]) run.ledger.dissipate(reason, e.flux);
      for (const b of c.burns) run.ledger.dissipate(reason, b.flux);
    }
    run.modifiers = [];
    run.emitters = [];
    run.gates = [];
    run.queue.clear();
    run.queued = 0;
    run.joins.clear();
    for (const c of run.carriers) {
      c.alive = false;
      c.endEdges = [];
      c.expireEdges = [];
      c.contactEdges = [];
      c.burns = [];
      this.release(run, c);
    }
    run.carriers = [];
    run.cancelled = true;
    this.emitEvent(run, { type: 'cancel', detail: reason });
    this.finishTick(run);
  }
}
