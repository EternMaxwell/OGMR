/**
 * Per-cast runtime state (`Run<L>`) and public run-view/event/stats types for the OGMR Performer.
 */
import type { SenseRoute } from '../format/resolve.ts';
import { QUANTUM, type Role } from '../format/spec.ts';
import type { ConceptRef, FlowEdge, FlowNode, GateNode, Magic, ScopeUse, SpellDef } from '../format/types.ts';
import { MinHeap } from '../util/heap.ts';
import { clamp } from '../util/math.ts';
import type { BindingPlan } from './binding.ts';
import { Ledger } from './ledger.ts';
import type { Adapter, CarrierHandle, ModifierHandle, ResolvedAspect } from './port.ts';
import type { SafetyLimits } from '../format/spec.ts';
import type { LexiconRegistry } from '../format/lexicon.ts';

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

export interface Burn {
  target: ConceptRef;
  flux: number;
  rate: number;
  sign: number;
}

export interface HeldEdge {
  to: number;
  flux: number;
  per: number;
}

export interface CarrierInst<L> {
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

export type LocusSrc<L> = { locus: L } | { carrier: CarrierInst<L> };

export interface Pending<L> {
  at: number;
  seq: number;
  instance: number;
  nodeIdx: number;
  node: FlowNode;
  src: LocusSrc<L>;
  flux: number;
}

export interface Part {
  target: ConceptRef;
  frac: number;
  sign: number;
}

export interface EmitterInst<L> {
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

export interface ModifierInst<L> {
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

export interface GateInst<L> {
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

export interface JoinState<L> {
  arrivals: Set<string>;
  entries: Array<{ locus: L; weight: number }>;
  raw: number;
  scale: number;
  firstAt: number;
  lastLocus: L;
}

export function locusAt<L>(src: LocusSrc<L>): L {
  if ('locus' in src) return src.locus;
  return !src.carrier.alive && src.carrier.endLocus !== null ? src.carrier.endLocus : src.carrier.locus;
}

export function hostDead<L>(src: LocusSrc<L>): boolean {
  return 'carrier' in src && !src.carrier.alive;
}

function sumFlux(list: readonly { flux: number }[]): number {
  let s = 0;
  for (let i = 0; i < list.length; i++) s += list[i]!.flux;
  return s;
}

export class Run<L> implements MagicRun<L> {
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
  aliveCarriers = 0;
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

  defOf(instance: number): SpellDef {
    return this.magic.defs[this.magic.instances[instance]!.spell]!;
  }

  isIdle(): boolean {
    return (
      this.queue.size === 0 &&
      this.emitters.length === 0 &&
      this.modifiers.length === 0 &&
      this.gates.length === 0 &&
      this.joins.size === 0 &&
      this.aliveCarriers === 0
    );
  }

  held(): number {
    let h = this.queued;
    for (const c of this.carriers) {
      if (!c.alive) continue;
      h += sumFlux(c.endEdges) + sumFlux(c.expireEdges) + sumFlux(c.contactEdges) + sumFlux(c.burns);
    }
    for (const em of this.emitters) h += em.remaining + sumFlux(em.burns);
    for (const m of this.modifiers) h += m.flux;
    for (const g of this.gates) h += g.remaining + sumFlux(g.burns);
    for (const j of this.joins.values()) h += j.raw * j.scale;
    return h;
  }

  view(): RunView<L> {
    return {
      t: this.t,
      carriers: this.carriers
        .filter((c) => c.alive)
        .map((c) => ({
          id: c.id,
          instance: c.instance,
          node: c.node,
          locus: c.locus,
          held: sumFlux(c.endEdges) + sumFlux(c.expireEdges) + sumFlux(c.contactEdges) + sumFlux(c.burns),
        })),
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
