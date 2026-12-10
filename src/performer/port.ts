/**
 * The OGMR Adapter port (`0013` / Edition 11 — 100% dimension-agnostic).
 *
 * The Performer only orchestrates timing, causal flow, concept resolution and flux accounting;
 * every spatial, topological, physical or social meaning lives inside the opaque `Locus` handle
 * and lexicon concepts interpreted solely by the Adapter.
 */
import type { ConceptRef, ScopeUse } from '../format/types.ts';

export interface Grounding {
  concept: ConceptRef;
  fidelity: 'native' | 'approx';
}

export interface WorldCapabilities {
  name: string;
  /** Grounded flux concepts (`signal` and `modulation`), in preference order. */
  groundings: Grounding[];
  /** `signal` concepts the world can observe (`sense`). */
  senses: ConceptRef[];
  /** `scope` concepts the world lays out (resolved along `refines`; fallback is world locus default). */
  scopes?: ConceptRef[];
  /** `modulation` concepts realised as continuous aspects on `emit`, `gate` or `propagate`. */
  aspects?: ConceptRef[];
}

/** A resolved, P3 budget-scaled modulation aspect or carrier modifier. */
export interface ResolvedAspect {
  concept: ConceptRef;
  /** Value in the modulation's algebra (multiplicative factor or offset). */
  value: number;
  /** Effective normalised strength in [-1, 1] after P3 budget scaling. */
  strength: number;
}

export interface Delivery<L = unknown> {
  concept: ConceptRef;
  /** Signed amount in the signal's own units (= routed flux / cost). */
  amount: number;
  /** Opaque world context handle. */
  locus: L;
  /** Resolved scope the world declared in `capabilities().scopes`, if any. */
  scope?: ScopeUse;
  /** Resolved continuous aspects attached to this emission (e.g. growth, direction mix). */
  aspects: readonly ResolvedAspect[];
  /** Normalised time progress in [0, 1] over continuous emission (0 for instant emissions). */
  progress: number;
  /** Elapsed time since this emission began. */
  elapsed: number;
  source?: unknown;
}

export interface Receipt {
  /** Magnitude actually absorbed, 0 <= absorbed <= |amount|. The rest dissipates in the ledger. */
  absorbed: number;
}

export interface SenseQuery<L = unknown> {
  concept: ConceptRef;
  locus: L;
  scope?: ScopeUse;
  aspects: readonly ResolvedAspect[];
  elapsed: number;
  source?: unknown;
}

export interface ModifierApplication<L = unknown> {
  concept: ConceptRef;
  value: number;
  strength: number;
  locus: L;
  scope?: ScopeUse;
  source?: unknown;
}

export type ModifierHandle = number;
/**
 * M2 billing return: either a bare handle (`costScale = 1`) or `{ handle, costScale? }` where
 * `costScale > 0` scales the flux rate (`rate = cost * |strength| * costScale`, e.g. 3D volume,
 * 2D area, affected actor count, or 1 for pure time).
 */
export type ModifierResult = ModifierHandle | { handle: ModifierHandle; costScale?: number };

export interface CarrierLaunch<L = unknown> {
  /** Parent opaque locus from which this propagating instance starts. */
  locus: L;
  /** Zero-based instance index among the `count` instances launched by this `propagate` node. */
  index: number;
  /** Continuous `count` parameter (so spatial kits compute smooth spread/fan directions). */
  count: number;
  /** Resolved launch/propagation scope (e.g. `ogmr.physical:ballistic` or `ogmr.social:rumor-spread`). */
  scope?: ScopeUse;
  /** Resolved P3 budget-scaled modulations realised on this carrier. */
  modifiers: readonly ResolvedAspect[];
  source?: unknown;
}

export interface CarrierContact<L = unknown> {
  /** Opaque contact locus (e.g. hit point + struck body in 3D, or reached actor in 0D social graph). */
  locus: L;
  /** Optional world-defined contact label (e.g. `'surface'`, `'body'`, `'actor'`, `'ward'`). */
  detail?: string;
}

export interface CarrierState<L = unknown> {
  /** Current opaque locus of the live carrier. */
  locus: L;
  /** Contacts reported since the last `trackCarrier` call, in order. */
  contacts: readonly CarrierContact<L>[];
  /** True when the world terminated/absorbed/stopped the carrier (coming to rest is NOT stopped). */
  stopped: boolean;
}

export type CarrierHandle = number;

export interface Adapter<L = unknown> {
  capabilities(): WorldCapabilities;
  deliver(d: Delivery<L>): Receipt;
  sense(q: SenseQuery<L>): number;
  applyModifier?(m: ModifierApplication<L>): ModifierResult | null;
  /** Optional locus update when a `modulate` is attached to a live moving carrier (`start` edge). */
  moveModifier?(h: ModifierHandle, locus: L): void;
  revokeModifier?(h: ModifierHandle): void;
  /** Optional propagating processes (all three or none). Without them, `propagate` nodes dissipate. */
  launchCarrier?(l: CarrierLaunch<L>): CarrierHandle | null;
  trackCarrier?(h: CarrierHandle): CarrierState<L> | null;
  releaseCarrier?(h: CarrierHandle): void;
  /** Optional locus merger for Magic `join: 'all'` barriers. Default: locus of the last arrival. */
  mergeLoci?(entries: ReadonlyArray<{ locus: L; weight: number }>): L;
  /** Optional locus evolution for a firing `gate`'s aspects (e.g. spatial `sweep`). */
  evolveLocus?(locus: L, aspects: readonly ResolvedAspect[], elapsed: number): L;
}
