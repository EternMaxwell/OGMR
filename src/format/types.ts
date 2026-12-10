/**
 * OGMR symbolic types (`ogmr/0.8` / 0013 — dimension-agnostic information-flow core).
 * Zero spatial vectors, zero physical dimensions, zero hardcoded geometry.
 */
import type { BRIDGE_FORMAT, FORMAT, FlowEvent, LEXICON_FORMAT, LexiconRangeKey, Range } from './spec.ts';

// ---- Lexicons (3 operational kinds) --------------------------------------------------------

/** "lexiconId:conceptName". A label for storage; identity is the pinned lexicon hash. */
export type ConceptRef = string;

export const KINDS = ['signal', 'modulation', 'scope'] as const;
export type Kind = (typeof KINDS)[number];

/** Flux-domain relation: `weight` of flux routed to `to`, with optional sign flip. */
export interface Degrade {
  to: ConceptRef;
  weight: number;
  sign?: 1 | -1;
}
export interface Refines {
  parent: ConceptRef;
  sign?: 1 | -1;
}

interface ConceptBase {
  name: string;
  doc?: string;
  /** Optional free-form domain metadata (e.g. physical unit, phase, dim) — hashed, ignored by core. */
  meta?: Record<string, unknown>;
}

/**
 * Signal: any quantity, substance, status, information or resource that can be injected (`emit`)
 * into or observed (`sense`) from a world.
 */
export interface SignalDecl extends ConceptBase {
  kind: 'signal';
  /** Flux per unit amount (amount = flux / cost). Must be finite and > 0. */
  cost: number;
  /** Whether negative polarity (-1) is allowed in `emit` (e.g. cooling, repair, calming). Default false. */
  signed?: boolean;
  /** Optional natural threshold range when this signal is observed by a `gate` node. */
  senseRange?: Range;
  refines?: Refines;
  degrade?: Degrade[];
}

/**
 * Modulation: any reversible rule, state, field or process modifier (`apply`/`revoke` or continuous aspect).
 */
export interface ModulationDecl extends ConceptBase {
  kind: 'modulation';
  algebra: 'multiplicative' | 'offset';
  neutral: number;
  bounds: [number, number];
  /** Flux per (unit |strength| x time unit); scaled optionally by Adapter `costScale` on `modulate`. */
  cost: number;
  refines?: Refines;
  degrade?: Degrade[];
}

/**
 * Scope: zero-flux addressing / targeting / geometry descriptor. Carries bounded numeric parameters
 * (inherited in order along `refines`), degrades to its `refines` parent when unsupported, and
 * participates in `ConceptSpace` root-basis anchors.
 */
export interface ScopeDecl extends ConceptBase {
  kind: 'scope';
  /** Parameters declared by this scope (appended after any inherited parent parameters, <= SCOPE_PARAMS total). */
  params?: Record<string, Range>;
  refines?: { parent: ConceptRef };
}

export type ConceptDecl = SignalDecl | ModulationDecl | ScopeDecl;
/** Flux-carrying concepts (`signal` and `modulation`). */
export type FluxDecl = SignalDecl | ModulationDecl;

/** Lexicon-declared domain parameter ranges (inherited along `extends`). */
export type LexiconRanges = Partial<Record<LexiconRangeKey, Range>>;

export interface Lexicon {
  format: typeof LEXICON_FORMAT;
  id: string;
  version: string;
  extends?: string[];
  doc?: string;
  /** Domain-specific parameter ranges (time scale, count, default threshold). */
  ranges?: LexiconRanges;
  concepts: ConceptDecl[];
  /** Named, parameterised flow-fragment macros (R8). Authoring sugar: projection expands them. */
  macros?: MacroDecl[];
}

// ---- Macros (R8) ---------------------------------------------------------------------------

export interface NumberParam {
  type: 'number';
  min: number;
  max: number;
  default: number;
  doc?: string;
}
export interface ConceptParam {
  type: 'concept';
  kinds: Kind[];
  default: ConceptRef;
  doc?: string;
}
export type ParamDecl = NumberParam | ConceptParam;

export interface Binding {
  param: string;
  scale?: number;
  offset?: number;
}

/** A macro body: a single-node template or bounded micro-flow fragment `{ nodes, entry, edges }` (no `port` nodes). */
export type TemplateFragment = Record<string, unknown>;

export interface MacroDecl {
  name: string;
  doc?: string;
  params: Record<string, ParamDecl>;
  body: TemplateFragment;
}

export interface MacroCall {
  role: 'macro';
  macro: string;
  args?: Record<string, number | ConceptRef | Binding>;
  onset?: number | Binding;
}

export interface Bridge {
  format: typeof BRIDGE_FORMAT;
  id: string;
  from: string;
  to: string;
  map: Array<{ from: ConceptRef; to: Degrade[] }>;
}

// ---- Spells (bounded N-node Information-Flow DAG) and Magic (unbounded Instance DAG) -------

/** A scope instantiation: concept ref plus every effective parameter (inherited + own) in range. */
export interface ScopeUse {
  concept: ConceptRef;
  args: Record<string, number>;
}

/** One weighted concept channel. `value` is ±1 for signal `emit`, and strength ∈ [-1, 1] for modulations. */
export interface Channel {
  concept: ConceptRef;
  weight: number;
  value: number;
}

interface FlowNodeBase {
  /** Delay between activation and effect (in lexicon time units). */
  onset: number;
}

export interface EmitNode extends FlowNodeBase {
  role: 'emit';
  duration: number;
  scope?: ScopeUse;
  channels: Channel[];
  /** Optional continuous modulation aspects (e.g. growth, direction mix, amplification). */
  aspects: Channel[];
}

export interface ModulateNode extends FlowNodeBase {
  role: 'modulate';
  duration: number;
  scope?: ScopeUse;
  channels: Channel[];
}

export interface PropagateNode extends FlowNodeBase {
  role: 'propagate';
  duration: number;
  count: number;
  perContact: number;
  scope?: ScopeUse;
  /** Modulation behaviours realised on the propagating process (P3 budget-scaled strength). */
  modifiers: Channel[];
}

export interface GateNode extends FlowNodeBase {
  role: 'gate';
  duration: number;
  trigger: 'periodic' | 'sense';
  sensor: ConceptRef | null;
  polarity: 1 | -1;
  threshold: number;
  cooldown: number;
  perFire: number;
  scope?: ScopeUse;
  aspects: Channel[];
}

export interface PortNode extends FlowNodeBase {
  role: 'port';
  /** Distinct integer >= 0 within the Spell (canonicalised to 0, 1, ... in node order). */
  port: number;
}

export type FlowNode = EmitNode | ModulateNode | PropagateNode | GateNode | PortNode;

/** Directed edge inside a Spell's bounded flow DAG (`0 <= from < to < nodes.length`). */
export interface FlowEdge {
  from: number;
  event: FlowEvent;
  to: number;
  weight: number;
}

/**
 * A Spell: the bounded, single-lexicon generative atom and pure reusable definition.
 * Local flow inside a Spell is strictly feed-forward (`each` only); synchronisation barriers
 * (`join: 'all'`, `window`) belong exclusively to Magic instances.
 */
export interface Spell {
  nodes: FlowNode[];
  /** Share of arriving flux entering each node (same length as `nodes`, sum <= 1). */
  entry: number[];
  /** Acyclic internal edges (`from < to`, per-`from` total weight <= 1). */
  edges: FlowEdge[];
}

/** A Spell definition inside `Magic.defs`, carrying `lexicon` only where it differs from `Magic.lexicon`. */
export interface SpellDef extends Spell {
  lexicon?: string;
}

/** One instantiated Spell inside a Magic. Multiple instances may share one definition in `Magic.defs`. */
export interface MagicInstance {
  /** Index into `Magic.defs`. */
  spell: number;
  join: 'each' | 'all';
  window: number;
}

/** A wire of the Magic orchestration DAG: `weight` leaving `(from.instance, from.port)` goes to `to`. */
export interface Link {
  from: { instance: number; port: number };
  /** Always a later instance (`to > from.instance`): acyclic by construction. */
  to: number;
  weight: number;
}

/**
 * The performable Magic: an unbounded orchestration graph instantiating reusable Spell definitions.
 * Owns definition sharing (`defs`), multi-lexicon `pins`, `entry` budget allocation, inter-instance
 * `links`, and `join: 'all'` synchronisation barriers.
 */
export interface Magic {
  format: typeof FORMAT;
  /** Default lexicon of `defs` (a def names `lexicon` only where it differs). */
  lexicon: string;
  /** Lexicon id -> content hash, checked by the Performer when present. */
  pins?: Record<string, string>;
  /** Shared Spell definitions. Canonicalisation deduplicates identical definitions. */
  defs: SpellDef[];
  /** Unbounded instances referencing `defs`. */
  instances: MagicInstance[];
  /** Share of cast budget each instance receives at t = 0 (same length as `instances`, sum <= 1). */
  entry: number[];
  links: Link[];
}

// ---- Casting (100% dimension-agnostic) -----------------------------------------------------

export interface Cast<L = unknown> {
  /** Opaque world context handle created and interpreted solely by the Adapter. */
  locus: L;
  /** Dimensionless flux budget available to the magic (default / unscaled worlds may pass 1). */
  budget: number;
  /** Optional opaque handle identifying the initiator (e.g. caster entity / actor id). */
  source?: unknown;
}
