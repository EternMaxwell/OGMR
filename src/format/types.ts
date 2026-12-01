/**
 * OGMR symbolic types. These are the canonical, human-readable forms; the tensor and token
 * codecs are deterministic views of exactly these structures.
 */
import type { Vec3 } from '../util/vec.ts';
import type { FORMAT, LEXICON_FORMAT, BRIDGE_FORMAT, When } from './spec.ts';

// ---- Lexicons ------------------------------------------------------------------------------

/** "lexiconId:conceptName". A label for storage; identity is the pinned lexicon hash. */
export type ConceptRef = string;

export const KINDS = ['quantity', 'modifier', 'substance', 'predicate', 'shape'] as const;
export type Kind = (typeof KINDS)[number];

/** Exponents over OGMR base dimensions: L length, T time, M mass, A abstract amount. */
export interface Dim {
  L?: number;
  T?: number;
  M?: number;
  A?: number;
}

/** Budget-domain relation: `weight` of the essence routed to `to`, with optional sign flip. */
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
  refines?: Refines;
  degrade?: Degrade[];
}

export interface QuantityDecl extends ConceptBase {
  kind: 'quantity';
  dim: Dim;
  algebra: 'additive' | 'saturating';
  bounds?: [number, number];
  signed: boolean;
  vector: boolean;
  support: 'field' | 'entity' | 'any';
  /** Hint for worlds: fractional decay per second. */
  decay?: number;
  /** Essence per unit amount. */
  cost: number;
}

export interface ModifierDecl extends ConceptBase {
  kind: 'modifier';
  algebra: 'multiplicative' | 'offset';
  neutral: number;
  bounds: [number, number];
  support: 'field' | 'entity' | 'any';
  /** Essence per (unit |strength| x m^3 x s). */
  cost: number;
  /**
   * R10: how to approximate this modifier in a world that cannot apply it (or any modifier it
   * resolves to). Its essence is then spent at the same rate, over the same region and time, as
   * continuous deliveries of these quantities. Σweight <= 1.
   */
  emulate?: Emulation[];
}

/**
 * One emulation target. `to` must be a vector or signed quantity. The modifier's signed strength
 * (times `sign`) flips the direction for vector quantities, or the amount for signed scalars.
 */
export interface Emulation {
  to: ConceptRef;
  weight: number;
  sign?: 1 | -1;
  /** Direction mix [radial, forward, vortex, down], each in [-1, 1]; `down` follows the world's gravity. */
  dir: [number, number, number, number];
}

export interface SubstanceDecl extends ConceptBase {
  kind: 'substance';
  measure: 'mass' | 'volume' | 'count';
  /** A label for worlds (solid, liquid, gas, plasma, entity, or whatever the lexicon's worlds know). */
  phase: string;
  /** Essence per unit measure. */
  cost: number;
}

export interface PredicateDecl {
  kind: 'predicate';
  name: string;
  doc?: string;
  of: ConceptRef;
  threshold: number;
  above: boolean;
}

/** A numeric shape parameter, in the units the shape's doc gives. */
export interface ShapeParam {
  min: number;
  max: number;
  default: number;
  doc?: string;
}

/**
 * A region shape, realised by worlds. A region that names a shape keeps its sphere/cone (radius,
 * coneCos) as the bounds a world lays the shape out in and as the fallback where the world does not
 * know the shape; the Performer passes it on and never interprets it. Shapes carry no energy.
 */
export interface ShapeDecl {
  kind: 'shape';
  name: string;
  doc?: string;
  /** At most SHAPE_PARAMS parameters; their order is the declaration order. */
  params?: Record<string, ShapeParam>;
}

export type ConceptDecl = QuantityDecl | ModifierDecl | SubstanceDecl | PredicateDecl | ShapeDecl;
/** Concepts that carry energy (everything except predicates and shapes). */
export type EnergeticDecl = QuantityDecl | ModifierDecl | SubstanceDecl;

export interface Lexicon {
  format: typeof LEXICON_FORMAT;
  id: string;
  version: string;
  extends?: string[];
  doc?: string;
  concepts: ConceptDecl[];
  /** Named, parameterised node subtrees (R8). Authoring sugar: projection expands them. */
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
  /** Kinds an argument may have. Predicates are never allowed (they are realised, not delivered). */
  kinds: Array<Exclude<Kind, 'predicate'>>;
  default: ConceptRef;
  doc?: string;
}
export type ParamDecl = NumberParam | ConceptParam;

/**
 * A parameter reference inside a macro body. For a number parameter the field becomes
 * `scale x value + offset` (then projection clamps it to the field's range); for a concept
 * parameter it becomes the concept itself and must not carry scale or offset.
 */
export interface Binding {
  param: string;
  scale?: number;
  offset?: number;
}

/**
 * A macro body: a spell-node template. Any number may be a Binding, any concept may be a concept
 * Binding, and children may be macro calls. The root takes `share`, `onset` and `when` from the call.
 */
export type TemplateNode = Record<string, unknown>;

export interface MacroDecl {
  name: string;
  doc?: string;
  params: Record<string, ParamDecl>;
  body: TemplateNode;
}

/** A macro call. It may appear wherever a node may appear; inside a body its args may be Bindings. */
export interface MacroCall {
  role: 'macro';
  /** "lexiconId:macroName" (inside a lexicon's own bodies, a bare name means that lexicon). */
  macro: string;
  args?: Record<string, number | ConceptRef | Binding>;
  share?: number | Binding;
  onset?: number | Binding;
  when?: When;
}

export interface Bridge {
  format: typeof BRIDGE_FORMAT;
  id: string;
  from: string;
  to: string;
  map: Array<{ from: ConceptRef; to: Degrade[] }>;
}

// ---- Spells and magic ----------------------------------------------------------------------

/** A region's shape: a shape concept and its arguments (every declared parameter, in its range). */
export interface ShapeUse {
  concept: ConceptRef;
  args: Record<string, number>;
}

/** One concept channel. `value` is the sign (+1/-1) for emit, the strength in [-1,1] for modify. */
export interface Channel {
  concept: ConceptRef;
  weight: number;
  value: number;
}

interface NodeBase {
  /** Share of the parent's payload (siblings sum to <= 1; the rest dissipates). */
  share: number;
  /** Delay in seconds between activation and effect. */
  onset: number;
  /**
   * Only meaningful under a carrier: activate at spawn in the moving frame ('start'), when the
   * carrier ends however it ends ('end'), at every contact ('contact'), or only if the carrier
   * expires without ending on a contact ('expire').
   */
  when: When;
}

export interface EmitNode extends NodeBase {
  role: 'emit';
  duration: number;
  radius: number;
  coneCos: number;
  falloff: number;
  /** Direction mix weights: [radial, forward, vortex], each in [-1,1]. */
  dir: [number, number, number];
  /** Ratio of the final to the initial radius over a continuous emission (1 = constant). */
  growth: number;
  shape?: ShapeUse;
  channels: Channel[];
}

export interface ModifyNode extends NodeBase {
  role: 'modify';
  duration: number;
  radius: number;
  coneCos: number;
  shape?: ShapeUse;
  channels: Channel[];
}

/**
 * A carrier is a moving frame: it launches `count` instances and carries its children until it ends.
 * How an instance moves and what a contact does to it (gravity, thrust, bounce, pierce, homing, ...)
 * is physics, so it is the world's: carrier modifiers, concepts a lexicon declares, ask for it.
 */
export interface CarrierNode extends NodeBase {
  role: 'carrier';
  /** Lifetime in seconds. */
  duration: number;
  speed: number;
  yaw: number;
  pitch: number;
  spread: number;
  /** In 3D, the spread's shape: 0 a cone around the aim, 1 a flat fan about the frame normal (2D: no effect). */
  fan: number;
  count: number;
  bodyRadius: number;
  /** Fraction of the contact children's energy each reported contact fires (the rest waits for more). */
  perContact: number;
  /** Carrier modifiers: modifier concepts applied to the carrier itself (realised by worlds that move carriers). */
  modifiers: Channel[];
  children: SpellNode[];
}

export interface ReactNode extends NodeBase {
  role: 'react';
  /** Watch window in seconds. */
  duration: number;
  trigger: 'periodic' | 'sense';
  /** Quantity to sense (trigger 'sense' only). */
  sensor: ConceptRef | null;
  polarity: 1 | -1;
  threshold: number;
  cooldown: number;
  perFire: number;
  /** Rad/s: each fire aims its children turned by sweep x (time since the react started) about the frame normal. */
  sweep: number;
  radius: number;
  coneCos: number;
  shape?: ShapeUse;
  children: SpellNode[];
}

/**
 * A relay is a port: where energy leaves its spell. Wiring belongs to the magic (`Magic.links`), so a
 * spell on its own (the unit the codecs generate) has open ports. In canonical form a spell's relays
 * are numbered 0, 1, ... in slot order.
 */
export interface RelayNode extends NodeBase {
  role: 'relay';
  port: number;
}

export type SpellNode = EmitNode | ModifyNode | CarrierNode | ReactNode | RelayNode;
export type ParentNode = CarrierNode | ReactNode;

export interface Spell {
  /**
   * The lexicon this spell is written against, when it differs from its magic's (absent otherwise,
   * and always absent on a spell on its own, whose lexicon travels beside it). Spells of different
   * lexicon families compose into one magic; the Performer resolves each concept through the registry.
   */
  lexicon?: string;
  root: SpellNode | null;
  join: 'each' | 'all';
  window: number;
}

/** A wire of the magic graph: `weight` of what leaves port `from.port` of spell `from.spell` goes to spell `to`. */
export interface Link {
  from: { spell: number; port: number };
  /** Always a later spell (> from.spell): the magic is acyclic by construction. */
  to: number;
  weight: number;
}

/**
 * The performable magic: a graph of bounded spells. It has no structural limits of its own (any
 * number of spells, any chain depth, any fan-in or fan-out); bounds belong to the spell, the unit the
 * codecs generate. Runs stay finite through acyclicity, the energy quantum and runtime limits.
 */
export interface Magic {
  format: typeof FORMAT;
  /** The default lexicon of its spells (a spell may name another). Concepts come from a spell's lexicon or its ancestors. */
  lexicon: string;
  /** Lexicon id -> content hash, checked by the Performer when present. */
  pins?: Record<string, string>;
  /** Share of the cast budget each spell receives at t = 0 (sum <= 1). */
  entry: number[];
  spells: Spell[];
  links: Link[];
}

// ---- Casting -------------------------------------------------------------------------------

export interface Cast {
  origin: Vec3;
  forward: Vec3;
  /** Yaw axis / primary-plane normal (2D worlds: plane normal; 3D worlds: up). */
  normal: Vec3;
  /** Essence available to the magic. */
  budget: number;
  /** Opaque handle the adapter uses to exclude the caster from probes. */
  source?: unknown;
}

export const isParent = (n: SpellNode): n is ParentNode => n.role === 'carrier' || n.role === 'react';
