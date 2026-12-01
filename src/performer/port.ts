/**
 * The OGMR Adapter port. This is the ONLY surface a host world implements, and it holds only what
 * the Performer calls. The Performer decides when and how a magic calls its world; what happens in
 * the world (what a delivery does, how a carrier moves, what a contact does) is the adapter's.
 * All values cross the port in canonical SI units; adapters convert with their own scale.
 */
import type { ConceptRef, ShapeUse } from '../format/types.ts';
import type { Vec3 } from '../util/vec.ts';

/**
 * A concept the world realises. How closely is the adapter's choice: `approx` says the world realises
 * it only roughly (the binding plan reports it), and nothing in a spell requires more.
 */
export interface Grounding {
  concept: ConceptRef;
  fidelity: 'native' | 'approx';
}

export interface WorldCapabilities {
  name: string;
  /** Spatial dimensionality. 2D worlds live in the plane orthogonal to the cast normal. */
  dims: 2 | 3;
  /** Size of one world unit in metres (informational; adapters do their own conversion). */
  metersPerUnit: number;
  /**
   * 2D only: which way is up in the world's plane (a side view), so a carrier's pitch has a direction
   * to turn toward. Absent, a 2D world has no up (a top-down map) and pitch does nothing. In 3D the
   * cast normal is up.
   */
  up?: Vec3;
  /** Grounded energetic concepts, in preference order (order matters for descendant routing). */
  groundings: Grounding[];
  /** Quantities the world can sense. */
  senses: ConceptRef[];
  /** Modifier concepts this world applies to the carriers it moves (carrier modifiers). */
  carrierModifiers?: ConceptRef[];
  /** Shape concepts this world lays out. A region names only these; any other shape falls back to the sphere/cone. */
  shapes?: ConceptRef[];
}

export interface Region {
  center: Vec3;
  radius: number;
  /** Cone half-angle cosine around `forward`; -1 = full sphere/disc. */
  coneCos: number;
  forward: Vec3;
  /**
   * A shape the world declared in `capabilities().shapes`, laid out within this sphere/cone. Absent:
   * the sphere/cone itself is the region.
   */
  shape?: ShapeUse;
}

export interface Delivery {
  /** A grounded concept (after resolution). */
  concept: ConceptRef;
  /** Signed amount in the concept's own units (= routed essence / cost). */
  amount: number;
  region: Region;
  /** Falloff exponent p: weight(d) = (1 - d/R)^p. */
  falloff: number;
  /** Direction mix [radial, forward, vortex] for vector quantities. */
  dir: readonly [number, number, number];
  /** Frame axes at the moment of delivery. */
  normal: Vec3;
  source?: unknown;
}

export interface Receipt {
  /** Magnitude actually absorbed, 0 <= absorbed <= |amount|. The rest is dissipated by the Performer. */
  absorbed: number;
}

export interface SenseQuery {
  concept: ConceptRef;
  region: Region;
  source?: unknown;
  /** When set, sense only this body (the target a carrier struck), not the whole region. */
  subject?: unknown;
}

/** A contact a world reports for one of its carriers. */
export interface Hit {
  point: Vec3;
  normal: Vec3;
  /** Where along the carrier's step the contact happened, in [0, 1]. */
  t: number;
  /** A surface (terrain, walls) or a body (an entity). Default surface. */
  kind?: 'surface' | 'body';
  /** Identity of the struck body, so a sense can target it alone and a child carrier can avoid it. */
  id?: unknown;
}

export interface ModifierApplication {
  concept: ConceptRef;
  /** Value in the modifier's algebra (factor for multiplicative, offset for offset). */
  value: number;
  /** Normalised strength in [-1, 1]. */
  strength: number;
  region: Region;
  source?: unknown;
}

export type ModifierHandle = number;

/**
 * A carrier handed to the world. How it moves and what each contact does to it is the world's: the
 * carrier modifiers the world grounds ask for more (gravity, thrust, bounce, pierce, homing, ... as
 * the lexicon declares them).
 */
export interface CarrierLaunch {
  pos: Vec3;
  vel: Vec3;
  normal: Vec3;
  bodyRadius: number;
  /** Where the cast began (a place to return to when the world cannot locate the caster). */
  home: Vec3;
  /** Bodies not to strike: the one the carrier was launched from, if it was launched at a contact. */
  ignore: unknown[];
  /** Carrier modifiers the world grounds (resolved concepts), with their values and strengths. */
  modifiers: ModifierApplication[];
  source?: unknown;
}

export interface CarrierState {
  pos: Vec3;
  vel: Vec3;
  /** Contacts since the last track() call, in order. Each fires the carrier's contact children. */
  contacts: Hit[];
  /** The world has stopped the carrier: at its last contact, or absorbed or destroyed. Coming to rest is not stopping. */
  stopped: boolean;
}

export type CarrierHandle = number;

export interface Adapter {
  capabilities(): WorldCapabilities;
  deliver(d: Delivery): Receipt;
  sense(q: SenseQuery): number;
  applyModifier?(m: ModifierApplication): ModifierHandle | null;
  revokeModifier?(h: ModifierHandle): void;
  /**
   * Optional carriers, all three or none. The world moves every carrier; the Performer keeps its
   * energy and timing. In a world without them, carriers dissipate.
   */
  launchCarrier?(l: CarrierLaunch): CarrierHandle | null;
  trackCarrier?(h: CarrierHandle): CarrierState | null;
  releaseCarrier?(h: CarrierHandle): void;
}
