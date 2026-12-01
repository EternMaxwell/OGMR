/**
 * The OGMR Adapter port. This is the ONLY surface a host world implements.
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
  /** Gravity acceleration in canonical m/s^2 (Performer-simulated carriers fall under it; in 2D it also says which way is up). */
  gravity: Vec3;
  /** Grounded energetic concepts, in preference order (order matters for descendant routing). */
  groundings: Grounding[];
  /** Quantities the world can sense. */
  senses: ConceptRef[];
  /** Modifier concepts this world can apply to native carriers (carrier modifiers). */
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

export interface Hit {
  point: Vec3;
  normal: Vec3;
  /** Fraction along the probe segment in [0, 1]. */
  t: number;
  /** A surface (terrain, walls: carriers may bounce) or a body (an entity: carriers may pierce). Default surface. */
  kind?: 'surface' | 'body';
  /** Identity of the struck body, so it can be ignored while piercing and sensed as a subject. */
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

/** What a world is asked to locate: the nearest instance of a concept in a region, or (concept null) the caster. */
export interface LocateQuery {
  concept: ConceptRef | null;
  region: Region;
  source?: unknown;
  /** Bodies to skip (already struck or pierced by this carrier). */
  ignore?: readonly unknown[];
}

/**
 * A carrier handed to a world that moves carriers itself (native carriers). How it moves and what
 * each contact does to it is the world's physics: the carrier modifiers the world grounds ask for
 * more (gravity, thrust, bounce, pierce, homing, ... as the lexicon declares them).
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
  probe(from: Vec3, to: Vec3, radius: number, source?: unknown, ignore?: readonly unknown[]): Hit | null;
  applyModifier?(m: ModifierApplication): ModifierHandle | null;
  revokeModifier?(h: ModifierHandle): void;
  /** Optional: where the nearest instance of a concept is (for steering), or null. */
  locate?(q: LocateQuery): Vec3 | null;
  /** Optional native carriers: the world moves the carrier; the Performer keeps energy and timing. */
  launchCarrier?(l: CarrierLaunch): CarrierHandle | null;
  trackCarrier?(h: CarrierHandle): CarrierState | null;
  releaseCarrier?(h: CarrierHandle): void;
}
