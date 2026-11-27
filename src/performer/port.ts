/**
 * The OGMR Adapter port. This is the ONLY surface a host world implements.
 * All values cross the port in canonical SI units; adapters convert with their own scale.
 */
import type { ConceptRef } from '../format/types.ts';
import type { Vec3 } from '../util/vec.ts';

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
  /** Gravity acceleration in canonical m/s^2 (used for Performer-simulated carriers). */
  gravity: Vec3;
  /** Grounded energetic concepts, in preference order (order matters for descendant routing). */
  groundings: Grounding[];
  /** Quantities the world can sense. */
  senses: ConceptRef[];
}

export interface Region {
  center: Vec3;
  radius: number;
  /** Cone half-angle cosine around `forward`; -1 = full sphere/disc. */
  coneCos: number;
  forward: Vec3;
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
  /**
   * Optional world-space direction added to the mix (used when the Performer emulates a modifier
   * along gravity). Adapters that use the kit's `directionAt` get it for free.
   */
  bias?: Vec3;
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
}

export interface Hit {
  point: Vec3;
  normal: Vec3;
  /** Fraction along the probe segment in [0, 1]. */
  t: number;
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

export interface Adapter {
  capabilities(): WorldCapabilities;
  deliver(d: Delivery): Receipt;
  sense(q: SenseQuery): number;
  probe(from: Vec3, to: Vec3, radius: number, source?: unknown): Hit | null;
  applyModifier?(m: ModifierApplication): ModifierHandle | null;
  revokeModifier?(h: ModifierHandle): void;
}
