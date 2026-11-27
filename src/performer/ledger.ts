/** Energy ledger: budget = delivered + dissipated + held, at every tick. */
import type { ConceptRef } from '../format/types.ts';
import { addScaled, scale, type Vec3, ZERO } from '../util/vec.ts';

export class Ledger {
  readonly budget: number;
  readonly delivered = new Map<ConceptRef, number>();
  /**
   * Signed essence per concept: what was delivered with a positive amount minus what was delivered
   * with a negative one (cooling is negative heat). `delivered` holds the magnitudes.
   */
  readonly net = new Map<ConceptRef, number>();
  readonly dissipated = new Map<string, number>();
  /** Energy-weighted sums for behavioural descriptors. */
  private moment: Vec3 = ZERO;
  private timeMoment = 0;

  constructor(budget: number) {
    this.budget = budget;
  }

  deliver(concept: ConceptRef, essence: number, at: Vec3, t: number, sign = 1): void {
    if (!(essence > 0)) return;
    this.delivered.set(concept, (this.delivered.get(concept) ?? 0) + essence);
    this.net.set(concept, (this.net.get(concept) ?? 0) + (sign < 0 ? -essence : essence));
    this.moment = addScaled(this.moment, at, essence);
    this.timeMoment += essence * t;
  }

  dissipate(reason: string, essence: number): void {
    if (!(essence > 0)) return;
    this.dissipated.set(reason, (this.dissipated.get(reason) ?? 0) + essence);
  }

  get totalDelivered(): number {
    let s = 0;
    for (const v of this.delivered.values()) s += v;
    return s;
  }
  get totalDissipated(): number {
    let s = 0;
    for (const v of this.dissipated.values()) s += v;
    return s;
  }
  /** Energy-weighted centroid of all deliveries (origin if nothing was delivered). */
  get centroid(): Vec3 {
    const d = this.totalDelivered;
    return d > 0 ? scale(this.moment, 1 / d) : ZERO;
  }
  get meanTime(): number {
    const d = this.totalDelivered;
    return d > 0 ? this.timeMoment / d : 0;
  }

  /** Relative imbalance |budget - (delivered + dissipated + held)| / budget. */
  imbalance(held: number): number {
    return Math.abs(this.budget - (this.totalDelivered + this.totalDissipated + held)) / Math.max(this.budget, 1e-12);
  }
}
