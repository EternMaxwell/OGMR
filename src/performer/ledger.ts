/**
 * Dimension-agnostic Flux Ledger (`0013`): `budget = delivered + dissipated + held` at every tick.
 * Tracks per-concept magnitudes (`delivered`), signed net (`net`), per-reason dissipations, and
 * flux-weighted mean delivery time — with zero spatial vector assumptions.
 */
import type { ConceptRef } from '../format/types.ts';

export interface DeliveryRecord<L = unknown> {
  concept: ConceptRef;
  flux: number;
  sign: number;
  t: number;
  locus: L;
}

export class Ledger<L = unknown> {
  readonly budget: number;
  readonly delivered = new Map<ConceptRef, number>();
  /** Signed flux per concept: positive deliveries minus negative deliveries. */
  readonly net = new Map<ConceptRef, number>();
  readonly dissipated = new Map<string, number>();
  /** Optional delivery trace (used by spatial or graph hosts/benchmarks to compute domain metrics). */
  readonly records: DeliveryRecord<L>[] = [];
  private timeMoment = 0;
  private readonly recordTrace: boolean;

  constructor(budget: number, recordTrace = true) {
    this.budget = budget;
    this.recordTrace = recordTrace;
  }

  deliver(concept: ConceptRef, flux: number, locus: L, t: number, sign = 1): void {
    if (!(flux > 0)) return;
    this.delivered.set(concept, (this.delivered.get(concept) ?? 0) + flux);
    this.net.set(concept, (this.net.get(concept) ?? 0) + (sign < 0 ? -flux : flux));
    this.timeMoment += flux * t;
    if (this.recordTrace) this.records.push({ concept, flux, sign: sign < 0 ? -1 : 1, t, locus });
  }

  dissipate(reason: string, flux: number): void {
    if (!(flux > 0)) return;
    this.dissipated.set(reason, (this.dissipated.get(reason) ?? 0) + flux);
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

  get meanTime(): number {
    const d = this.totalDelivered;
    return d > 0 ? this.timeMoment / d : 0;
  }

  /** Relative imbalance |budget - (delivered + dissipated + held)| / max(budget, 1e-12). */
  imbalance(held: number): number {
    return Math.abs(this.budget - (this.totalDelivered + this.totalDissipated + held)) / Math.max(this.budget, 1e-12);
  }
}
