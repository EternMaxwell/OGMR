/**
 * The reference adapter (specification Appendix B). A deliberately simple, fully specified world
 * used by the Performer test vectors, so another Performer implementation can be checked against
 * this one without reproducing any game:
 *
 * - 3D, z up, gravity (0, 0, -9.81), metres.
 * - Grounds ogmr.physical heat, kinetic and cohesion (quantities) and gravity (modifier), in that
 *   order; senses kinetic.
 * - deliver() absorbs `absorb[concept]` (default 1) of |amount|, for any region; it never fails.
 * - sense() returns the constant `sensed`.
 * - probe() hits the wall plane x = `wallX` (from the low-x side) and the ground plane z = 0 (from
 *   above), when the probe sphere touches it; the earliest hit wins, and the reported point is on
 *   the plane (the contact point), with the plane's normal.
 * - applyModifier() returns handles 1, 2, 3, ... and revokeModifier() accepts any handle.
 * Every call is recorded in `log`, so the call sequence itself can be compared.
 */
import type { Adapter, Delivery, Hit, ModifierApplication, ModifierHandle, Receipt, SenseQuery, WorldCapabilities } from './port.ts';
import type { Vec3 } from '../util/vec.ts';

const P = (n: string): string => `ogmr.physical:${n}`;

export interface ReferenceOptions {
  wallX?: number;
  sensed?: number;
  absorb?: Record<string, number>;
}

export type ReferenceCall =
  | { call: 'deliver'; concept: string; amount: number; absorbed: number; center: Vec3; radius: number }
  | { call: 'sense'; concept: string; value: number }
  | { call: 'probe'; hit: boolean }
  | { call: 'apply'; concept: string; value: number; handle: number }
  | { call: 'revoke'; handle: number };

export class ReferenceAdapter implements Adapter {
  readonly wallX: number;
  readonly sensed: number;
  readonly absorb: Record<string, number>;
  readonly log: ReferenceCall[] = [];
  private nextHandle = 1;

  constructor(opts: ReferenceOptions = {}) {
    this.wallX = opts.wallX ?? 10;
    this.sensed = opts.sensed ?? 0;
    this.absorb = { [P('heat')]: 0.5, ...opts.absorb };
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'reference', dims: 3, metersPerUnit: 1, gravity: [0, 0, -9.81],
      groundings: [P('heat'), P('kinetic'), P('cohesion'), P('gravity')].map((concept) => ({ concept, fidelity: 'native' as const })),
      senses: [P('kinetic')],
    };
  }

  deliver(d: Delivery): Receipt {
    const absorbed = Math.abs(d.amount) * (this.absorb[d.concept] ?? 1);
    this.log.push({ call: 'deliver', concept: d.concept, amount: d.amount, absorbed, center: [...d.region.center], radius: d.region.radius });
    return { absorbed };
  }

  sense(q: SenseQuery): number {
    this.log.push({ call: 'sense', concept: q.concept, value: this.sensed });
    return this.sensed;
  }

  probe(from: Vec3, to: Vec3, radius: number): Hit | null {
    let best: Hit | null = null;
    const along = (t: number): Vec3 => [from[0] + (to[0] - from[0]) * t, from[1] + (to[1] - from[1]) * t, from[2] + (to[2] - from[2]) * t];
    const wall = this.wallX - radius;
    if (from[0] < wall && to[0] >= wall) {
      const t = (wall - from[0]) / (to[0] - from[0]);
      const c = along(t);
      best = { point: [c[0] + radius, c[1], c[2]], normal: [-1, 0, 0], t };
    }
    if (from[2] - radius >= 0 && to[2] - radius < 0) {
      const t = (from[2] - radius) / (from[2] - to[2]);
      const c = along(t);
      if (!best || t < best.t) best = { point: [c[0], c[1], c[2] - radius], normal: [0, 0, 1], t };
    }
    this.log.push({ call: 'probe', hit: best !== null });
    return best;
  }

  applyModifier(m: ModifierApplication): ModifierHandle {
    const handle = this.nextHandle++;
    this.log.push({ call: 'apply', concept: m.concept, value: m.value, handle });
    return handle;
  }

  revokeModifier(h: ModifierHandle): void {
    this.log.push({ call: 'revoke', handle: h });
  }
}
