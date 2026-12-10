/** Thin OGMR adapter for the 2D rigid-body world (`0013` / SpatialLocus + M2 2D area costScale). */
import {
  ALL_PHYSICAL_SCOPES, ALL_SPATIAL_ASPECTS, directionAt, distribute, falloffWeight,
  evolveSpatialLocus, mergeSpatialLoci, resolveSpatialRegion, spatialCostScale, type Hit, type SpatialLocus, type SpatialRegion,
} from '../../kits/spatial.ts';
import { PhysicalCarriers, type LocateQuery } from '../../kits/physical-carriers.ts';
import { shapeDistance } from '../../kits/physical-shapes.ts';
import type {
  Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, ModifierApplication,
  ModifierResult, Receipt, ResolvedAspect, SenseQuery, WorldCapabilities,
} from '../../src/performer/port.ts';
import type { Vec3 } from '../../kits/vec.ts';
import { SPECIFIC_HEAT, type Body, type RigidWorld } from './world.ts';

const P = (n: string): string => `ogmr.physical:${n}`;

export class RigidAdapter implements Adapter<SpatialLocus> {
  readonly carriers: PhysicalCarriers;
  private readonly world: RigidWorld;
  private nextZone = 1;

  constructor(world: RigidWorld) {
    this.world = world;
    this.carriers = new PhysicalCarriers({
      dims: 2,
      gravity: [0, -world.g, 0],
      up: [0, 1, 0],
      probe: (a, b, r, src, ig) => this.probe(a, b, r, src, ig),
      locate: (q) => this.locate(q),
    });
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'rigid2d',
      groundings: [
        { concept: P('kinetic'), fidelity: 'native' },
        { concept: P('cohesion'), fidelity: 'native' },
        { concept: P('heat'), fidelity: 'approx' },
        { concept: P('solid'), fidelity: 'native' },
        { concept: P('gravity'), fidelity: 'native' },
      ],
      senses: [P('kinetic'), P('heat'), P('solid')],
      scopes: ALL_PHYSICAL_SCOPES,
      aspects: [...this.carriers.concepts, ...ALL_SPATIAL_ASPECTS],
    };
  }

  private targets(r: SpatialRegion, falloff: number): Array<{ b: Body; w: number }> {
    return this.world.live().flatMap((b) => {
      const d = shapeDistance(r, [b.x, b.y, 0], b.r);
      return d < 0 || b.fixed ? [] : [{ b, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) }];
    });
  }

  deliver(d: Delivery<SpatialLocus>): Receipt {
    const r = resolveSpatialRegion(d.locus, d.scope, d.aspects, d.progress, d.elapsed, 2);
    if (d.concept === P('solid')) {
      if (d.amount <= 0 || this.world.bodies.length > 400) return { absorbed: 0 };
      const rad = Math.min(2, Math.max(0.05, Math.sqrt(d.amount / (Math.PI * 400))));
      this.world.addBody(r.center[0], Math.max(rad, r.center[1]), rad, d.amount);
      return { absorbed: d.amount };
    }
    const ts = this.targets(r, r.falloff);
    const shares = distribute(d.amount, ts.map((t) => t.w));
    const known = d.concept === P('kinetic') || d.concept === P('cohesion') || d.concept === P('heat');
    let absorbed = 0;
    ts.forEach(({ b }, i) => {
      const a = shares[i]!;
      if (d.concept === P('kinetic')) {
        const dv = Math.sqrt((2 * Math.abs(a)) / b.m);
        const dir = directionAt(r, [b.x, b.y, 0]);
        b.vx += dir[0] * dv;
        b.vy += dir[1] * dv;
      } else if (d.concept === P('cohesion')) {
        const mend = a > 0 ? Math.min(a, Math.max(0, b.maxIntegrity - b.integrity)) : a;
        b.integrity += mend;
        absorbed += Math.abs(mend);
        return;
      } else if (d.concept === P('heat')) {
        b.temp += a / (b.m * SPECIFIC_HEAT);
      }
      if (known) absorbed += Math.abs(a);
    });
    return { absorbed: Math.min(absorbed, Math.abs(d.amount)) };
  }

  sense(q: SenseQuery<SpatialLocus>): number {
    const r = resolveSpatialRegion(q.locus, q.scope, q.aspects, 0, q.elapsed, 2);
    const ts =
      q.locus.subject !== undefined
        ? this.world.live().filter((b) => b.id === q.locus.subject).map((b) => ({ b, w: 1 }))
        : this.targets(r, 0);
    if (q.concept === P('kinetic')) return ts.reduce((s, { b }) => s + 0.5 * b.m * (b.vx * b.vx + b.vy * b.vy), 0);
    if (q.concept === P('heat')) return ts.reduce((s, { b }) => s + b.temp * b.m * SPECIFIC_HEAT, 0);
    if (q.concept === P('solid')) return ts.reduce((s, { b }) => s + b.m, 0);
    return 0;
  }

  locate(q: LocateQuery): Vec3 | null {
    if (q.concept !== P('solid') && q.concept !== P('creature')) return null;
    const ignore = q.ignore ?? [];
    let best: { d: number; p: Vec3 } | null = null;
    for (const b of this.world.live()) {
      if (ignore.includes(b.id)) continue;
      const p: Vec3 = [b.x, b.y, 0];
      const d = shapeDistance(q.region, p, b.r);
      if (d >= 0 && (!best || d < best.d)) best = { d, p };
    }
    return best?.p ?? null;
  }

  probe(from: Vec3, to: Vec3, radius: number, source?: unknown, ignore: readonly unknown[] = []): Hit | null {
    const dx = to[0] - from[0];
    const dy = to[1] - from[1];
    let best: Hit | null = null;
    const consider = (t: number, nx: number, ny: number, id?: number): void => {
      if (t < 0 || t > 1 || (best && best.t <= t)) return;
      best = { point: [from[0] + dx * t, from[1] + dy * t, 0], normal: [nx, ny, 0], t, ...(id === undefined ? { kind: 'surface' as const } : { kind: 'body' as const, id }) };
    };
    if (from[1] - radius >= 0 && to[1] - radius < 0) consider((from[1] - radius) / (from[1] - to[1]), 0, 1);
    for (const b of this.world.live()) {
      if (b.id === source || ignore.includes(b.id)) continue;
      const R = b.r + radius;
      const fx = from[0] - b.x;
      const fy = from[1] - b.y;
      const A = dx * dx + dy * dy;
      const B = 2 * (fx * dx + fy * dy);
      const C = fx * fx + fy * fy - R * R;
      if (C <= 0) {
        consider(0, fx / (Math.hypot(fx, fy) || 1), fy / (Math.hypot(fx, fy) || 1), b.id);
        continue;
      }
      const disc = B * B - 4 * A * C;
      if (A < 1e-12 || disc < 0) continue;
      const t = (-B - Math.sqrt(disc)) / (2 * A);
      const px = fx + dx * t;
      const py = fy + dy * t;
      consider(t, px / R, py / R, b.id);
    }
    return best;
  }

  applyModifier(m: ModifierApplication<SpatialLocus>): ModifierResult | null {
    if (m.concept !== P('gravity')) return null;
    const r = resolveSpatialRegion(m.locus, m.scope, [], 0, 0, 2);
    const id = this.nextZone++;
    this.world.zones.push({ id, x: r.center[0], y: r.center[1], r: r.radius, value: m.value });
    return { handle: id, costScale: spatialCostScale(r, 2) };
  }

  moveModifier(h: number, locus: SpatialLocus): void {
    const z = this.world.zones.find((x) => x.id === h);
    if (z) {
      z.x = locus.pos[0];
      z.y = locus.pos[1];
    }
  }

  revokeModifier(h: number): void {
    const i = this.world.zones.findIndex((z) => z.id === h);
    if (i >= 0) this.world.zones.splice(i, 1);
  }

  launchCarrier(l: CarrierLaunch<SpatialLocus>): CarrierHandle | null {
    return this.carriers.launch(l);
  }

  trackCarrier(h: CarrierHandle): CarrierState<SpatialLocus> | null {
    return this.carriers.track(h);
  }

  releaseCarrier(h: CarrierHandle): void {
    this.carriers.release(h);
  }

  mergeLoci(entries: ReadonlyArray<{ locus: SpatialLocus; weight: number }>): SpatialLocus {
    return mergeSpatialLoci(entries);
  }

  evolveLocus(locus: SpatialLocus, aspects: readonly ResolvedAspect[], elapsed: number): SpatialLocus {
    return evolveSpatialLocus(locus, aspects, elapsed, 2);
  }
}
