/** Thin OGMR adapter for the kinematic 3D world (`0013` / SpatialLocus + M2 3D volume costScale). */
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
import type { KinematicWorld, Point } from './world.ts';

const KINETIC = 'ogmr.physical:kinetic';
const GRAVITY = 'ogmr.physical:gravity';

export class KinematicAdapter implements Adapter<SpatialLocus> {
  readonly carriers: PhysicalCarriers;
  private readonly world: KinematicWorld;
  private readonly fields = new Map<number, { region: SpatialRegion; value: number }>();
  private nextField = 1;

  constructor(world: KinematicWorld) {
    this.world = world;
    world.gravityAt = (p) => {
      let s = 1;
      for (const f of this.fields.values()) if (shapeDistance(f.region, p.pos, p.r) >= 0) s += f.value;
      return s;
    };
    this.carriers = new PhysicalCarriers({
      dims: 3,
      gravity: [0, 0, -world.g],
      probe: (a, b, r, src, ig) => this.probe(a, b, r, src, ig),
      locate: (q) => this.locate(q),
    });
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'kinematic3d',
      groundings: [
        { concept: KINETIC, fidelity: 'native' },
        { concept: GRAVITY, fidelity: 'native' },
      ],
      senses: [KINETIC],
      scopes: ALL_PHYSICAL_SCOPES,
      aspects: [...this.carriers.concepts, ...ALL_SPATIAL_ASPECTS],
    };
  }

  private inRegion(region: SpatialRegion, falloff: number): Array<{ p: Point; w: number }> {
    return this.world.points.flatMap((p) => {
      const dd = shapeDistance(region, p.pos, p.r);
      return dd < 0 ? [] : [{ p, w: Math.max(falloffWeight(Math.min(dd, region.radius), region.radius, falloff), 1e-3) }];
    });
  }

  deliver(d: Delivery<SpatialLocus>): Receipt {
    if (d.concept !== KINETIC) return { absorbed: 0 };
    const r = resolveSpatialRegion(d.locus, d.scope, d.aspects, d.progress, d.elapsed, 3);
    const ts = this.inRegion(r, r.falloff);
    const shares = distribute(Math.abs(d.amount), ts.map((t) => t.w));
    ts.forEach(({ p }, i) => {
      const dir = directionAt(r, p.pos);
      const along = p.vel[0] * dir[0] + p.vel[1] * dir[1] + p.vel[2] * dir[2];
      const q = along * Math.abs(along) + (2 * shares[i]!) / p.m;
      const dv = Math.sign(q) * Math.sqrt(Math.abs(q)) - along;
      for (let k = 0; k < 3; k++) p.vel[k]! += dir[k]! * dv;
    });
    return { absorbed: ts.length ? Math.abs(d.amount) : 0 };
  }

  applyModifier(m: ModifierApplication<SpatialLocus>): ModifierResult | null {
    if (m.concept !== GRAVITY) return null;
    const r = resolveSpatialRegion(m.locus, m.scope, [], 0, 0, 3);
    const id = this.nextField++;
    this.fields.set(id, { region: r, value: m.value });
    return { handle: id, costScale: spatialCostScale(r, 3) };
  }

  moveModifier(h: number, locus: SpatialLocus): void {
    const f = this.fields.get(h);
    if (f) f.region = { ...f.region, center: [...locus.pos] };
  }

  revokeModifier(h: number): void {
    this.fields.delete(h);
  }

  sense(q: SenseQuery<SpatialLocus>): number {
    if (q.concept !== KINETIC) return 0;
    const r = resolveSpatialRegion(q.locus, q.scope, q.aspects, 0, q.elapsed, 3);
    return this.inRegion(r, 0).reduce((s, { p }) => s + 0.5 * p.m * (p.vel[0] ** 2 + p.vel[1] ** 2 + p.vel[2] ** 2), 0);
  }

  locate(q: LocateQuery): Vec3 | null {
    if (q.concept !== 'ogmr.physical:solid' && q.concept !== 'ogmr.physical:creature') return null;
    const ignore = q.ignore ?? [];
    let best: { d: number; p: Vec3 } | null = null;
    for (const p of this.world.points) {
      if (ignore.includes(p.id)) continue;
      const d = shapeDistance(q.region, p.pos, p.r);
      if (d >= 0 && (!best || d < best.d)) best = { d, p: [...p.pos] };
    }
    return best?.p ?? null;
  }

  probe(from: Vec3, to: Vec3, radius: number, _source?: unknown, ignore: readonly unknown[] = []): Hit | null {
    let best: Hit | null = null;
    const d: Vec3 = [to[0] - from[0], to[1] - from[1], to[2] - from[2]];
    if (from[2] - radius >= 0 && to[2] - radius < 0) {
      const t = (from[2] - radius) / (from[2] - to[2]);
      best = { point: [from[0] + d[0] * t, from[1] + d[1] * t, from[2] + d[2] * t], normal: [0, 0, 1], t, kind: 'surface' };
    }
    for (const p of this.world.points) {
      if (ignore.includes(p.id)) continue;
      const f: Vec3 = [from[0] - p.pos[0], from[1] - p.pos[1], from[2] - p.pos[2]];
      const R = p.r + radius;
      const A = d[0] ** 2 + d[1] ** 2 + d[2] ** 2;
      const B = 2 * (f[0] * d[0] + f[1] * d[1] + f[2] * d[2]);
      const C = f[0] ** 2 + f[1] ** 2 + f[2] ** 2 - R * R;
      const disc = B * B - 4 * A * C;
      if (A < 1e-12 || disc < 0 || C <= 0) continue;
      const t = (-B - Math.sqrt(disc)) / (2 * A);
      if (t < 0 || t > 1 || (best && best.t <= t)) continue;
      const q: Vec3 = [f[0] + d[0] * t, f[1] + d[1] * t, f[2] + d[2] * t];
      best = { point: [from[0] + d[0] * t, from[1] + d[1] * t, from[2] + d[2] * t], normal: [q[0] / R, q[1] / R, q[2] / R], t, kind: 'body', id: p.id };
    }
    return best;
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
    return evolveSpatialLocus(locus, aspects, elapsed, 3);
  }
}
