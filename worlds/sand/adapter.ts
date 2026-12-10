/** Thin OGMR adapter for the falling-sand + heat-field 2D world (`0013` / SpatialLocus + M2 2D area costScale). */
import {
  ALL_PHYSICAL_SCOPES, ALL_SPATIAL_ASPECTS, directionAt, distribute, falloffWeight,
  evolveSpatialLocus, mergeSpatialLoci, resolveSpatialRegion, spatialCostScale, type Hit, type SpatialLocus, type SpatialRegion,
} from '../../kits/spatial.ts';
import { PhysicalCarriers } from '../../kits/physical-carriers.ts';
import { shapeDistance } from '../../kits/physical-shapes.ts';
import type {
  Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, ModifierApplication,
  ModifierResult, Receipt, ResolvedAspect, SenseQuery, WorldCapabilities,
} from '../../src/performer/port.ts';
import { norm, sub, type Vec3 } from '../../kits/vec.ts';
import { AIR, CAPACITY, CELL, MASS, SAND, STEAM, STONE, WATER, type SandWorld } from './world.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const MATTER: Record<string, number> = { [P('solid')]: STONE, [P('liquid')]: WATER, [P('granular')]: SAND };
const MAX_PARTICLES = 4000;

export class SandAdapter implements Adapter<SpatialLocus> {
  readonly carriers: PhysicalCarriers;
  private readonly world: SandWorld;
  private nextZone = 1;

  constructor(world: SandWorld) {
    this.world = world;
    this.carriers = new PhysicalCarriers({
      dims: 2,
      gravity: [0, -9.81, 0],
      up: [0, 1, 0],
      probe: (a, b, r) => this.probe(a, b, r),
    });
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'falling-sand',
      groundings: [
        { concept: P('heat'), fidelity: 'native' },
        { concept: P('kinetic'), fidelity: 'native' },
        { concept: P('cohesion'), fidelity: 'native' },
        { concept: P('solid'), fidelity: 'native' },
        { concept: P('liquid'), fidelity: 'native' },
        { concept: P('granular'), fidelity: 'native' },
        { concept: P('gravity'), fidelity: 'native' },
      ],
      senses: [P('heat'), P('kinetic')],
      scopes: ALL_PHYSICAL_SCOPES,
      aspects: [...this.carriers.concepts, ...ALL_SPATIAL_ASPECTS],
    };
  }

  private cells(r: SpatialRegion, falloff: number, accept: (m: number) => boolean): Array<{ i: number; x: number; y: number; w: number }> {
    const out: Array<{ i: number; x: number; y: number; w: number }> = [];
    const c = r.center;
    const reach = r.radius + (r.shape?.concept === 'ogmr.physical:shell' ? (r.shape.args.width ?? 1) / 2 : 0);
    const x0 = Math.max(0, Math.floor((c[0] - reach) / CELL));
    const x1 = Math.min(this.world.w - 1, Math.floor((c[0] + reach) / CELL));
    const y0 = Math.max(0, Math.floor((c[1] - reach) / CELL));
    const y1 = Math.min(this.world.h - 1, Math.floor((c[1] + reach) / CELL));
    for (let y = y0; y <= y1; y++) {
      for (let x = x0; x <= x1; x++) {
        const i = this.world.idx(x, y);
        if (!accept(this.world.mat[i]!)) continue;
        const d = shapeDistance(r, [(x + 0.5) * CELL, (y + 0.5) * CELL, 0], CELL * 0.5);
        if (d >= 0) out.push({ i, x, y, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) });
      }
    }
    return out;
  }

  deliver(d: Delivery<SpatialLocus>): Receipt {
    const r = resolveSpatialRegion(d.locus, d.scope, d.aspects, d.progress, d.elapsed, 2);
    const W = this.world;
    const matter = MATTER[d.concept];
    if (matter !== undefined) {
      if (d.amount <= 0) return { absorbed: 0 };
      const free = this.cells(r, 0, (m) => m === AIR).sort((a, b) => b.w - a.w);
      const n = Math.min(free.length, Math.floor(d.amount / MASS[matter]!));
      for (const f of free.slice(0, n)) W.set(f.x, f.y, matter);
      return { absorbed: n * MASS[matter]! };
    }
    if (d.concept === P('heat')) {
      const cs = this.cells(r, r.falloff, () => true);
      const shares = distribute(d.amount, cs.map((c) => c.w));
      let absorbed = 0;
      cs.forEach((c, k) => {
        const cap = CAPACITY[W.mat[c.i]!]!;
        const t = Math.max(-200, Math.min(5000, W.temp[c.i]! + shares[k]! / cap));
        absorbed += Math.abs(t - W.temp[c.i]!) * cap;
        W.temp[c.i] = t;
      });
      return { absorbed: Math.min(absorbed, Math.abs(d.amount)) };
    }
    if (d.concept === P('kinetic')) {
      const cs = this.cells(r, r.falloff, (m) => m !== AIR);
      const shares = distribute(Math.abs(d.amount), cs.map((c) => c.w));
      let absorbed = 0;
      cs.forEach((c, k) => {
        const m = W.mat[c.i]!;
        const e = shares[k]!;
        if (m === STONE) {
          W.integ[c.i]! -= e * 0.5;
          if (W.integ[c.i]! <= 0) {
            W.mat[c.i] = SAND;
            W.crumbled++;
          }
          absorbed += e;
        } else if (W.particles.length < MAX_PARTICLES) {
          const v = Math.sqrt((2 * e) / MASS[m]!) / CELL;
          const dir = directionAt(r, [(c.x + 0.5) * CELL, (c.y + 0.5) * CELL, 0]);
          W.particles.push({ x: c.x + 0.5, y: c.y + 0.5, vx: dir[0] * v, vy: dir[1] * v, mat: m, temp: W.temp[c.i]! });
          W.mat[c.i] = AIR;
          absorbed += e;
        }
      });
      return { absorbed };
    }
    if (d.concept === P('cohesion')) {
      const accept = d.amount < 0 ? (m: number) => m === STONE : (m: number) => m === SAND;
      const cs = this.cells(r, r.falloff, accept);
      const shares = distribute(d.amount, cs.map((c) => c.w));
      cs.forEach((c, k) => {
        if (W.mat[c.i] === SAND) W.set(c.x, c.y, STONE);
        else {
          W.integ[c.i]! += shares[k]!;
          if (W.integ[c.i]! <= 0) {
            W.mat[c.i] = SAND;
            W.crumbled++;
          }
        }
      });
      return { absorbed: cs.length ? Math.abs(d.amount) : 0 };
    }
    return { absorbed: 0 };
  }

  sense(q: SenseQuery<SpatialLocus>): number {
    const r = resolveSpatialRegion(q.locus, q.scope, q.aspects, 0, q.elapsed, 2);
    const W = this.world;
    if (q.concept === P('heat')) return this.cells(r, 0, () => true).reduce((s, c) => s + W.temp[c.i]! * CAPACITY[W.mat[c.i]!]!, 0);
    if (q.concept === P('kinetic')) {
      return W.particles.reduce((s, p) => {
        const inside = shapeDistance(r, [p.x * CELL, p.y * CELL, 0]) >= 0;
        return inside ? s + 0.5 * MASS[p.mat]! * ((p.vx * CELL) ** 2 + (p.vy * CELL) ** 2) : s;
      }, 0);
    }
    return 0;
  }

  probe(from: Vec3, to: Vec3, radius: number): Hit | null {
    const L = Math.hypot(to[0] - from[0], to[1] - from[1]);
    const steps = Math.max(1, Math.ceil(L / (CELL * 0.5)));
    const back = norm(sub(from, to));
    for (let i = 1; i <= steps; i++) {
      const t = i / steps;
      const x = from[0] + (to[0] - from[0]) * t;
      const y = from[1] + (to[1] - from[1]) * t;
      const cx = Math.floor((x + back[0] * -radius) / CELL);
      const cy = Math.floor((y + back[1] * -radius) / CELL);
      if (!this.world.inside(cx, cy)) {
        if (cy < 0) return { point: [x, y, 0], normal: [0, 1, 0], t, kind: 'surface' };
        continue;
      }
      const m = this.world.mat[this.world.idx(cx, cy)]!;
      if (m !== AIR && m !== STEAM) return { point: [x, y, 0], normal: back, t, kind: 'surface' };
    }
    return null;
  }

  applyModifier(m: ModifierApplication<SpatialLocus>): ModifierResult | null {
    if (m.concept !== P('gravity')) return null;
    const r = resolveSpatialRegion(m.locus, m.scope, [], 0, 0, 2);
    const id = this.nextZone++;
    this.world.zones.push({ id, x: r.center[0] / CELL, y: r.center[1] / CELL, r: r.radius / CELL, value: m.value });
    return { handle: id, costScale: spatialCostScale(r, 2) };
  }

  moveModifier(h: number, locus: SpatialLocus): void {
    const z = this.world.zones.find((x) => x.id === h);
    if (z) {
      z.x = locus.pos[0] / CELL;
      z.y = locus.pos[1] / CELL;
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
