/** Thin OGMR adapter for the falling-sand + heat-field world. */
import { directionAt, distribute, falloffWeight } from '../../src/performer/kit.ts';
import type { Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, Hit, ModifierApplication, Receipt, Region, SenseQuery, WorldCapabilities } from '../../src/performer/port.ts';
import { PhysicalCarriers } from '../../lexicons/physical-carriers.ts';
import { PHYSICAL_SHAPES, shapeDistance } from '../../lexicons/physical-shapes.ts';
import { norm, sub, type Vec3 } from '../../src/util/vec.ts';
import { AIR, CAPACITY, CELL, MASS, SAND, STEAM, STONE, WATER, type SandWorld } from './world.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const MATTER: Record<string, number> = { [P('solid')]: STONE, [P('liquid')]: WATER, [P('granular')]: SAND };
const MAX_PARTICLES = 4000;

export class SandAdapter implements Adapter {
  readonly carriers: PhysicalCarriers;
  private readonly world: SandWorld;
  private nextZone = 1;
  constructor(world: SandWorld) {
    this.world = world;
    // Carriers move with the root lexicon's kit (gravity, thrust, bounce, pierce, homing, ...).
    this.carriers = new PhysicalCarriers({ dims: 2, gravity: [0, -9.81, 0], probe: (a, b, r) => this.probe(a, b, r) });
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'falling-sand', dims: 2, metersPerUnit: CELL, gravity: [0, -9.81, 0],
      groundings: [
        { concept: P('heat'), fidelity: 'native' }, { concept: P('kinetic'), fidelity: 'native' },
        { concept: P('cohesion'), fidelity: 'native' }, { concept: P('solid'), fidelity: 'native' },
        { concept: P('liquid'), fidelity: 'native' }, { concept: P('granular'), fidelity: 'native' },
        { concept: P('gravity'), fidelity: 'native' },
      ],
      senses: [P('heat'), P('kinetic')],
      carrierModifiers: this.carriers.concepts,
      shapes: PHYSICAL_SHAPES,
    };
  }

  /** Cells (index, centre, weight) inside a region, optionally filtered by material. */
  private cells(r: Region, falloff: number, accept: (m: number) => boolean): Array<{ i: number; x: number; y: number; w: number }> {
    const out: Array<{ i: number; x: number; y: number; w: number }> = [];
    const c = r.center;
    const x0 = Math.max(0, Math.floor((c[0] - r.radius) / CELL));
    const x1 = Math.min(this.world.w - 1, Math.floor((c[0] + r.radius) / CELL));
    const y0 = Math.max(0, Math.floor((c[1] - r.radius) / CELL));
    const y1 = Math.min(this.world.h - 1, Math.floor((c[1] + r.radius) / CELL));
    for (let y = y0; y <= y1; y++)
      for (let x = x0; x <= x1; x++) {
        const i = this.world.idx(x, y);
        if (!accept(this.world.mat[i]!)) continue;
        const d = shapeDistance(r, [(x + 0.5) * CELL, (y + 0.5) * CELL, 0], CELL * 0.5);
        if (d >= 0) out.push({ i, x, y, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) });
      }
    return out;
  }

  deliver(d: Delivery): Receipt {
    const W = this.world;
    const matter = MATTER[d.concept];
    if (matter !== undefined) {
      if (d.amount <= 0) return { absorbed: 0 };
      const free = this.cells(d.region, 0, (m) => m === AIR).sort((a, b) => b.w - a.w);
      const n = Math.min(free.length, Math.floor(d.amount / MASS[matter]!));
      for (const f of free.slice(0, n)) W.set(f.x, f.y, matter);
      return { absorbed: n * MASS[matter]! };
    }
    if (d.concept === P('heat')) {
      const cs = this.cells(d.region, d.falloff, () => true);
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
      const cs = this.cells(d.region, d.falloff, (m) => m !== AIR);
      const shares = distribute(Math.abs(d.amount), cs.map((c) => c.w));
      let absorbed = 0;
      cs.forEach((c, k) => {
        const m = W.mat[c.i]!;
        const e = shares[k]!;
        if (m === STONE) {
          W.integ[c.i]! -= e * 0.5; // shockwaves crack stone
          if (W.integ[c.i]! <= 0) {
            W.mat[c.i] = SAND;
            W.crumbled++;
          }
          absorbed += e;
        } else if (W.particles.length < MAX_PARTICLES) {
          const v = Math.sqrt((2 * e) / MASS[m]!) / CELL;
          const dir = directionAt(d.region, [(c.x + 0.5) * CELL, (c.y + 0.5) * CELL, 0], d.dir, d.normal, d.bias);
          W.particles.push({ x: c.x + 0.5, y: c.y + 0.5, vx: dir[0] * v, vy: dir[1] * v, mat: m, temp: W.temp[c.i]! });
          W.mat[c.i] = AIR;
          absorbed += e;
        }
      });
      return { absorbed };
    }
    if (d.concept === P('cohesion')) {
      const accept = d.amount < 0 ? (m: number) => m === STONE : (m: number) => m === SAND;
      const cs = this.cells(d.region, d.falloff, accept);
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

  sense(q: SenseQuery): number {
    const W = this.world;
    if (q.concept === P('heat')) return this.cells(q.region, 0, () => true).reduce((s, c) => s + W.temp[c.i]! * CAPACITY[W.mat[c.i]!]!, 0);
    if (q.concept === P('kinetic'))
      return W.particles.reduce((s, p) => {
        const inside = shapeDistance(q.region, [p.x * CELL, p.y * CELL, 0]) >= 0;
        return inside ? s + 0.5 * MASS[p.mat]! * ((p.vx * CELL) ** 2 + (p.vy * CELL) ** 2) : s;
      }, 0);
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
        if (cy < 0) return { point: [x, y, 0], normal: [0, 1, 0], t };
        continue;
      }
      const m = this.world.mat[this.world.idx(cx, cy)]!;
      if (m !== AIR && m !== STEAM) return { point: [x, y, 0], normal: back, t };
    }
    return null;
  }

  applyModifier(m: ModifierApplication): number | null {
    if (m.concept !== P('gravity')) return null;
    const id = this.nextZone++;
    this.world.zones.push({ id, x: m.region.center[0] / CELL, y: m.region.center[1] / CELL, r: m.region.radius / CELL, value: m.value });
    return id;
  }

  revokeModifier(h: number): void {
    const i = this.world.zones.findIndex((z) => z.id === h);
    if (i >= 0) this.world.zones.splice(i, 1);
  }

  launchCarrier(l: CarrierLaunch): CarrierHandle | null {
    return this.carriers.launch(l);
  }

  trackCarrier(h: CarrierHandle): CarrierState | null {
    return this.carriers.track(h);
  }

  releaseCarrier(h: CarrierHandle): void {
    this.carriers.release(h);
  }
}
