/** Thin OGMR adapter for the 2D rigid-body world. */
import { directionAt, distribute, falloffWeight } from '../../src/performer/kit.ts';
import type { Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, Hit, LocateQuery, ModifierApplication, Receipt, Region, SenseQuery, WorldCapabilities } from '../../src/performer/port.ts';
import { PhysicalCarriers } from '../../lexicons/physical-carriers.ts';
import { PHYSICAL_SHAPES, shapeDistance } from '../../lexicons/physical-shapes.ts';
import type { Vec3 } from '../../src/util/vec.ts';
import { SPECIFIC_HEAT, type Body, type RigidWorld } from './world.ts';

const P = (n: string): string => `ogmr.physical:${n}`;

export class RigidAdapter implements Adapter {
  readonly carriers: PhysicalCarriers;
  private readonly world: RigidWorld;
  private nextZone = 1;
  constructor(world: RigidWorld) {
    this.world = world;
    // Carriers move with the root lexicon's kit (gravity, thrust, bounce, pierce, homing, ...).
    this.carriers = new PhysicalCarriers({ dims: 2, gravity: [0, -world.g, 0], probe: (a, b, r, src, ig) => this.probe(a, b, r, src, ig), locate: (q) => this.locate(q) });
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'rigid2d', dims: 2, metersPerUnit: 1, gravity: [0, -this.world.g, 0],
      groundings: [
        { concept: P('kinetic'), fidelity: 'native' }, { concept: P('cohesion'), fidelity: 'native' },
        { concept: P('heat'), fidelity: 'approx' }, { concept: P('solid'), fidelity: 'native' },
        { concept: P('gravity'), fidelity: 'native' },
      ],
      senses: [P('kinetic'), P('heat'), P('solid')],
      carrierModifiers: this.carriers.concepts,
      shapes: PHYSICAL_SHAPES,
    };
  }

  private targets(r: Region, falloff: number): Array<{ b: Body; w: number }> {
    return this.world.live().flatMap((b) => {
      const d = shapeDistance(r, [b.x, b.y, 0], b.r);
      return d < 0 || b.fixed ? [] : [{ b, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) }];
    });
  }

  deliver(d: Delivery): Receipt {
    if (d.concept === P('solid')) {
      if (d.amount <= 0 || this.world.bodies.length > 400) return { absorbed: 0 };
      const r = Math.min(2, Math.max(0.05, Math.sqrt(d.amount / (Math.PI * 400))));
      this.world.addBody(d.region.center[0], Math.max(r, d.region.center[1]), r, d.amount);
      return { absorbed: d.amount };
    }
    const ts = this.targets(d.region, d.falloff);
    const shares = distribute(d.amount, ts.map((t) => t.w));
    const known = d.concept === P('kinetic') || d.concept === P('cohesion') || d.concept === P('heat');
    let absorbed = 0;
    ts.forEach(({ b }, i) => {
      const a = shares[i]!;
      if (d.concept === P('kinetic')) {
        const dv = Math.sqrt((2 * Math.abs(a)) / b.m);
        const dir = directionAt(d.region, [b.x, b.y, 0], d.dir, d.normal, d.bias);
        b.vx += dir[0] * dv;
        b.vy += dir[1] * dv;
      } else if (d.concept === P('cohesion')) {
        // Damage is taken in full; repair mends only what is missing (a body never exceeds its integrity).
        const mend = a > 0 ? Math.min(a, Math.max(0, b.maxIntegrity - b.integrity)) : a;
        b.integrity += mend;
        absorbed += Math.abs(mend);
        return;
      } else if (d.concept === P('heat')) b.temp += a / (b.m * SPECIFIC_HEAT);
      if (known) absorbed += Math.abs(a);
    });
    return { absorbed: Math.min(absorbed, Math.abs(d.amount)) };
  }

  sense(q: SenseQuery): number {
    const ts = q.subject !== undefined ? this.world.live().filter((b) => b.id === q.subject).map((b) => ({ b, w: 1 })) : this.targets(q.region, 0);
    if (q.concept === P('kinetic')) return ts.reduce((s, { b }) => s + 0.5 * b.m * (b.vx * b.vx + b.vy * b.vy), 0);
    if (q.concept === P('heat')) return ts.reduce((s, { b }) => s + b.temp * b.m * SPECIFIC_HEAT, 0);
    if (q.concept === P('solid')) return ts.reduce((s, { b }) => s + b.m, 0);
    return 0;
  }


  /** Nearest body (solid matter) in the region. There is no caster body, so concept null finds nothing. */
  locate(q: LocateQuery): Vec3 | null {
    if (q.concept !== P('solid')) return null;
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

  applyModifier(m: ModifierApplication): number | null {
    if (m.concept !== P('gravity')) return null;
    const id = this.nextZone++;
    this.world.zones.push({ id, x: m.region.center[0], y: m.region.center[1], r: m.region.radius, value: m.value });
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
