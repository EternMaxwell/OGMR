/**
 * Thin OGMR adapter for the Rapier 3D world. Kinetic energy becomes impulses, cohesion becomes
 * crate integrity (damage or repair), gravity becomes engine gravity zones; probes are Rapier shape
 * casts. Heat has no grounding here, so the binding plan reports it as dissipated.
 */
import RAPIER from '@dimforge/rapier3d-compat';
import { directionAt, distribute, falloffWeight, regionDistance } from '../../src/performer/kit.ts';
import type { Adapter, Delivery, Hit, ModifierApplication, ModifierHandle, Receipt, Region, SenseQuery, WorldCapabilities } from '../../src/performer/port.ts';
import type { Vec3 } from '../../src/util/vec.ts';
import { INTEGRITY_PER_M3, type Body, type RapierWorld } from './world.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const IDENTITY = { x: 0, y: 0, z: 0, w: 1 };

export class RapierAdapter implements Adapter {
  private readonly world: RapierWorld;
  constructor(world: RapierWorld) {
    this.world = world;
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'rapier3d', dims: 3, metersPerUnit: 1, gravity: [0, 0, -this.world.g],
      groundings: [{ concept: P('kinetic'), fidelity: 'native' }, { concept: P('cohesion'), fidelity: 'native' }, { concept: P('gravity'), fidelity: 'native' }],
      senses: [P('kinetic'), P('cohesion')],
    };
  }

  private inRegion(region: Region, falloff: number, boxesOnly = false): Array<{ b: Body; p: Vec3; w: number }> {
    return this.world.live().flatMap((b) => {
      if (boxesOnly && b.shape !== 'box') return [];
      const p = this.world.pos(b);
      const d = regionDistance(region, p, b.size);
      return d < 0 ? [] : [{ b, p, w: Math.max(falloffWeight(Math.min(d, region.radius), region.radius, falloff), 1e-3) }];
    });
  }

  deliver(d: Delivery): Receipt {
    const E = Math.abs(d.amount);
    if (d.concept === P('kinetic')) {
      const ts = this.inRegion(d.region, d.falloff);
      const shares = distribute(E, ts.map((t) => t.w));
      ts.forEach(({ b, p }, i) => {
        // Add the energy to the kinetic energy of the motion along the direction field.
        const dir = directionAt(d.region, p, d.dir, d.normal, d.bias);
        const m = b.rb.mass();
        const v = this.world.vel(b);
        const along = v[0] * dir[0] + v[1] * dir[1] + v[2] * dir[2];
        const q = along * Math.abs(along) + (2 * shares[i]!) / m;
        const j = m * (Math.sign(q) * Math.sqrt(Math.abs(q)) - along);
        b.rb.applyImpulse({ x: dir[0] * j, y: dir[1] * j, z: dir[2] * j }, true);
      });
      return { absorbed: ts.length ? E : 0 };
    }
    if (d.concept === P('cohesion')) {
      const ts = this.inRegion(d.region, d.falloff, true);
      const shares = distribute(E, ts.map((t) => t.w));
      let absorbed = 0;
      ts.forEach(({ b }, i) => {
        if (d.amount < 0) {
          absorbed += shares[i]!;
          this.world.damage(b, shares[i]!);
        } else {
          const room = Math.max(0, INTEGRITY_PER_M3 * (2 * b.size) ** 3 - b.integrity);
          const r = Math.min(room, shares[i]!);
          b.integrity += r;
          absorbed += r;
        }
      });
      return { absorbed: Math.min(absorbed, E) };
    }
    return { absorbed: 0 };
  }

  sense(q: SenseQuery): number {
    if (q.concept === P('kinetic'))
      return this.inRegion(q.region, 0).reduce((s, { b }) => {
        const v = this.world.vel(b);
        return s + 0.5 * b.rb.mass() * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2);
      }, 0);
    if (q.concept === P('cohesion')) return this.inRegion(q.region, 0, true).reduce((s, { b }) => s + Math.max(0, b.integrity), 0);
    return 0;
  }

  probe(from: Vec3, to: Vec3, radius: number): Hit | null {
    const vel = { x: to[0] - from[0], y: to[1] - from[1], z: to[2] - from[2] };
    if (Math.hypot(vel.x, vel.y, vel.z) < 1e-12) return null;
    this.world.syncQueries();
    const hit = this.world.engine.castShape({ x: from[0], y: from[1], z: from[2] }, IDENTITY, vel, new RAPIER.Ball(radius), 0, 1, true);
    if (!hit) return null;
    const w = hit.witness1;
    const n = hit.normal1;
    return { point: [w.x, w.y, w.z], normal: [n.x, n.y, n.z], t: Math.min(1, Math.max(0, hit.time_of_impact)) };
  }

  applyModifier(m: ModifierApplication): ModifierHandle | null {
    // gravity is an offset as a fraction of g: g_eff = g x (1 + value).
    return m.concept === P('gravity') ? this.world.addZone(m.region, 1 + m.value) : null;
  }

  revokeModifier(h: ModifierHandle): void {
    this.world.removeZone(h);
  }
}
