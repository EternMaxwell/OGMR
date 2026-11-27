/**
 * Thin OGMR adapter for the Rapier 3D world. Kinetic energy becomes impulses, cohesion becomes
 * crate integrity (damage or repair), gravity becomes engine gravity zones; probes are Rapier shape
 * casts. Heat has no grounding here, so the binding plan reports it as dissipated.
 */
import RAPIER from '@dimforge/rapier3d-compat';
import { directionAt, distribute, falloffWeight, regionDistance } from '../../src/performer/kit.ts';
import type { Adapter, CarrierHandle, CarrierLaunch, CarrierState, Delivery, Hit, LocateQuery, ModifierApplication, ModifierHandle, Receipt, Region, SenseQuery, WorldCapabilities } from '../../src/performer/port.ts';
import { addScaled, cross, dot, norm, perpendicular, rotate, scale, sub, type Vec3, rejectFrom } from '../../src/util/vec.ts';
import { INTEGRITY_PER_M3, type Body, type RapierWorld } from './world.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const W = (n: string): string => `demo.wand:${n}`;

/** Requested motion of a native carrier that the engine does not do by itself. */
interface Flight {
  accel: number;
  steer: number;
  seek: string | null;
  home: Vec3;
  range: number;
  source: unknown;
  ignore: unknown[];
  age: number;
  wave: number;
  orbit: number;
  centre: Vec3;
  speed: number;
  /** The sideways wave velocity currently added on top of the flight (taken off before the next step). */
  lateral: Vec3;
}
const IDENTITY = { x: 0, y: 0, z: 0, w: 1 };

export class RapierAdapter implements Adapter {
  private readonly world: RapierWorld;

  private readonly flights = new Map<number, Flight>();
  constructor(world: RapierWorld) {
    this.world = world;
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'rapier3d', dims: 3, metersPerUnit: 1, gravity: [0, 0, -this.world.g],
      groundings: [{ concept: P('kinetic'), fidelity: 'native' }, { concept: P('cohesion'), fidelity: 'native' }, { concept: P('gravity'), fidelity: 'native' }],
      senses: [P('kinetic'), P('cohesion'), P('solid')],
      // Carrier modifiers this world realises on its native projectiles.
      carrierModifiers: [P('gravity'), P('drag'), W('wave'), W('orbit')],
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
    // A subject (the body a carrier struck) is sensed alone.
    const pick = (boxesOnly: boolean): Body[] =>
      q.subject !== undefined ? this.world.live().filter((b) => b.id === q.subject && (!boxesOnly || b.shape === 'box')) : this.inRegion(q.region, 0, boxesOnly).map((t) => t.b);
    if (q.concept === P('kinetic'))
      return pick(false).reduce((s, b) => {
        const v = this.world.vel(b);
        return s + 0.5 * b.rb.mass() * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2);
      }, 0);
    if (q.concept === P('cohesion')) return pick(true).reduce((s, b) => s + Math.max(0, b.integrity), 0);
    if (q.concept === P('solid')) return pick(false).reduce((s, b) => s + b.rb.mass(), 0);
    return 0;
  }

  probe(from: Vec3, to: Vec3, radius: number, _source?: unknown, ignore: readonly unknown[] = []): Hit | null {
    const vel = { x: to[0] - from[0], y: to[1] - from[1], z: to[2] - from[2] };
    if (Math.hypot(vel.x, vel.y, vel.z) < 1e-12) return null;
    this.world.syncQueries();
    const skip = (c: RAPIER.Collider): boolean => {
      const b = this.world.bodyOf(c);
      return !(b && ignore.includes(b.id)) && !this.world.isProjectile(c);
    };
    const hit = this.world.engine.castShape({ x: from[0], y: from[1], z: from[2] }, IDENTITY, vel, new RAPIER.Ball(radius), 0, 1, true, undefined, undefined, undefined, undefined, skip);
    if (!hit) return null;
    const w = hit.witness1;
    const n = hit.normal1;
    const b = this.world.bodyOf(hit.collider);
    return { point: [w.x, w.y, w.z], normal: [n.x, n.y, n.z], t: Math.min(1, Math.max(0, hit.time_of_impact)), ...(b ? { kind: 'body' as const, id: b.id } : { kind: 'surface' as const }) };
  }

  /** Nearest crate or ball (solid matter) in the region; there is no caster body. */
  locate(q: LocateQuery): Vec3 | null {
    if (q.concept !== P('solid')) return null;
    const ignore = q.ignore ?? [];
    let best: { d: number; p: Vec3 } | null = null;
    for (const b of this.world.live()) {
      if (ignore.includes(b.id)) continue;
      const p = this.world.pos(b);
      const d = regionDistance(q.region, p, b.size);
      if (d >= 0 && (!best || d < best.d)) best = { d, p };
    }
    return best?.p ?? null;
  }

  // ---- native carriers ----------------------------------------------------------------------

  launchCarrier(l: CarrierLaunch): CarrierHandle | null {
    let gravityScale = l.gravityScale;
    let damping = 0;
    for (const m of l.modifiers) {
      if (m.concept === P('gravity')) gravityScale *= 1 + m.value;
      if (m.concept === P('drag')) damping += m.value;
    }
    const p = this.world.launch(l.pos, l.vel, l.bodyRadius, gravityScale, l.bounces >= 1 ? l.restitution : 0, damping);
    const wave = l.modifiers.find((m) => m.concept === W('wave'))?.value ?? 0;
    const orbit = l.modifiers.find((m) => m.concept === W('orbit'))?.value ?? 0;
    const speed = Math.hypot(...l.vel);
    this.flights.set(p.id, { accel: l.accel, steer: l.steer, seek: l.seek, home: [...l.home], range: l.range, source: l.source, ignore: [], age: 0, wave, orbit: orbit * 4, centre: [...l.pos], speed, lateral: [0, 0, 0] });
    return p.id;
  }

  trackCarrier(h: CarrierHandle): CarrierState | null {
    const p = this.world.projectiles.get(h);
    const f = this.flights.get(h);
    if (!p || !f) return null;
    const t = p.rb.translation();
    const pos: Vec3 = [t.x, t.y, t.z];
    const contacts = p.contacts.splice(0);
    for (const c of contacts) if (c.id !== undefined) f.ignore.push(c.id);
    // Requested motion the engine does not do by itself: acceleration and steering.
    const lv = p.rb.linvel();
    let vel: Vec3 = [lv.x, lv.y, lv.z];
    const dt = this.world.lastDt;
    if (f.accel !== 0) vel = scale(vel, Math.exp(f.accel * dt));
    const speed = Math.hypot(...vel);
    if (f.steer !== 0 && speed > 1e-9) {
      // The caster: this world has no caster body, so it steers home to where the cast began.
      const target = this.locate({ concept: f.seek, region: { center: pos, radius: f.range, coneCos: -1, forward: vel }, source: f.source, ignore: f.ignore }) ?? (f.seek === null ? f.home : null);
      if (target) {
        const cur = scale(vel, 1 / speed);
        const want = norm(sub(target, pos), cur);
        // Dead ahead or behind: a level turn, about the vertical.
        const axis = norm(cross(cur, want), norm(rejectFrom([0, 0, 1], cur), perpendicular(cur)));
        const angle = Math.acos(Math.max(-1, Math.min(1, dot(cur, want))));
        const turn = f.steer > 0 ? Math.min(angle, f.steer * dt) : -Math.min(Math.PI - angle, -f.steer * dt);
        vel = scale(norm(rotate(cur, axis, turn), cur), speed);
      }
    }
    // Path carrier modifiers. Orbit: circle the launch point at the launch speed (radius orbit x 4 m).
    // Wave: add a sideways oscillation (amplitude wave m, 2 Hz) across the direction of flight.
    f.age += dt;
    if (f.orbit > 0) {
      const r = sub(pos, f.centre);
      const out = norm([r[0], r[1], 0], [1, 0, 0]);
      const tangent: Vec3 = [-out[1], out[0], 0];
      const pull = (f.orbit - Math.hypot(r[0], r[1])) * 4;
      vel = [tangent[0] * f.speed + out[0] * pull, tangent[1] * f.speed + out[1] * pull, vel[2]];
    } else if (f.wave > 0 && speed > 1e-9) {
      // Sideways offset A sin(wt): add the velocity A w cos(wt) across the heading, where the heading
      // is the flight without the wave (so the wave neither drifts nor turns the flight).
      const base = sub(vel, f.lateral);
      const side = norm(cross(base, [0, 0, 1]), [0, 1, 0]);
      const w = 2 * Math.PI * 2;
      f.lateral = scale(side, f.wave * w * Math.cos(w * f.age));
      vel = addScaled(base, f.lateral, 1);
    }
    p.rb.setLinvel({ x: vel[0], y: vel[1], z: vel[2] }, true);
    // A carrier at rest is not stopped: it waits for its lifetime like any other (stopped means absorbed or destroyed).
    return { pos, vel, contacts, stopped: false };
  }

  releaseCarrier(h: CarrierHandle): void {
    this.flights.delete(h);
    this.world.release(h);
  }

  applyModifier(m: ModifierApplication): ModifierHandle | null {
    // gravity is an offset as a fraction of g: g_eff = g x (1 + value).
    return m.concept === P('gravity') ? this.world.addZone(m.region, 1 + m.value) : null;
  }

  revokeModifier(h: ModifierHandle): void {
    this.world.removeZone(h);
  }
}
