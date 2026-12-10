/** Thin OGMR adapter for the Rapier 3D world (`0013` / SpatialLocus + M2 3D volume costScale). */
import RAPIER from '@dimforge/rapier3d-compat';
import {
  ALL_PHYSICAL_SCOPES, ALL_SPATIAL_ASPECTS, directionAt, distribute, falloffWeight,
  launchSpatialInstance, evolveSpatialLocus, mergeSpatialLoci, resolveSpatialRegion, spatialCostScale,
  type Hit, type SpatialLocus, type SpatialRegion,
} from '../../kits/spatial.ts';
import { MOTION, readMotion, turnToward, type LocateQuery } from '../../kits/physical-carriers.ts';
import { shapeDistance } from '../../kits/physical-shapes.ts';
import type {
  Adapter, CarrierContact, CarrierHandle, CarrierLaunch, CarrierState, Delivery,
  ModifierApplication, ModifierHandle, ModifierResult, Receipt, ResolvedAspect, SenseQuery, WorldCapabilities,
} from '../../src/performer/port.ts';
import { addScaled, cross, norm, perpendicular, rejectFrom, scale, sub, type Vec3 } from '../../kits/vec.ts';
import { INTEGRITY_PER_M3, type Body, type RapierWorld } from './world.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const W = (n: string): string => `demo.wand:${n}`;

interface Flight {
  thrust: number;
  seeks: Array<{ concept: string | null; rate: number }>;
  bouncesLeft: number;
  piercesLeft: number;
  home: Vec3;
  normal: Vec3;
  lastForward: Vec3;
  source: unknown;
  ignore: unknown[];
  age: number;
  wave: number;
  orbit: number;
  pingPong: number;
  spiral: number;
  centre: Vec3;
  baseDir: Vec3;
  speed: number;
  lateral: Vec3;
}
const IDENTITY = { x: 0, y: 0, z: 0, w: 1 };

export class RapierAdapter implements Adapter<SpatialLocus> {
  private readonly world: RapierWorld;
  private readonly flights = new Map<number, Flight>();

  constructor(world: RapierWorld) {
    this.world = world;
  }

  capabilities(): WorldCapabilities {
    return {
      name: 'rapier3d',
      groundings: [
        { concept: P('kinetic'), fidelity: 'native' },
        { concept: P('cohesion'), fidelity: 'native' },
        { concept: P('gravity'), fidelity: 'native' },
      ],
      senses: [P('kinetic'), P('cohesion'), P('solid')],
      scopes: ALL_PHYSICAL_SCOPES,
      aspects: [
        MOTION.gravity, MOTION.drag, MOTION.thrust, MOTION.bounce, MOTION.restitution,
        MOTION.pierce, MOTION.homing, MOTION.recall, W('wave'), W('orbit'), W('ping-pong'), W('spiral'),
        ...ALL_SPATIAL_ASPECTS,
      ],
    };
  }

  private inRegion(region: SpatialRegion, falloff: number, boxesOnly = false): Array<{ b: Body; p: Vec3; w: number }> {
    return this.world.live().flatMap((b) => {
      if (boxesOnly && b.shape !== 'box') return [];
      const p = this.world.pos(b);
      const d = shapeDistance(region, p, b.size);
      return d < 0 ? [] : [{ b, p, w: Math.max(falloffWeight(Math.min(d, region.radius), region.radius, falloff), 1e-3) }];
    });
  }

  deliver(d: Delivery<SpatialLocus>): Receipt {
    const r = resolveSpatialRegion(d.locus, d.scope, d.aspects, d.progress, d.elapsed, 3);
    const E = Math.abs(d.amount);
    if (d.concept === P('kinetic')) {
      const ts = this.inRegion(r, r.falloff);
      const shares = distribute(E, ts.map((t) => t.w));
      ts.forEach(({ b, p }, i) => {
        const dir = directionAt(r, p);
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
      const ts = this.inRegion(r, r.falloff, true);
      const shares = distribute(E, ts.map((t) => t.w));
      let absorbed = 0;
      ts.forEach(({ b }, i) => {
        if (d.amount < 0) {
          absorbed += shares[i]!;
          this.world.damage(b, shares[i]!);
        } else {
          const room = Math.max(0, INTEGRITY_PER_M3 * (2 * b.size) ** 3 - b.integrity);
          const mend = Math.min(room, shares[i]!);
          b.integrity += mend;
          absorbed += mend;
        }
      });
      return { absorbed: Math.min(absorbed, E) };
    }
    return { absorbed: 0 };
  }

  sense(q: SenseQuery<SpatialLocus>): number {
    const r = resolveSpatialRegion(q.locus, q.scope, q.aspects, 0, q.elapsed, 3);
    const pick = (boxesOnly: boolean): Body[] =>
      q.locus.subject !== undefined
        ? this.world.live().filter((b) => b.id === q.locus.subject && (!boxesOnly || b.shape === 'box'))
        : this.inRegion(r, 0, boxesOnly).map((t) => t.b);
    if (q.concept === P('kinetic')) {
      return pick(false).reduce((s, b) => {
        const v = this.world.vel(b);
        return s + 0.5 * b.rb.mass() * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2);
      }, 0);
    }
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

  locate(q: LocateQuery): Vec3 | null {
    if (q.concept !== P('solid') && q.concept !== P('creature')) return null;
    const ignore = q.ignore ?? [];
    let best: { d: number; p: Vec3 } | null = null;
    for (const b of this.world.live()) {
      if (ignore.includes(b.id)) continue;
      const p = this.world.pos(b);
      const d = shapeDistance(q.region, p, b.size);
      if (d >= 0 && (!best || d < best.d)) best = { d, p };
    }
    return best?.p ?? null;
  }

  launchCarrier(l: CarrierLaunch<SpatialLocus>): CarrierHandle | null {
    const sp = launchSpatialInstance(l.locus, l.index, l.count, l.scope, 3);
    const m = readMotion(l.modifiers);
    const p = this.world.launch(sp.pos, sp.vel, sp.bodyRadius, m.gravityScale, m.bounces >= 1 ? m.restitution : 0, m.drag);
    for (const id of sp.ignore) if (typeof id === 'number') p.struck.add(id);
    const wave = l.modifiers.find((x) => x.concept === W('wave'))?.value ?? 0;
    const orbit = l.modifiers.find((x) => x.concept === W('orbit'))?.value ?? 0;
    const pingPong = l.modifiers.find((x) => x.concept === W('ping-pong'))?.value ?? 0;
    const spiral = l.modifiers.find((x) => x.concept === W('spiral'))?.value ?? 0;
    const seeks = [{ concept: P('creature') as string | null, rate: m.homing }, { concept: null, rate: m.recall }].filter((s) => s.rate !== 0);
    const speed = Math.hypot(...sp.vel);
    this.flights.set(p.id, {
      thrust: m.thrust, seeks, bouncesLeft: m.bounces, piercesLeft: m.pierces, home: sp.home, normal: sp.normal, lastForward: sp.forward,
      source: l.source, ignore: [...sp.ignore], age: 0, wave, orbit: orbit * 4, pingPong, spiral, centre: [...sp.pos], baseDir: [...sp.forward], speed, lateral: [0, 0, 0],
    });
    return p.id;
  }

  trackCarrier(h: CarrierHandle): CarrierState<SpatialLocus> | null {
    const p = this.world.projectiles.get(h);
    const f = this.flights.get(h);
    if (!p || !f) return null;
    const t = p.rb.translation();
    const pos: Vec3 = [t.x, t.y, t.z];
    const lv0 = p.rb.linvel();
    let vel: Vec3 = [lv0.x, lv0.y, lv0.z];
    if (Math.hypot(...vel) > 1e-9) f.lastForward = norm(vel);

    const contacts: CarrierContact<SpatialLocus>[] = [];
    let stopped = false;
    for (const c of p.contacts.splice(0)) {
      const hitLocus: SpatialLocus = {
        pos: [...c.point],
        vel: [...vel],
        forward: f.lastForward,
        normal: f.normal,
        home: f.home,
        ...(c.id !== undefined ? { subject: c.id } : {}),
      };
      contacts.push({ locus: hitLocus, detail: c.kind ?? 'surface' });
      if (c.kind === 'body' && f.piercesLeft >= 1) {
        f.piercesLeft--;
        if (c.id !== undefined) f.ignore.push(c.id);
      } else if (c.kind !== 'body' && f.bouncesLeft >= 1) {
        f.bouncesLeft--;
      } else {
        stopped = true;
        break;
      }
    }
    if (stopped) {
      return { locus: { pos, vel: [0, 0, 0], forward: f.lastForward, normal: f.normal, home: f.home }, contacts, stopped: true };
    }
    const dt = this.world.lastDt;
    if (f.thrust !== 0) vel = scale(vel, Math.exp(f.thrust * dt));
    for (const s of f.seeks) {
      const reg: SpatialRegion = { center: pos, radius: 15, coneCos: -1, falloff: 0, forward: f.lastForward, normal: f.normal, dir: [0, 0, 0] };
      const target = this.locate({ concept: s.concept, region: reg, source: f.source, ignore: f.ignore }) ?? (s.concept === null ? f.home : null);
      if (target) vel = turnToward(vel, pos, target, s.rate, dt, norm(rejectFrom([0, 0, 1], norm(vel, [1, 0, 0])), perpendicular(norm(vel, [1, 0, 0]))));
    }
    const speed = Math.hypot(...vel);
    f.age += dt;
    if (f.orbit > 0) {
      const r = sub(pos, f.centre);
      const out = norm([r[0], r[1], 0], [1, 0, 0]);
      const tangent: Vec3 = [-out[1], out[0], 0];
      const pull = (f.orbit - Math.hypot(r[0], r[1])) * 4;
      vel = [tangent[0] * f.speed + out[0] * pull, tangent[1] * f.speed + out[1] * pull, vel[2]];
    } else if (f.pingPong > 0 && f.speed > 1e-9) {
      const w = 2 * Math.PI * (0.7 + f.pingPong * 0.8);
      vel = addScaled(scale(f.baseDir, f.speed * Math.cos(w * f.age)), [0, 0, vel[2]], 0.15);
    } else if (f.spiral > 0 && speed > 1e-9) {
      const side = norm(cross(f.baseDir, [0, 0, 1]), [0, 1, 0]);
      const up = norm(cross(side, f.baseDir), [0, 0, 1]);
      const w = 2 * Math.PI * (1.2 + f.spiral);
      const rad = f.spiral * (2.5 + f.age * 3.0);
      const swirl = addScaled(scale(side, Math.cos(w * f.age) * rad), up, Math.sin(w * f.age) * rad);
      vel = addScaled(scale(f.baseDir, f.speed), swirl, 1);
    } else if (f.wave > 0 && speed > 1e-9) {
      const base = sub(vel, f.lateral);
      const side = norm(cross(base, [0, 0, 1]), [0, 1, 0]);
      const w = 2 * Math.PI * 2;
      f.lateral = scale(side, f.wave * w * Math.cos(w * f.age));
      vel = addScaled(base, f.lateral, 1);
    }
    p.rb.setLinvel({ x: vel[0], y: vel[1], z: vel[2] }, true);
    if (Math.hypot(...vel) > 1e-9) f.lastForward = norm(vel);
    return { locus: { pos, vel, forward: f.lastForward, normal: f.normal, home: f.home }, contacts, stopped: false };
  }

  releaseCarrier(h: CarrierHandle): void {
    this.flights.delete(h);
    this.world.release(h);
  }

  applyModifier(m: ModifierApplication<SpatialLocus>): ModifierResult | null {
    if (m.concept !== P('gravity')) return null;
    const r = resolveSpatialRegion(m.locus, m.scope, [], 0, 0, 3);
    const handle = this.world.addZone(r, 1 + m.value);
    return { handle, costScale: spatialCostScale(r, 3) };
  }

  moveModifier(h: ModifierHandle, locus: SpatialLocus): void {
    this.world.moveZone(h, locus.pos);
  }

  revokeModifier(h: ModifierHandle): void {
    this.world.removeZone(h);
  }

  mergeLoci(entries: ReadonlyArray<{ locus: SpatialLocus; weight: number }>): SpatialLocus {
    return mergeSpatialLoci(entries);
  }

  evolveLocus(locus: SpatialLocus, aspects: readonly ResolvedAspect[], elapsed: number): SpatialLocus {
    return evolveSpatialLocus(locus, aspects, elapsed, 3);
  }
}
