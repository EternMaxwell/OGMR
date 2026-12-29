/**
 * OGMR v1.0.0 Spatial World Driver for the Rapier 3D WASM Physics World (`worlds/rapier/adapter.ts`).
 *
 * Uses REAL `RapierWorld` rigid-body projectiles (`spawnNativeProjectile` / `stepNativeProjectiles`
 * / `getNativeProjectileState` / `removeNativeProjectile`) with Rapier collision events, CCD
 * shape sweeps, and all 7 `PATH_MODE` flight patterns, alongside Rapier impulses, crate shattering,
 * crate/ball spawning, and reversible Rapier 3D gravity zones.
 */
import RAPIER from '@dimforge/rapier3d-compat';
import { MOD_KIND, PATH_MODE, SENSOR_KIND } from '../../presets/lexicon.ts';
import type { SpatialLocusData } from '../../kits/locus.ts';
import { turnToward } from '../../kits/physical-carriers.ts';
import { shapeDistance } from '../../kits/physical-shapes.ts';
import {
  distribute,
  falloffWeight,
  spatialCostScale,
  type Hit,
  type SpatialRegion,
} from '../../kits/spatial.ts';
import { clamp, Rng } from '../../kits/util.ts';
import {
  addScaled,
  cross,
  len,
  norm,
  perpendicular,
  rejectFrom,
  rotate,
  scale,
  sub,
  type Vec3,
} from '../../kits/vec.ts';
import {
  ALL_SPATIAL_CONCEPTS,
  resolveImpulseDir,
  type NativeProjectileContact,
  type NativeProjectileOptions,
  type NativeProjectileState,
  type SpatialWorldDriver,
} from '../spatial-adapter.ts';
import { INTEGRITY_PER_M3, type Body, type RapierWorld } from './world.ts';

const RAPIER_NATIVE_MEASURES: ReadonlySet<string> = new Set([
  'mana',
  'kinetic',
  'cohesion',
  'heat',
  'frost',
  'electricity',
  'solid',
  'granular',
  'acid',
  'lava',
  'healing',
  'shield',
  'creature',
]);

const UP: Vec3 = [0, 0, 1];
const IDENTITY = { x: 0, y: 0, z: 0, w: 1 };
const KINETIC_J_SCALE = 48;
const DAMAGE_J_SCALE = 40;
const MAX_LIVE_BODIES = 110;

interface NativeFlight {
  pierceLeft: number;
  bounceLeft: number;
  homing: number;
  pathMode: number;
  age: number;
  origin: Vec3;
  baseDir: Vec3;
  speed: number;
  home: Vec3;
  normal: Vec3;
  lastForward: Vec3;
  ignore: string[];
  stopped: boolean;
  rng: Rng;
}

interface DampZone {
  region: SpatialRegion;
  strength: number;
}

export function createRapierDriver(world: RapierWorld): SpatialWorldDriver {
  const flights = new Map<number, NativeFlight>();
  const dampZones = new Map<number, DampZone>();
  const gravityZoneIds = new Set<number>();
  let nextAuxZoneId = 100_000;

  const locusAt = (pos: Vec3, id: number, forward: Vec3): SpatialLocusData => ({
    kind: 'spatial',
    pos: [pos[0], pos[1], pos[2]],
    forward,
    normal: UP,
    entityId: String(id),
  });

  const locusOf = (b: Body, forward: Vec3): SpatialLocusData =>
    locusAt(world.pos(b), b.id, forward);

  const inRegion = (
    region: SpatialRegion,
    falloff: number,
    boxesOnly = false,
  ): Array<{ b: Body; p: Vec3; w: number }> =>
    world.live().flatMap((b) => {
      if (boxesOnly && b.shape !== 'box') return [];
      const p = world.pos(b);
      const d = shapeDistance(region, p, b.size);
      return d < 0
        ? []
        : [{ b, p, w: Math.max(falloffWeight(Math.min(d, region.radius), region.radius, falloff), 1e-3) }];
    });

  const probe = (
    from: Vec3,
    to: Vec3,
    radius: number,
    sourceId?: string,
    ignore: readonly string[] = [],
  ): Hit | null => {
    const d: Vec3 = [to[0] - from[0], to[1] - from[1], to[2] - from[2]];
    if (len(d) < 1e-12) return null;
    world.syncQueries();
    const hit = world.engine.castShape(
      { x: from[0], y: from[1], z: from[2] },
      IDENTITY,
      { x: d[0], y: d[1], z: d[2] },
      new RAPIER.Ball(Math.max(0.02, radius)),
      0,
      1,
      true,
      undefined,
      undefined,
      undefined,
      undefined,
      (collider) => {
        if (world.isProjectile(collider)) return false;
        const body = world.bodyOf(collider);
        if (!body) return true; // ground plane
        const bid = String(body.id);
        return bid !== sourceId && !ignore.includes(bid);
      },
    );
    if (!hit) return null;
    const body = world.bodyOf(hit.collider);
    return {
      point: [hit.witness1.x, hit.witness1.y, hit.witness1.z],
      normal: [hit.normal1.x, hit.normal1.y, hit.normal1.z],
      t: hit.time_of_impact,
      ...(body ? { kind: 'body' as const, id: String(body.id) } : { kind: 'surface' as const }),
    };
  };

  const locate = (
    center: Vec3,
    radius: number,
    ignore: readonly string[] = [],
  ): Vec3 | null => {
    let best: { d: number; p: Vec3 } | null = null;
    for (const b of world.live()) {
      const bid = String(b.id);
      if (ignore.includes(bid)) continue;
      const p = world.pos(b);
      const d = Math.hypot(p[0] - center[0], p[1] - center[1], p[2] - center[2]);
      if (d <= radius + b.size && (!best || d < best.d)) {
        best = { d, p };
      }
    }
    return best?.p ?? null;
  };

  const applyImpulse = (
    ts: ReadonlyArray<{ b: Body; p: Vec3; w: number }>,
    amount: number,
    scaleJ: number,
    signed: number,
    region: SpatialRegion,
    locus: SpatialLocusData,
    dirMode: number,
  ): { absorbed: number; hits: SpatialLocusData[] } => {
    const shares = distribute(amount, ts.map((t) => t.w));
    const hits: SpatialLocusData[] = [];
    ts.forEach(({ b, p }, i) => {
      if (!b.alive) return;
      const dir = resolveImpulseDir(region, p, dirMode, UP);
      const m = b.rb.mass();
      const v = world.vel(b);
      const along = v[0] * dir[0] + v[1] * dir[1] + v[2] * dir[2];
      const q = along * Math.abs(along) + (signed * 2 * shares[i]! * scaleJ) / Math.max(0.1, m);
      const j = m * (Math.sign(q) * Math.sqrt(Math.abs(q)) - along);
      b.rb.applyImpulse({ x: dir[0] * j, y: dir[1] * j, z: dir[2] * j }, true);
      hits.push(locusAt(p, b.id, locus.forward));
    });
    return { absorbed: amount, hits };
  };

  const deliverMeasure: SpatialWorldDriver['deliverMeasure'] = (
    measure,
    amount,
    sign,
    region,
    locus,
    dirMode,
  ) => {
    if (!(amount > 0)) return { absorbed: 0 };
    const signed = sign < 0 ? -1 : 1;

    // Spawn real Rapier crate or ball
    if (
      (measure === 'solid' ||
        measure === 'granular' ||
        measure === 'shield' ||
        measure === 'creature') &&
      signed > 0
    ) {
      if (amount < 15 || world.live().length >= MAX_LIVE_BODIES) return { absorbed: 0 };
      const z = Math.max(0.35, region.center[2]);
      const spawnPos: Vec3 = [region.center[0], region.center[1], z];
      const spawned =
        measure === 'creature'
          ? world.addBall(spawnPos, 0.28)
          : world.addBox(spawnPos, 0.24);
      if (measure === 'creature') {
        spawned.rb.setLinvel(
          { x: locus.forward[0] * 5, y: locus.forward[1] * 5, z: 2.5 },
          true,
        );
      }
      return { absorbed: amount, hits: [locusAt(spawnPos, spawned.id, locus.forward)] };
    }

    if (measure === 'kinetic' || measure === 'electricity') {
      const ts = inRegion(region, region.falloff);
      if (ts.length === 0) return { absorbed: 0 };
      const res = applyImpulse(ts, amount, KINETIC_J_SCALE, signed, region, locus, dirMode);
      if (measure === 'electricity') {
        const boxes = ts.filter((t) => t.b.alive && t.b.shape === 'box');
        const dmgShares = distribute(amount * 0.4, boxes.map((t) => t.w));
        boxes.forEach(({ b }, i) => {
          if (b.alive) world.damage(b, dmgShares[i]! * DAMAGE_J_SCALE);
        });
      }
      return res;
    }

    if (measure === 'cohesion' || measure === 'healing' || measure === 'vitality') {
      const boxes = inRegion(region, region.falloff, true);
      if (boxes.length === 0) return { absorbed: 0 };
      const repairing =
        measure === 'healing' || measure === 'vitality' || (measure === 'cohesion' && signed > 0);
      const shares = distribute(amount, boxes.map((t) => t.w));
      const hits: SpatialLocusData[] = [];
      let absorbed = 0;
      boxes.forEach(({ b, p }, i) => {
        if (!b.alive) return;
        const s = shares[i]!;
        if (repairing) {
          const full = INTEGRITY_PER_M3 * (2 * b.size) ** 3;
          const room = Math.max(0, full - b.integrity);
          const mend = Math.min(room, s * DAMAGE_J_SCALE);
          b.integrity += mend;
          absorbed += mend / DAMAGE_J_SCALE;
        } else {
          world.damage(b, s * DAMAGE_J_SCALE);
          absorbed += s;
        }
        hits.push(b.alive ? locusOf(b, locus.forward) : locusAt(p, b.id, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (
      measure === 'heat' ||
      measure === 'lava' ||
      measure === 'acid' ||
      measure === 'poison' ||
      measure === 'curse' ||
      measure === 'corruption' ||
      measure === 'radiance' ||
      measure === 'mana'
    ) {
      const ts = inRegion(region, region.falloff);
      if (ts.length === 0) return { absorbed: 0 };
      const shares = distribute(amount, ts.map((t) => t.w));
      const hits: SpatialLocusData[] = [];
      const dmgMult =
        measure === 'acid' || measure === 'lava'
          ? DAMAGE_J_SCALE * 1.15
          : measure === 'heat'
            ? DAMAGE_J_SCALE * 0.85
            : DAMAGE_J_SCALE * 0.55;
      ts.forEach(({ b, p }, i) => {
        if (!b.alive) return;
        const s = shares[i]!;
        if (b.shape === 'box') {
          world.damage(b, s * dmgMult);
        }
        if (b.alive && (measure === 'heat' || measure === 'lava' || measure === 'mana')) {
          const dir = resolveImpulseDir(region, p, dirMode, UP);
          const m = b.rb.mass();
          const j = Math.sqrt(Math.max(0, 2 * s * KINETIC_J_SCALE * 0.35 * m));
          b.rb.applyImpulse({ x: dir[0] * j, y: dir[1] * j, z: Math.abs(dir[2]) * j + j * 0.25 }, true);
        }
        hits.push(b.alive ? locusOf(b, locus.forward) : locusAt(p, b.id, locus.forward));
      });
      return { absorbed: amount, hits };
    }

    if (measure === 'frost' || measure === 'slime') {
      const ts = inRegion(region, region.falloff);
      if (ts.length === 0) return { absorbed: 0 };
      const hits: SpatialLocusData[] = [];
      for (const { b, p } of ts) {
        if (!b.alive) continue;
        const v = b.rb.linvel();
        b.rb.setLinvel({ x: v.x * 0.4, y: v.y * 0.4, z: v.z * 0.4 }, true);
        hits.push(locusAt(p, b.id, locus.forward));
      }
      return { absorbed: amount, hits };
    }

    if (measure === 'liquid' || measure === 'oil' || measure === 'blood' || measure === 'alcohol') {
      const ts = inRegion(region, region.falloff);
      if (ts.length === 0) return { absorbed: 0 };
      return applyImpulse(ts, amount, KINETIC_J_SCALE * 0.25, 1, region, locus, dirMode);
    }

    if (measure === 'teleport' || measure === 'transmute') {
      const ts = inRegion(region, region.falloff);
      if (ts.length === 0) return { absorbed: 0 };
      const hits: SpatialLocusData[] = [];
      for (const { b, p } of ts) {
        if (!b.alive) continue;
        const dest: Vec3 = [
          p[0] + locus.forward[0] * 2.5,
          p[1] + locus.forward[1] * 2.5,
          Math.max(b.size + 0.2, p[2] + 1.5),
        ];
        b.rb.setTranslation({ x: dest[0], y: dest[1], z: dest[2] }, true);
        hits.push(locusAt(dest, b.id, locus.forward));
      }
      return { absorbed: amount, hits };
    }

    return { absorbed: 0 };
  };

  const applyModulate: SpatialWorldDriver['applyModulate'] = (
    kind,
    _measure,
    strength,
    region,
  ) => {
    const k = Math.round(kind);
    if (k === MOD_KIND.GRAVITY) {
      const handle = world.addZone({ ...region, center: [...region.center] }, 1 + strength);
      gravityZoneIds.add(handle);
      return { handle, costScale: spatialCostScale(region, 3) };
    }
    if (k === MOD_KIND.FRICTION || k === MOD_KIND.HASTE || k === MOD_KIND.SHIELD) {
      const handle = nextAuxZoneId++;
      dampZones.set(handle, {
        region: { ...region, center: [...region.center] },
        strength: k === MOD_KIND.SHIELD ? 2.0 : k === MOD_KIND.HASTE ? -strength : Math.abs(strength),
      });
      return { handle, costScale: spatialCostScale(region, 3) };
    }
    return null;
  };

  const moveModulate: NonNullable<SpatialWorldDriver['moveModulate']> = (handle, locus) => {
    if (gravityZoneIds.has(handle)) {
      world.moveZone(handle, locus.pos);
    }
    const dz = dampZones.get(handle);
    if (dz) dz.region = { ...dz.region, center: [...locus.pos] };
  };

  const revokeModulate: SpatialWorldDriver['revokeModulate'] = (handle) => {
    if (gravityZoneIds.delete(handle)) {
      world.removeZone(handle);
    }
    dampZones.delete(handle);
  };

  const senseCondition: SpatialWorldDriver['senseCondition'] = (
    kind,
    radius,
    threshold,
    locus,
  ) => {
    const k = Math.round(kind);
    const live = world.live();
    const candidates: Body[] = [];
    if (locus.entityId !== undefined) {
      const exact = live.find((b) => String(b.id) === locus.entityId);
      if (exact) candidates.push(exact);
    }
    if (candidates.length === 0) {
      for (const b of live) {
        const p = world.pos(b);
        if (Math.hypot(p[0] - locus.pos[0], p[1] - locus.pos[1], p[2] - locus.pos[2]) <= radius + b.size) {
          candidates.push(b);
        }
      }
    }

    let intensity = 0;
    const hits: SpatialLocusData[] = [];
    for (const b of candidates) {
      if (!b.alive) continue;
      let score = 0;
      if (k === SENSOR_KIND.PROXIMITY) score = 1;
      else if (k === SENSOR_KIND.LOW_HP && b.shape === 'box') {
        const full = INTEGRITY_PER_M3 * (2 * b.size) ** 3;
        score = b.integrity < full * 0.65 ? 100 : 0;
      } else {
        const v = world.vel(b);
        score = 0.5 * b.rb.mass() * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2);
      }
      if (score > 0) {
        intensity += score;
        hits.push(locusOf(b, locus.forward));
      }
    }
    const effThresh = k === SENSOR_KIND.PROXIMITY ? Math.min(threshold, 1) : Math.max(1, threshold);
    return { triggered: intensity >= effThresh, intensity, hits };
  };

  // ---- Native Rapier 3D Rigid-Body Projectile Hooks ----

  const spawnNativeProjectile = (opts: NativeProjectileOptions): number => {
    const p = world.launch(
      opts.pos,
      opts.vel,
      Math.max(0.04, opts.radius),
      opts.gravityScale,
      opts.restitution,
      opts.damping,
    );
    flights.set(p.id, {
      pierceLeft: opts.pierce,
      bounceLeft: opts.bounce,
      homing: opts.homing,
      pathMode: opts.pathMode,
      age: 0,
      origin: [...opts.pos],
      baseDir: norm(opts.forward, [1, 0, 0]),
      speed: Math.max(1, len(opts.vel)),
      home: [...opts.home],
      normal: norm(opts.normal, UP),
      lastForward: norm(opts.forward, [1, 0, 0]),
      ignore: [...(opts.ignore ?? [])],
      stopped: false,
      rng: new Rng((p.id * 0x9e3779b1) >>> 0),
    });
    return p.id;
  };

  const stepNativeProjectiles = (dt: number): void => {
    if (!(dt > 0)) return;
    for (const [id, f] of flights) {
      if (f.stopped) continue;
      const p = world.projectiles.get(id);
      if (!p) continue;
      const t = p.rb.translation();
      const pos: Vec3 = [t.x, t.y, t.z];
      const lv = p.rb.linvel();
      let vel: Vec3 = [lv.x, lv.y, lv.z];
      f.age += dt;

      if (f.homing > 0) {
        const target = locate(pos, 15, f.ignore);
        if (target) {
          const cur = norm(vel, f.lastForward);
          const level = norm(rejectFrom(UP, cur), perpendicular(cur));
          vel = turnToward(vel, pos, target, f.homing, dt, level);
        }
      }

      if (f.pathMode === PATH_MODE.BOOMERANG) {
        const cur = norm(vel, f.lastForward);
        const level = norm(rejectFrom(UP, cur), perpendicular(cur));
        vel = turnToward(vel, pos, f.home, 4.0, dt, level);
      } else if (f.pathMode === PATH_MODE.SPIRAL) {
        const side = norm(cross(f.baseDir, UP), [0, 1, 0]);
        const upAxis = norm(cross(side, f.baseDir), UP);
        const w = 2 * Math.PI * 2.0;
        const amp = Math.max(2.0, f.speed * 0.3);
        const swirl = addScaled(scale(side, Math.cos(w * f.age) * amp), upAxis, Math.sin(w * f.age) * amp);
        vel = addScaled(scale(f.baseDir, f.speed), swirl, 1);
      } else if (f.pathMode === PATH_MODE.ORBIT) {
        const orbitR = Math.max(1.8, Math.min(4.0, f.speed * 0.14));
        const r = sub(pos, f.origin);
        const out = norm([r[0], r[1], 0], [1, 0, 0]);
        const tangent: Vec3 = [-out[1], out[0], 0];
        const pull = (orbitR - Math.hypot(r[0], r[1])) * 4.5;
        vel = [
          tangent[0] * Math.max(4, f.speed * 0.65) + out[0] * pull,
          tangent[1] * Math.max(4, f.speed * 0.65) + out[1] * pull,
          vel[2] * 0.5,
        ];
      } else if (f.pathMode === PATH_MODE.PING_PONG) {
        const w = 2 * Math.PI * 1.15;
        vel = [f.baseDir[0] * f.speed * Math.cos(w * f.age), f.baseDir[1] * f.speed * Math.cos(w * f.age), vel[2] * 0.2];
      } else if (f.pathMode === PATH_MODE.CHAOTIC && len(vel) > 1e-6) {
        vel = rotate(vel, UP, (f.rng.next() * 2 - 1) * 7.0 * dt);
      }

      p.rb.setLinvel({ x: vel[0], y: vel[1], z: vel[2] }, true);
      if (len(vel) > 1e-9) f.lastForward = norm(vel, f.lastForward);
    }
  };

  const getNativeProjectileState = (handle: number): NativeProjectileState | null => {
    const p = world.projectiles.get(handle);
    const f = flights.get(handle);
    if (!p || !f) return null;
    const t = p.rb.translation();
    const pos: Vec3 = [t.x, t.y, t.z];
    const lv = p.rb.linvel();
    const vel: Vec3 = [lv.x, lv.y, lv.z];
    if (len(vel) > 1e-9) f.lastForward = norm(vel, f.lastForward);

    const contacts: NativeProjectileContact[] = [];
    for (const c of p.contacts.splice(0)) {
      const entityId = c.id !== undefined ? String(c.id) : undefined;
      contacts.push({
        point: [...c.point],
        normal: [...c.normal],
        kind: c.kind === 'body' ? 'body' : 'surface',
        ...(entityId !== undefined ? { entityId } : {}),
      });
      if (c.kind === 'body' && f.pierceLeft >= 1) {
        f.pierceLeft--;
        if (entityId !== undefined) f.ignore.push(entityId);
      } else if (c.kind !== 'body' && f.bounceLeft >= 1) {
        f.bounceLeft--;
      } else {
        f.stopped = true;
        break;
      }
    }

    return {
      pos,
      vel: f.stopped ? [0, 0, 0] : vel,
      forward: f.lastForward,
      normal: f.normal,
      contacts,
      stopped: f.stopped,
    };
  };

  const removeNativeProjectile = (handle: number): void => {
    flights.delete(handle);
    world.release(handle);
  };

  const step = (dt: number): void => {
    if (dt > 0 && dampZones.size > 0) {
      for (const z of dampZones.values()) {
        for (const b of world.live()) {
          if (!b.alive) continue;
          if (shapeDistance(z.region, world.pos(b), b.size) >= 0) {
            const v = b.rb.linvel();
            const damp = clamp(Math.exp(-z.strength * 2.5 * dt), 0.25, 1.4);
            b.rb.setLinvel({ x: v.x * damp, y: v.y * damp, z: v.z * damp }, true);
          }
        }
      }
    }
    world.step(dt);
  };

  return {
    name: 'rapier3d',
    dims: 3,
    gravity: [0, 0, -world.g],
    up: UP,
    nativeMeasures: RAPIER_NATIVE_MEASURES,
    nativeConcepts: ALL_SPATIAL_CONCEPTS,
    step,
    probe,
    locate,
    deliverMeasure,
    applyModulate,
    moveModulate,
    revokeModulate,
    senseCondition,
    spawnNativeProjectile,
    stepNativeProjectiles,
    getNativeProjectileState,
    removeNativeProjectile,
  };
}
