/**
 * OGMR v1.0.0 Spatial World Driver for the 2D Side-View Rigid-Body World (`worlds/rigid2d/adapter.ts`).
 *
 * Grounds kinetic impulses, structural fracture & repair (`cohesion`, `acid`, `electricity`),
 * thermal heating & cooling (`heat`, `lava`, `frost`), rigid body creation (`solid`, `granular`,
 * `shield`, `creature`), splash drag (`liquid`, `oil`, `slime`), and real reversible `GravityZone`
 * / damping fields on `RigidWorld`.
 */
import { MOD_KIND, SENSOR_KIND } from '../../presets/lexicon.ts';
import type { SpatialLocusData } from '../../kits/locus.ts';
import { shapeDistance } from '../../kits/physical-shapes.ts';
import {
  distribute,
  falloffWeight,
  spatialCostScale,
  type Hit,
  type SpatialRegion,
} from '../../kits/spatial.ts';
import { clamp } from '../../kits/util.ts';
import type { Vec3 } from '../../kits/vec.ts';
import {
  ALL_SPATIAL_CONCEPTS,
  resolveImpulseDir,
  type SpatialWorldDriver,
} from '../spatial-adapter.ts';
import { SPECIFIC_HEAT, type Body, type RigidWorld } from './world.ts';

const RIGID_NATIVE_MEASURES: ReadonlySet<string> = new Set([
  'mana',
  'kinetic',
  'cohesion',
  'heat',
  'frost',
  'electricity',
  'solid',
  'granular',
  'liquid',
  'acid',
  'lava',
  'healing',
  'shield',
  'creature',
]);

const UP: Vec3 = [0, 1, 0];
const KINETIC_J_SCALE = 18;
const INTEGRITY_SCALE = 14;
const HEAT_J_SCALE = 28000;
const MAX_BODIES = 360;

interface DragZone {
  id: number;
  x: number;
  y: number;
  r: number;
  strength: number;
}

export function createRigidDriver(world: RigidWorld): SpatialWorldDriver {
  let nextZoneId = 1;
  const dragZones = new Map<number, DragZone>();
  const gravityZoneIds = new Set<number>();

  const posOf = (b: Body): Vec3 => [b.x, b.y, 0];
  const locusOf = (b: Body, forward: Vec3): SpatialLocusData => ({
    kind: 'spatial',
    pos: posOf(b),
    forward,
    normal: [0, 0, 1],
    entityId: String(b.id),
  });

  const targetsIn = (
    r: SpatialRegion,
    falloff: number,
  ): Array<{ b: Body; w: number }> =>
    world.live().flatMap((b) => {
      if (b.fixed) return [];
      const d = shapeDistance(r, posOf(b), b.r);
      return d < 0
        ? []
        : [{ b, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) }];
    });

  const probe = (
    from: Vec3,
    to: Vec3,
    radius: number,
    sourceId?: string,
    ignore: readonly string[] = [],
  ): Hit | null => {
    const dx = to[0] - from[0];
    const dy = to[1] - from[1];
    let best: Hit | null = null;
    const consider = (t: number, nx: number, ny: number, id?: string): void => {
      if (t < 0 || t > 1 || (best && best.t <= t)) return;
      best = {
        point: [from[0] + dx * t, from[1] + dy * t, 0],
        normal: [nx, ny, 0],
        t,
        ...(id === undefined ? { kind: 'surface' as const } : { kind: 'body' as const, id }),
      };
    };
    if (from[1] - radius >= 0 && to[1] - radius < 0) {
      consider((from[1] - radius) / (from[1] - to[1]), 0, 1);
    }
    if (from[0] + radius <= world.width && to[0] + radius > world.width) {
      consider((world.width - radius - from[0]) / dx, -1, 0);
    }
    if (from[0] - radius >= 0 && to[0] - radius < 0) {
      consider((from[0] - radius) / (from[0] - to[0]), 1, 0);
    }
    for (const b of world.live()) {
      const bid = String(b.id);
      if (bid === sourceId || ignore.includes(bid)) continue;
      const R = b.r + radius;
      const fx = from[0] - b.x;
      const fy = from[1] - b.y;
      const A = dx * dx + dy * dy;
      const B = 2 * (fx * dx + fy * dy);
      const C = fx * fx + fy * fy - R * R;
      if (C <= 0) {
        const l = Math.hypot(fx, fy) || 1;
        consider(0, fx / l, fy / l, bid);
        continue;
      }
      const disc = B * B - 4 * A * C;
      if (A < 1e-12 || disc < 0) continue;
      const t = (-B - Math.sqrt(disc)) / (2 * A);
      const px = fx + dx * t;
      const py = fy + dy * t;
      consider(t, px / R, py / R, bid);
    }
    return best;
  };

  const locate = (
    center: Vec3,
    radius: number,
    ignore: readonly string[] = [],
  ): Vec3 | null => {
    let best: { d: number; p: Vec3 } | null = null;
    for (const b of world.live()) {
      const bid = String(b.id);
      if (b.fixed || ignore.includes(bid)) continue;
      const d = Math.hypot(b.x - center[0], b.y - center[1]);
      if (d <= radius + b.r && (!best || d < best.d)) {
        best = { d, p: [b.x, b.y, 0] };
      }
    }
    return best?.p ?? null;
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

    // Spawn solid rigid body (`solid`, `granular`, `shield`, `creature`)
    if (
      (measure === 'solid' ||
        measure === 'granular' ||
        measure === 'shield' ||
        measure === 'creature') &&
      signed > 0
    ) {
      if (amount < 8 || world.bodies.length >= MAX_BODIES) return { absorbed: 0 };
      const mass = clamp(amount * 0.4, 4, 45);
      const rad = clamp(Math.sqrt(mass / (Math.PI * 120)), 0.16, 0.75);
      const x = clamp(region.center[0], rad + 0.1, world.width - rad - 0.1);
      const y = Math.max(rad + 0.05, region.center[1]);
      const spawned = world.addBody(x, y, rad, mass);
      if (measure === 'creature') {
        spawned.vx = locus.forward[0] * 4;
        spawned.vy = Math.max(1.5, locus.forward[1] * 4);
      }
      return { absorbed: amount, hits: [locusOf(spawned, locus.forward)] };
    }

    const ts = targetsIn(region, region.falloff);
    if (ts.length === 0) return { absorbed: 0 };
    const shares = distribute(amount, ts.map((t) => t.w));
    const hits: SpatialLocusData[] = [];
    let absorbed = 0;

    if (measure === 'kinetic' || measure === 'mana') {
      const mult = measure === 'kinetic' ? KINETIC_J_SCALE : KINETIC_J_SCALE * 0.45;
      ts.forEach(({ b }, i) => {
        const s = shares[i]!;
        const dv = Math.sqrt((2 * s * mult) / b.m);
        const dir = resolveImpulseDir(region, posOf(b), dirMode, UP);
        b.vx += dir[0] * dv * signed;
        b.vy += dir[1] * dv * signed;
        absorbed += s;
        hits.push(locusOf(b, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'cohesion' || measure === 'healing' || measure === 'vitality') {
      const repairing =
        measure === 'healing' || measure === 'vitality' || (measure === 'cohesion' && signed > 0);
      ts.forEach(({ b }, i) => {
        const s = shares[i]!;
        if (repairing) {
          const room = Math.max(0, b.maxIntegrity - b.integrity);
          const mend = Math.min(room, s * INTEGRITY_SCALE);
          b.integrity += mend;
          absorbed += mend / INTEGRITY_SCALE;
        } else {
          const dmg = s * INTEGRITY_SCALE;
          b.integrity -= dmg;
          absorbed += s;
        }
        hits.push(locusOf(b, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'heat' || measure === 'lava' || measure === 'radiance') {
      const scaleH = measure === 'lava' ? HEAT_J_SCALE * 1.4 : HEAT_J_SCALE;
      ts.forEach(({ b }, i) => {
        const s = shares[i]!;
        const dT = (signed * s * scaleH) / (b.m * SPECIFIC_HEAT);
        b.temp = clamp(b.temp + dT, -200, 1800);
        if (measure === 'lava' && signed > 0) {
          b.integrity -= s * INTEGRITY_SCALE * 0.4;
        }
        absorbed += s;
        hits.push(locusOf(b, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'frost') {
      ts.forEach(({ b }, i) => {
        const s = shares[i]!;
        b.temp = clamp(b.temp - signed * (s * HEAT_J_SCALE) / (b.m * SPECIFIC_HEAT), -200, 1800);
        b.vx *= 0.65;
        b.vy *= 0.65;
        absorbed += s;
        hits.push(locusOf(b, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (
      measure === 'electricity' ||
      measure === 'acid' ||
      measure === 'poison' ||
      measure === 'curse' ||
      measure === 'corruption'
    ) {
      ts.forEach(({ b }, i) => {
        const s = shares[i]!;
        b.integrity -= s * INTEGRITY_SCALE * 0.9;
        const dv = Math.sqrt((2 * s * KINETIC_J_SCALE * 0.5) / b.m);
        const dir = resolveImpulseDir(region, posOf(b), dirMode, UP);
        b.vx += dir[0] * dv;
        b.vy += dir[1] * dv;
        if (measure === 'electricity') {
          b.temp = clamp(b.temp + (s * HEAT_J_SCALE * 0.4) / (b.m * SPECIFIC_HEAT), -200, 1800);
        }
        absorbed += s;
        hits.push(locusOf(b, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (
      measure === 'liquid' ||
      measure === 'oil' ||
      measure === 'blood' ||
      measure === 'alcohol' ||
      measure === 'slime'
    ) {
      ts.forEach(({ b }, i) => {
        const s = shares[i]!;
        b.temp *= 0.72;
        const dv = Math.sqrt((2 * s * 4) / b.m);
        const dir = resolveImpulseDir(region, posOf(b), dirMode, UP);
        b.vx += dir[0] * dv;
        b.vy += dir[1] * dv;
        if (measure === 'slime') {
          b.vx *= 0.5;
          b.vy *= 0.5;
        }
        absorbed += s;
        hits.push(locusOf(b, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    if (measure === 'teleport' || measure === 'transmute') {
      ts.forEach(({ b }, i) => {
        const s = shares[i]!;
        if (measure === 'teleport') {
          b.x = clamp(b.x + locus.forward[0] * 3.0, b.r, world.width - b.r);
          b.y = Math.max(b.r, b.y + 1.5);
        } else {
          b.integrity = Math.min(b.maxIntegrity, b.integrity + s * 4);
          b.vy += 2.0;
        }
        absorbed += s;
        hits.push(locusOf(b, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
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
    const id = nextZoneId++;
    if (k === MOD_KIND.GRAVITY) {
      world.zones.push({
        id,
        x: region.center[0],
        y: region.center[1],
        r: region.radius,
        value: strength,
      });
      gravityZoneIds.add(id);
      return { handle: id, costScale: spatialCostScale(region, 2) };
    }
    if (k === MOD_KIND.FRICTION || k === MOD_KIND.HASTE || k === MOD_KIND.SHIELD) {
      dragZones.set(id, {
        id,
        x: region.center[0],
        y: region.center[1],
        r: region.radius,
        strength: k === MOD_KIND.SHIELD ? 1.5 : k === MOD_KIND.HASTE ? -strength : Math.abs(strength),
      });
      return { handle: id, costScale: spatialCostScale(region, 2) };
    }
    return null;
  };

  const moveModulate: NonNullable<SpatialWorldDriver['moveModulate']> = (handle, locus) => {
    if (gravityZoneIds.has(handle)) {
      const z = world.zones.find((item) => item.id === handle);
      if (z) {
        z.x = locus.pos[0];
        z.y = locus.pos[1];
      }
    }
    const dz = dragZones.get(handle);
    if (dz) {
      dz.x = locus.pos[0];
      dz.y = locus.pos[1];
    }
  };

  const revokeModulate: SpatialWorldDriver['revokeModulate'] = (handle) => {
    if (gravityZoneIds.delete(handle)) {
      const idx = world.zones.findIndex((z) => z.id === handle);
      if (idx >= 0) world.zones.splice(idx, 1);
    }
    dragZones.delete(handle);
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
        if (b.fixed) continue;
        if (Math.hypot(b.x - locus.pos[0], b.y - locus.pos[1]) <= radius + b.r) {
          candidates.push(b);
        }
      }
    }

    let intensity = 0;
    const hits: SpatialLocusData[] = [];
    for (const b of candidates) {
      let score = 0;
      if (k === SENSOR_KIND.PROXIMITY) score = 1;
      else if (k === SENSOR_KIND.BURNING) score = Math.max(0, b.temp);
      else if (k === SENSOR_KIND.FROZEN) score = Math.max(0, -b.temp);
      else if (k === SENSOR_KIND.LOW_HP) {
        score = b.integrity < b.maxIntegrity * 0.6 ? 100 : 0;
      } else {
        score = 0.5 * b.m * (b.vx * b.vx + b.vy * b.vy);
      }
      if (score > 0) {
        intensity += score;
        hits.push(locusOf(b, locus.forward));
      }
    }
    const effThresh = k === SENSOR_KIND.PROXIMITY ? Math.min(threshold, 1) : Math.max(1, threshold);
    return { triggered: intensity >= effThresh, intensity, hits };
  };

  const step = (dt: number): void => {
    if (dt > 0 && dragZones.size > 0) {
      for (const z of dragZones.values()) {
        for (const b of world.live()) {
          if (b.fixed) continue;
          if (Math.hypot(b.x - z.x, b.y - z.y) <= z.r + b.r) {
            const damp = Math.exp(-z.strength * 2.5 * dt);
            b.vx *= clamp(damp, 0.2, 1.5);
            b.vy *= clamp(damp, 0.2, 1.5);
          }
        }
      }
    }
    world.step(dt);
  };

  return {
    name: 'rigid2d',
    dims: 2,
    gravity: [0, -world.g, 0],
    up: UP,
    nativeMeasures: RIGID_NATIVE_MEASURES,
    nativeConcepts: ALL_SPATIAL_CONCEPTS,
    step,
    probe,
    locate,
    deliverMeasure,
    applyModulate,
    moveModulate,
    revokeModulate,
    senseCondition,
  };
}
