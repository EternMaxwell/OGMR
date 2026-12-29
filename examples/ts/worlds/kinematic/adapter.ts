/**
 * OGMR v1.0.0 Spatial World Driver for the 3D Kinematic Point-Mass World (`worlds/kinematic/adapter.ts`).
 *
 * Grounds 3D kinetic impulses (`kinetic`, `electricity`), thermal/structural shockwaves
 * (`heat`, `lava`, `cohesion`, `acid`), cryogenic braking (`frost`), mass creation (`solid`,
 * `granular`, `creature`, `shield`), teleport displacement, and reversible 3D gravity / drag
 * modulation fields on `KinematicWorld`.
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
import type { KinematicWorld, Point } from './world.ts';

const KINEMATIC_NATIVE_MEASURES: ReadonlySet<string> = new Set([
  'mana',
  'kinetic',
  'electricity',
  'solid',
  'granular',
  'cohesion',
  'heat',
  'frost',
  'teleport',
]);

const UP: Vec3 = [0, 0, 1];
const KINETIC_J_SCALE = 32;
const MAX_POINTS = 64;

interface GravityField {
  region: SpatialRegion;
  value: number;
}

interface DragField {
  region: SpatialRegion;
  strength: number;
}

export function createKinematicDriver(world: KinematicWorld): SpatialWorldDriver {
  const gravityFields = new Map<number, GravityField>();
  const dragFields = new Map<number, DragField>();
  let nextFieldId = 1;

  world.gravityAt = (p: Point): number => {
    let s = 1;
    for (const f of gravityFields.values()) {
      if (shapeDistance(f.region, p.pos, p.r) >= 0) {
        s += f.value;
      }
    }
    return s;
  };

  const locusOf = (p: Point, forward: Vec3): SpatialLocusData => ({
    kind: 'spatial',
    pos: [p.pos[0], p.pos[1], p.pos[2]],
    forward,
    normal: UP,
    entityId: String(p.id),
  });

  const inRegion = (
    region: SpatialRegion,
    falloff: number,
  ): Array<{ p: Point; w: number }> =>
    world.points.flatMap((p) => {
      const dd = shapeDistance(region, p.pos, p.r);
      return dd < 0
        ? []
        : [{ p, w: Math.max(falloffWeight(Math.min(dd, region.radius), region.radius, falloff), 1e-3) }];
    });

  const probe = (
    from: Vec3,
    to: Vec3,
    radius: number,
    _sourceId?: string,
    ignore: readonly string[] = [],
  ): Hit | null => {
    let best: Hit | null = null;
    const d: Vec3 = [to[0] - from[0], to[1] - from[1], to[2] - from[2]];
    if (from[2] - radius >= 0 && to[2] - radius < 0) {
      const t = (from[2] - radius) / (from[2] - to[2]);
      best = {
        point: [from[0] + d[0] * t, from[1] + d[1] * t, from[2] + d[2] * t],
        normal: [0, 0, 1],
        t,
        kind: 'surface',
      };
    }
    for (const p of world.points) {
      const pid = String(p.id);
      if (ignore.includes(pid)) continue;
      const f: Vec3 = [from[0] - p.pos[0], from[1] - p.pos[1], from[2] - p.pos[2]];
      const R = p.r + radius;
      const A = d[0] ** 2 + d[1] ** 2 + d[2] ** 2;
      const B = 2 * (f[0] * d[0] + f[1] * d[1] + f[2] * d[2]);
      const C = f[0] ** 2 + f[1] ** 2 + f[2] ** 2 - R * R;
      if (C <= 0) {
        const l = Math.hypot(f[0], f[1], f[2]) || 1;
        best = { point: [...from], normal: [f[0] / l, f[1] / l, f[2] / l], t: 0, kind: 'body', id: pid };
        continue;
      }
      const disc = B * B - 4 * A * C;
      if (A < 1e-12 || disc < 0) continue;
      const t = (-B - Math.sqrt(disc)) / (2 * A);
      if (t < 0 || t > 1 || (best && best.t <= t)) continue;
      const q: Vec3 = [f[0] + d[0] * t, f[1] + d[1] * t, f[2] + d[2] * t];
      best = {
        point: [from[0] + d[0] * t, from[1] + d[1] * t, from[2] + d[2] * t],
        normal: [q[0] / R, q[1] / R, q[2] / R],
        t,
        kind: 'body',
        id: pid,
      };
    }
    return best;
  };

  const locate = (
    center: Vec3,
    radius: number,
    ignore: readonly string[] = [],
  ): Vec3 | null => {
    let best: { d: number; p: Vec3 } | null = null;
    for (const p of world.points) {
      const pid = String(p.id);
      if (ignore.includes(pid)) continue;
      const d = Math.hypot(p.pos[0] - center[0], p.pos[1] - center[1], p.pos[2] - center[2]);
      if (d <= radius + p.r && (!best || d < best.d)) {
        best = { d, p: [p.pos[0], p.pos[1], p.pos[2]] };
      }
    }
    return best?.p ?? null;
  };

  const applyImpulseToPoints = (
    ts: ReadonlyArray<{ p: Point; w: number }>,
    amount: number,
    scaleJ: number,
    signed: number,
    region: SpatialRegion,
    locus: SpatialLocusData,
    dirMode: number,
  ): { absorbed: number; hits: SpatialLocusData[] } => {
    const shares = distribute(amount, ts.map((t) => t.w));
    const hits: SpatialLocusData[] = [];
    ts.forEach(({ p }, i) => {
      const dir = resolveImpulseDir(region, p.pos, dirMode, UP);
      const energy = shares[i]! * scaleJ;
      const along = p.vel[0] * dir[0] + p.vel[1] * dir[1] + p.vel[2] * dir[2];
      const q = along * Math.abs(along) + (signed * 2 * energy) / p.m;
      const dv = Math.sign(q) * Math.sqrt(Math.abs(q)) - along;
      p.vel[0] += dir[0] * dv;
      p.vel[1] += dir[1] * dv;
      p.vel[2] += dir[2] * dv;
      hits.push(locusOf(p, locus.forward));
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

    // Spawn point mass (`solid`, `granular`, `shield`, `creature`)
    if (
      (measure === 'solid' ||
        measure === 'granular' ||
        measure === 'shield' ||
        measure === 'creature') &&
      signed > 0
    ) {
      if (amount < 15 || world.points.length >= MAX_POINTS) return { absorbed: 0 };
      const mass = clamp(amount * 0.8, 15, 80);
      const r = clamp(0.22 + mass * 0.003, 0.25, 0.5);
      const pt = world.add([region.center[0], region.center[1], Math.max(r, region.center[2])], mass, r);
      if (measure === 'creature') {
        pt.vel[0] = locus.forward[0] * 4;
        pt.vel[1] = locus.forward[1] * 4;
        pt.vel[2] = 2.5;
      }
      return { absorbed: amount, hits: [locusOf(pt, locus.forward)] };
    }

    const ts = inRegion(region, region.falloff);
    if (ts.length === 0) return { absorbed: 0 };

    if (measure === 'kinetic' || measure === 'electricity') {
      return applyImpulseToPoints(ts, amount, KINETIC_J_SCALE, signed, region, locus, dirMode);
    }

    if (
      measure === 'heat' ||
      measure === 'lava' ||
      measure === 'cohesion' ||
      measure === 'acid' ||
      measure === 'radiance' ||
      measure === 'mana'
    ) {
      // Thermal / explosive / arcane pressure wave
      const mult = measure === 'lava' || measure === 'cohesion' ? KINETIC_J_SCALE * 0.75 : KINETIC_J_SCALE * 0.55;
      return applyImpulseToPoints(ts, amount, mult, signed < 0 ? 1 : signed, region, locus, dirMode);
    }

    if (measure === 'frost' || measure === 'slime') {
      const hits: SpatialLocusData[] = [];
      const factor = clamp(1 - Math.min(0.85, amount * 0.015), 0.15, 1);
      for (const { p } of ts) {
        p.vel[0] *= factor;
        p.vel[1] *= factor;
        p.vel[2] *= factor;
        hits.push(locusOf(p, locus.forward));
      }
      return { absorbed: amount, hits };
    }

    if (measure === 'liquid' || measure === 'oil' || measure === 'blood' || measure === 'alcohol') {
      return applyImpulseToPoints(ts, amount, KINETIC_J_SCALE * 0.3, 1, region, locus, dirMode);
    }

    if (measure === 'teleport' || measure === 'transmute') {
      const hits: SpatialLocusData[] = [];
      for (const { p } of ts) {
        p.pos[0] += locus.forward[0] * 3.0;
        p.pos[1] += locus.forward[1] * 3.0;
        p.pos[2] = Math.max(p.r, p.pos[2] + 1.5);
        hits.push(locusOf(p, locus.forward));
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
    const id = nextFieldId++;
    if (k === MOD_KIND.GRAVITY) {
      gravityFields.set(id, { region: { ...region, center: [...region.center] }, value: strength });
      return { handle: id, costScale: spatialCostScale(region, 3) };
    }
    if (k === MOD_KIND.FRICTION || k === MOD_KIND.HASTE || k === MOD_KIND.SHIELD) {
      dragFields.set(id, {
        region: { ...region, center: [...region.center] },
        strength: k === MOD_KIND.SHIELD ? 1.8 : k === MOD_KIND.HASTE ? -strength : Math.abs(strength),
      });
      return { handle: id, costScale: spatialCostScale(region, 3) };
    }
    return null;
  };

  const moveModulate: NonNullable<SpatialWorldDriver['moveModulate']> = (handle, locus) => {
    const gf = gravityFields.get(handle);
    if (gf) gf.region = { ...gf.region, center: [...locus.pos] };
    const df = dragFields.get(handle);
    if (df) df.region = { ...df.region, center: [...locus.pos] };
  };

  const revokeModulate: SpatialWorldDriver['revokeModulate'] = (handle) => {
    gravityFields.delete(handle);
    dragFields.delete(handle);
  };

  const senseCondition: SpatialWorldDriver['senseCondition'] = (
    kind,
    radius,
    threshold,
    locus,
  ) => {
    const k = Math.round(kind);
    const hits: SpatialLocusData[] = [];
    let intensity = 0;
    for (const p of world.points) {
      const d = Math.hypot(
        p.pos[0] - locus.pos[0],
        p.pos[1] - locus.pos[1],
        p.pos[2] - locus.pos[2],
      );
      if (d > radius + p.r) continue;
      const score =
        k === SENSOR_KIND.PROXIMITY
          ? 1
          : 0.5 * p.m * (p.vel[0] ** 2 + p.vel[1] ** 2 + p.vel[2] ** 2);
      if (score > 0) {
        intensity += score;
        hits.push(locusOf(p, locus.forward));
      }
    }
    const effThresh = k === SENSOR_KIND.PROXIMITY ? Math.min(threshold, 1) : Math.max(1, threshold);
    return { triggered: intensity >= effThresh, intensity, hits };
  };

  const step = (dt: number): void => {
    if (dt > 0 && dragFields.size > 0) {
      for (const f of dragFields.values()) {
        for (const p of world.points) {
          if (shapeDistance(f.region, p.pos, p.r) >= 0) {
            const damp = clamp(Math.exp(-f.strength * 2.5 * dt), 0.2, 1.5);
            p.vel[0] *= damp;
            p.vel[1] *= damp;
            p.vel[2] *= damp;
          }
        }
      }
    }
    world.step(dt);
  };

  return {
    name: 'kinematic3d',
    dims: 3,
    gravity: [0, 0, -world.g],
    up: UP,
    nativeMeasures: KINEMATIC_NATIVE_MEASURES,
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
