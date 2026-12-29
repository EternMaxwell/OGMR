/**
 * OGMR v1.0.0 Spatial World Driver for the 3D Voxel Sandbox (`worlds/voxel/adapter.ts`).
 *
 * Grounds thermal ignition & water boiling (`heat`, `lava`), cryogenic cooling & freezing
 * (`frost`), block breaking & mob damage (`cohesion`, `electricity`, `acid`, `poison`, `curse`),
 * kinetic mob impulses & block chipping (`kinetic`), block construction (`solid`/`shield` ->
 * STONE, `granular` -> DIRT, `liquid`/fluids -> flowing WATER), mob summoning (`creature`),
 * healing/repair (`healing`, `vitality`), transmutation, and reversible gravity/lift zones
 * on `VoxelWorld`.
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
import { AIR, DIRT, STONE, WATER, WOOD, type Mob, type VoxelWorld } from './world.ts';

const VOXEL_NATIVE_MEASURES: ReadonlySet<string> = new Set([
  'mana',
  'heat',
  'frost',
  'kinetic',
  'cohesion',
  'electricity',
  'solid',
  'liquid',
  'granular',
  'acid',
  'lava',
  'healing',
  'shield',
  'creature',
  'transmute',
]);

const UP: Vec3 = [0, 0, 1];
const HEAT_J_SCALE = 55;
const BREAK_J_SCALE = 50;
const KINETIC_J_SCALE = 35;
const PLACE_BLOCK_COST = 14;
const MAX_MOBS = 24;

interface LiftZone {
  mobs: Mob[];
  deltaLift: number;
}

function faceNormal(a: Vec3, b: Vec3): Vec3 {
  for (let k = 0; k < 3; k++) {
    if (Math.floor(a[k]!) !== Math.floor(b[k]!)) {
      const n: [number, number, number] = [0, 0, 0];
      n[k] = b[k]! > a[k]! ? -1 : 1;
      return n;
    }
  }
  const d: Vec3 = [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const l = Math.hypot(d[0], d[1], d[2]) || 1;
  return [d[0] / l, d[1] / l, d[2] / l];
}

export function createVoxelDriver(world: VoxelWorld): SpatialWorldDriver {
  const zones = new Map<number, LiftZone>();
  let nextZoneId = 1;

  const locusOf = (m: Mob, forward: Vec3): SpatialLocusData => ({
    kind: 'spatial',
    pos: [m.pos[0], m.pos[1], m.pos[2]],
    forward,
    normal: UP,
    entityId: String(m.id),
  });

  const blocksIn = (
    r: SpatialRegion,
    falloff: number,
    accept: (cell: number) => boolean,
  ): Array<{ i: number; x: number; y: number; z: number; w: number }> => {
    const out: Array<{ i: number; x: number; y: number; z: number; w: number }> = [];
    const shellPad =
      r.shape?.concept === 'ogmr.physical:shell' ? (r.shape.args.width ?? 1) / 2 : 0;
    const R = Math.ceil(r.radius + shellPad) + 1;
    const cx = Math.floor(r.center[0]);
    const cy = Math.floor(r.center[1]);
    const cz = Math.floor(r.center[2]);
    for (let z = cz - R; z <= cz + R; z++) {
      for (let y = cy - R; y <= cy + R; y++) {
        for (let x = cx - R; x <= cx + R; x++) {
          if (!world.inside(x, y, z)) continue;
          const i = world.idx(x, y, z);
          if (!accept(world.cells[i]!)) continue;
          const d = shapeDistance(r, [x + 0.5, y + 0.5, z + 0.5], 0.5);
          if (d >= 0) {
            out.push({
              i,
              x,
              y,
              z,
              w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3),
            });
          }
        }
      }
    }
    return out;
  };

  const mobsIn = (r: SpatialRegion, falloff: number): Array<{ m: Mob; w: number }> =>
    world.alive().flatMap((m) => {
      const d = shapeDistance(r, m.pos, 0.4);
      return d < 0
        ? []
        : [{ m, w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3) }];
    });

  const probe = (
    from: Vec3,
    to: Vec3,
    radius: number,
    _sourceId?: string,
    ignore: readonly string[] = [],
  ): Hit | null => {
    const L = Math.hypot(to[0] - from[0], to[1] - from[1], to[2] - from[2]);
    const steps = Math.max(1, Math.ceil(L / 0.2));
    let prev: Vec3 = [...from];
    for (let k = 1; k <= steps; k++) {
      const t = k / steps;
      const p: Vec3 = [
        from[0] + (to[0] - from[0]) * t,
        from[1] + (to[1] - from[1]) * t,
        from[2] + (to[2] - from[2]) * t,
      ];
      for (const m of world.alive()) {
        const mid = String(m.id);
        if (
          !ignore.includes(mid) &&
          Math.hypot(p[0] - m.pos[0], p[1] - m.pos[1], p[2] - m.pos[2]) <= radius + 0.4
        ) {
          return { point: p, normal: faceNormal(prev, p), t, kind: 'body', id: mid };
        }
      }
      if (world.solidAt(p)) {
        return { point: prev, normal: faceNormal(prev, p), t: (k - 1) / steps, kind: 'surface' };
      }
      prev = p;
    }
    return null;
  };

  const locate = (
    center: Vec3,
    radius: number,
    ignore: readonly string[] = [],
  ): Vec3 | null => {
    let best: { d: number; p: Vec3 } | null = null;
    for (const m of world.alive()) {
      const mid = String(m.id);
      if (ignore.includes(mid)) continue;
      const d = Math.hypot(m.pos[0] - center[0], m.pos[1] - center[1], m.pos[2] - center[2]);
      if (d <= radius + 0.4 && (!best || d < best.d)) {
        best = { d, p: [m.pos[0], m.pos[1], m.pos[2]] };
      }
    }
    return best?.p ?? null;
  };

  const placeBlocks = (r: SpatialRegion, amount: number, blockKind: number): number => {
    const air = blocksIn(r, 0, (c) => c === AIR).sort((a, b) => b.w - a.w);
    if (air.length === 0) return 0;
    const n = Math.min(air.length, Math.max(1, Math.floor(amount / PLACE_BLOCK_COST)));
    for (let k = 0; k < n; k++) {
      const b = air[k]!;
      world.cells[b.i] = blockKind;
      world.damage[b.i] = 0;
      world.heat[b.i] = 0;
    }
    return Math.min(amount, n * PLACE_BLOCK_COST);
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

    // 1. Mob summoning (`creature`)
    if (measure === 'creature' && signed > 0) {
      if (amount < 15 || world.mobs.length >= MAX_MOBS) return { absorbed: 0 };
      const pos: Vec3 = [
        clamp(region.center[0], 1, world.nx - 2),
        clamp(region.center[1], 1, world.ny - 2),
        clamp(region.center[2], 2.5, world.nz - 1),
      ];
      const mob = world.addMob(pos, 180, 60);
      return { absorbed: amount, hits: [locusOf(mob, locus.forward)] };
    }

    // 2. Block placement (`solid`/`shield` -> STONE, `granular` -> DIRT, liquids -> flowing WATER)
    if (
      (measure === 'solid' ||
        measure === 'shield' ||
        measure === 'granular' ||
        measure === 'liquid' ||
        measure === 'oil' ||
        measure === 'blood' ||
        measure === 'alcohol' ||
        measure === 'slime') &&
      signed > 0
    ) {
      const blockKind =
        measure === 'solid' || measure === 'shield'
          ? STONE
          : measure === 'granular'
            ? DIRT
            : WATER;
      const absorbed = placeBlocks(region, amount, blockKind);
      return { absorbed };
    }

    // 3. Transmutation (`DIRT`/`WOOD` -> `WATER` or `STONE`)
    if (measure === 'transmute') {
      const targets = blocksIn(region, 0, (c) => c === DIRT || c === WOOD);
      if (targets.length === 0) return { absorbed: 0 };
      const n = Math.min(targets.length, Math.max(1, Math.floor(amount / PLACE_BLOCK_COST)));
      for (let k = 0; k < n; k++) {
        const b = targets[k]!;
        world.cells[b.i] = world.cells[b.i] === WOOD ? WATER : STONE;
        world.damage[b.i] = 0;
      }
      return { absorbed: Math.min(amount, n * PLACE_BLOCK_COST) };
    }

    // 4. Thermal (`heat`, `lava`, `radiance`) -> ignite wood, boil water, hurt mobs
    if (measure === 'heat' || measure === 'lava' || measure === 'radiance') {
      const blocks = blocksIn(region, region.falloff, (c) => c !== AIR);
      const mobs = mobsIn(region, region.falloff);
      if (blocks.length === 0 && mobs.length === 0) return { absorbed: 0 };
      const shares = distribute(amount, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w)]);
      const mult = measure === 'lava' ? HEAT_J_SCALE * 1.4 : HEAT_J_SCALE;
      let absorbed = 0;
      const hits: SpatialLocusData[] = [];
      blocks.forEach((b, k) => {
        const s = shares[k]!;
        if (signed < 0) {
          absorbed += world.coolBlock(b.i, s * mult) / mult;
        } else {
          absorbed += world.heatBlock(b.i, s * mult) / mult;
        }
      });
      mobs.forEach(({ m }, k) => {
        const s = shares[blocks.length + k]!;
        const hurt = Math.min(m.hp, s * (measure === 'lava' ? 0.65 : 0.45));
        m.hp -= hurt;
        absorbed += Math.max(hurt / 0.45, s * 0.7);
        hits.push(locusOf(m, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    // 5. Frost -> cool blocks, freeze water into stone/ice, slow mobs
    if (measure === 'frost') {
      const blocks = blocksIn(region, region.falloff, (c) => c !== AIR);
      const mobs = mobsIn(region, region.falloff);
      if (blocks.length === 0 && mobs.length === 0) return { absorbed: 0 };
      const shares = distribute(amount, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w)]);
      let absorbed = 0;
      const hits: SpatialLocusData[] = [];
      blocks.forEach((b, k) => {
        const s = shares[k]!;
        absorbed += world.coolBlock(b.i, s * HEAT_J_SCALE) / HEAT_J_SCALE;
        if (world.cells[b.i] === WATER && world.heat[b.i]! <= -500) {
          world.cells[b.i] = STONE;
        }
      });
      mobs.forEach(({ m }, k) => {
        const s = shares[blocks.length + k]!;
        m.vel[0] *= 0.4;
        m.vel[1] *= 0.4;
        m.hp = Math.max(0, m.hp - s * 0.25);
        absorbed += s;
        hits.push(locusOf(m, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    // 6. Kinetic -> launch mobs + chip blocks
    if (measure === 'kinetic') {
      const mobs = mobsIn(region, region.falloff);
      const blocks = blocksIn(region, region.falloff, (c) => c !== AIR && c !== WATER);
      if (mobs.length === 0 && blocks.length === 0) return { absorbed: 0 };
      const mobPortion = mobs.length > 0 ? amount * (blocks.length > 0 ? 0.65 : 1.0) : 0;
      const blockPortion = amount - mobPortion;
      let absorbed = 0;
      const hits: SpatialLocusData[] = [];
      if (mobs.length > 0 && mobPortion > 0) {
        const shares = distribute(mobPortion, mobs.map((t) => t.w));
        mobs.forEach(({ m }, k) => {
          const s = shares[k]!;
          const dir = resolveImpulseDir(region, m.pos, dirMode, UP);
          const along = m.vel[0] * dir[0] + m.vel[1] * dir[1] + m.vel[2] * dir[2];
          const q = along * Math.abs(along) + (signed * 2 * s * KINETIC_J_SCALE) / m.mass;
          const dv = Math.sign(q) * Math.sqrt(Math.abs(q)) - along;
          m.vel[0] += dir[0] * dv;
          m.vel[1] += dir[1] * dv;
          m.vel[2] += dir[2] * dv;
          m.hp = Math.max(0, m.hp - s * 0.18);
          absorbed += s;
          hits.push(locusOf(m, locus.forward));
        });
      }
      if (blocks.length > 0 && blockPortion > 0) {
        const shares = distribute(blockPortion, blocks.map((b) => b.w));
        blocks.forEach((b, k) => {
          absorbed += world.breakBlock(b.i, shares[k]! * BREAK_J_SCALE * 0.85) / (BREAK_J_SCALE * 0.85);
        });
      }
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    // 7. Healing / repair (`healing`, `vitality`, positive `cohesion`)
    if (
      measure === 'healing' ||
      measure === 'vitality' ||
      (measure === 'cohesion' && signed > 0)
    ) {
      const blocks = blocksIn(region, region.falloff, (c) => c !== AIR && c !== WATER);
      const mobs = mobsIn(region, region.falloff);
      const shares = distribute(amount, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w)]);
      let absorbed = 0;
      const hits: SpatialLocusData[] = [];
      blocks.forEach((b, k) => {
        const mend = Math.min(world.damage[b.i]!, shares[k]! * BREAK_J_SCALE);
        world.damage[b.i]! -= mend;
        absorbed += mend / BREAK_J_SCALE;
      });
      mobs.forEach(({ m }, k) => {
        const s = shares[blocks.length + k]!;
        const heal = Math.min(200 - m.hp, s * 0.8);
        m.hp += Math.max(0, heal);
        absorbed += Math.max(0, heal) / 0.8;
        hits.push(locusOf(m, locus.forward));
      });
      // Excess positive cohesion builds stone blocks
      const rem = amount - absorbed;
      if (measure === 'cohesion' && rem >= PLACE_BLOCK_COST) {
        absorbed += placeBlocks(region, rem, STONE);
      }
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    // 8. Destructive breakage (`-cohesion`, `electricity`, `acid`, `poison`, `curse`, `corruption`, `mana`)
    if (
      (measure === 'cohesion' && signed < 0) ||
      measure === 'electricity' ||
      measure === 'acid' ||
      measure === 'poison' ||
      measure === 'curse' ||
      measure === 'corruption' ||
      measure === 'mana'
    ) {
      const blocks = blocksIn(region, region.falloff, (c) => c !== AIR && c !== WATER);
      const mobs = mobsIn(region, region.falloff);
      if (blocks.length === 0 && mobs.length === 0) return { absorbed: 0 };
      const shares = distribute(amount, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w)]);
      const mult =
        measure === 'acid' || measure === 'cohesion'
          ? BREAK_J_SCALE * 1.1
          : measure === 'electricity'
            ? BREAK_J_SCALE * 0.9
            : BREAK_J_SCALE * 0.65;
      let absorbed = 0;
      const hits: SpatialLocusData[] = [];
      blocks.forEach((b, k) => {
        absorbed += world.breakBlock(b.i, shares[k]! * mult) / mult;
      });
      mobs.forEach(({ m }, k) => {
        const s = shares[blocks.length + k]!;
        const hurt = Math.min(m.hp, s * 0.65);
        m.hp -= hurt;
        absorbed += Math.max(hurt / 0.65, s * 0.8);
        hits.push(locusOf(m, locus.forward));
      });
      return { absorbed: Math.min(amount, absorbed), hits };
    }

    // 9. Teleport mobs forward
    if (measure === 'teleport') {
      const mobs = mobsIn(region, 0);
      if (mobs.length === 0) return { absorbed: 0 };
      const hits: SpatialLocusData[] = [];
      for (const { m } of mobs) {
        const nx = clamp(m.pos[0] + locus.forward[0] * 3, 1, world.nx - 2);
        const ny = clamp(m.pos[1] + locus.forward[1] * 3, 1, world.ny - 2);
        const nz = clamp(m.pos[2] + 1.2, 2, world.nz - 1);
        if (!world.solidAt([nx, ny, nz])) {
          m.pos[0] = nx;
          m.pos[1] = ny;
          m.pos[2] = nz;
        }
        hits.push(locusOf(m, locus.forward));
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
    if (k !== MOD_KIND.GRAVITY && k !== MOD_KIND.SHIELD) {
      return null;
    }
    const handle = nextZoneId++;
    const mobs = mobsIn(region, 0).map((t) => t.m);
    const deltaLift = k === MOD_KIND.SHIELD ? -1.2 : strength;
    for (const mob of mobs) {
      mob.lift += deltaLift;
    }
    zones.set(handle, { mobs, deltaLift });
    return { handle, costScale: spatialCostScale(region, 3) };
  };

  const revokeModulate: SpatialWorldDriver['revokeModulate'] = (handle) => {
    const z = zones.get(handle);
    if (!z) return;
    for (const mob of z.mobs) {
      mob.lift -= z.deltaLift;
    }
    zones.delete(handle);
  };

  const senseCondition: SpatialWorldDriver['senseCondition'] = (
    kind,
    radius,
    threshold,
    locus,
  ) => {
    const k = Math.round(kind);
    const region: SpatialRegion = {
      center: [...locus.pos],
      radius,
      coneCos: -1,
      falloff: 0,
      forward: [...locus.forward],
      normal: UP,
      dir: [1, 0, 0],
    };

    const hits: SpatialLocusData[] = [];
    let intensity = 0;

    if (k === SENSOR_KIND.WET) {
      const waters = blocksIn(region, 0, (c) => c === WATER);
      intensity = waters.length;
      if (waters.length > 0) hits.push(locus);
    } else if (k === SENSOR_KIND.BURNING) {
      const bs = blocksIn(region, 0, (c) => c !== AIR);
      for (const b of bs) {
        if (world.heat[b.i]! > intensity) intensity = world.heat[b.i]!;
      }
      if (intensity > 0) hits.push(locus);
    } else if (k === SENSOR_KIND.FROZEN) {
      const bs = blocksIn(region, 0, (c) => c !== AIR);
      for (const b of bs) {
        if (-world.heat[b.i]! > intensity) intensity = -world.heat[b.i]!;
      }
      if (intensity > 0) hits.push(locus);
    } else {
      const ms = mobsIn(region, 0);
      for (const { m } of ms) {
        const score =
          k === SENSOR_KIND.PROXIMITY
            ? 1
            : k === SENSOR_KIND.LOW_HP
              ? m.hp < 120
                ? 100
                : 0
              : 0.5 * m.mass * (m.vel[0] ** 2 + m.vel[1] ** 2 + m.vel[2] ** 2);
        if (score > 0) {
          intensity += score;
          hits.push(locusOf(m, locus.forward));
        }
      }
    }

    const effThresh = k === SENSOR_KIND.PROXIMITY ? Math.min(threshold, 1) : Math.max(1, threshold);
    return { triggered: intensity >= effThresh, intensity, hits };
  };

  return {
    name: 'voxel3d',
    dims: 3,
    gravity: [0, 0, -world.g],
    up: UP,
    nativeMeasures: VOXEL_NATIVE_MEASURES,
    nativeConcepts: ALL_SPATIAL_CONCEPTS,
    step: (dt) => world.step(dt),
    probe,
    locate,
    deliverMeasure,
    applyModulate,
    revokeModulate,
    senseCondition,
  };
}
