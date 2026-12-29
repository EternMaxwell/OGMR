/**
 * OGMR v1.0.0 Spatial World Driver for the 2D Falling-Sand Cellular World (`worlds/sand/adapter.ts`).
 *
 * Grounds thermal heating/boiling/melting (`heat`, `lava`), cooling/freezing (`frost`),
 * kinetic blasting into ballistic particles (`kinetic`, `electricity`), stone crumbling &
 * sand fusion (`cohesion`, `acid`), cellular matter deposition (`solid`/`shield` -> STONE,
 * `liquid`/`oil`/`blood`/`alcohol`/`slime` -> WATER, `granular` -> SAND), transmutation,
 * and reversible gravity zones on `SandWorld`.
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
import { norm, sub, type Vec3 } from '../../kits/vec.ts';
import {
  ALL_SPATIAL_CONCEPTS,
  resolveImpulseDir,
  type SpatialWorldDriver,
} from '../spatial-adapter.ts';
import { AIR, CAPACITY, CELL, MASS, SAND, STEAM, STONE, WATER, type SandWorld } from './world.ts';

const SAND_NATIVE_MEASURES: ReadonlySet<string> = new Set([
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
  'oil',
  'blood',
  'alcohol',
  'slime',
  'shield',
  'transmute',
]);

const UP: Vec3 = [0, 1, 0];
const MAX_PARTICLES = 3600;
const HEAT_SCALE = 1_400_000;
const KINETIC_SCALE = 55;
const COHESION_SCALE = 45;
const CELL_DEPOSIT_COST = 1.6;

export function createSandDriver(world: SandWorld): SpatialWorldDriver {
  let nextZoneId = 1;

  const cellsIn = (
    r: SpatialRegion,
    falloff: number,
    accept: (m: number) => boolean,
  ): Array<{ i: number; x: number; y: number; w: number }> => {
    const out: Array<{ i: number; x: number; y: number; w: number }> = [];
    const c = r.center;
    const reach =
      r.radius + (r.shape?.concept === 'ogmr.physical:shell' ? (r.shape.args.width ?? 1) / 2 : 0);
    const x0 = Math.max(0, Math.floor((c[0] - reach) / CELL));
    const x1 = Math.min(world.w - 1, Math.floor((c[0] + reach) / CELL));
    const y0 = Math.max(0, Math.floor((c[1] - reach) / CELL));
    const y1 = Math.min(world.h - 1, Math.floor((c[1] + reach) / CELL));
    for (let y = y0; y <= y1; y++) {
      for (let x = x0; x <= x1; x++) {
        const i = world.idx(x, y);
        if (!accept(world.mat[i]!)) continue;
        const d = shapeDistance(r, [(x + 0.5) * CELL, (y + 0.5) * CELL, 0], CELL * 0.5);
        if (d >= 0) {
          out.push({
            i,
            x,
            y,
            w: Math.max(falloffWeight(Math.min(d, r.radius), r.radius, falloff), 1e-3),
          });
        }
      }
    }
    return out;
  };

  const probe = (
    from: Vec3,
    to: Vec3,
    radius: number,
  ): Hit | null => {
    const L = Math.hypot(to[0] - from[0], to[1] - from[1]);
    const steps = Math.max(1, Math.ceil(L / (CELL * 0.5)));
    const back = norm(sub(from, to));
    for (let i = 1; i <= steps; i++) {
      const t = i / steps;
      const x = from[0] + (to[0] - from[0]) * t;
      const y = from[1] + (to[1] - from[1]) * t;
      const cx = Math.floor((x - back[0] * radius) / CELL);
      const cy = Math.floor((y - back[1] * radius) / CELL);
      if (!world.inside(cx, cy)) {
        if (cy < 0) return { point: [x, y, 0], normal: [0, 1, 0], t, kind: 'surface' };
        continue;
      }
      const m = world.mat[world.idx(cx, cy)]!;
      if (m !== AIR && m !== STEAM) {
        return { point: [x, y, 0], normal: back, t, kind: 'surface' };
      }
    }
    return null;
  };

  const locate = (center: Vec3, radius: number): Vec3 | null => {
    const x0 = Math.max(0, Math.floor((center[0] - radius) / CELL));
    const x1 = Math.min(world.w - 1, Math.floor((center[0] + radius) / CELL));
    const y0 = Math.max(4, Math.floor((center[1] - radius) / CELL));
    const y1 = Math.min(world.h - 1, Math.floor((center[1] + radius) / CELL));
    let best: { d: number; p: Vec3 } | null = null;
    for (let y = y0; y <= y1; y += 2) {
      for (let x = x0; x <= x1; x += 2) {
        const m = world.mat[world.idx(x, y)]!;
        if (m === AIR || m === STEAM) continue;
        const px = (x + 0.5) * CELL;
        const py = (y + 0.5) * CELL;
        const d = Math.hypot(px - center[0], py - center[1]);
        if (d <= radius && (!best || d < best.d)) {
          best = { d, p: [px, py, 0] };
        }
      }
    }
    return best?.p ?? null;
  };

  const deliverMeasure: SpatialWorldDriver['deliverMeasure'] = (
    measure,
    amount,
    sign,
    region,
    _locus,
    dirMode,
  ) => {
    if (!(amount > 0)) return { absorbed: 0 };
    const signed = sign < 0 ? -1 : 1;

    // 1. Matter deposition (`solid`/`shield` -> STONE, `liquid`/fluids -> WATER, `granular` -> SAND)
    const matterMap: Record<string, number> = {
      solid: STONE,
      shield: STONE,
      liquid: WATER,
      oil: WATER,
      blood: WATER,
      alcohol: WATER,
      slime: WATER,
      poison: WATER,
      granular: SAND,
    };
    const matter = matterMap[measure];
    if (matter !== undefined && signed > 0) {
      const free = cellsIn(region, 0, (m) => m === AIR || m === STEAM).sort((a, b) => b.w - a.w);
      if (free.length === 0) return { absorbed: 0 };
      const n = Math.min(free.length, Math.max(1, Math.floor(amount / CELL_DEPOSIT_COST)));
      for (let k = 0; k < n; k++) {
        const f = free[k]!;
        world.set(f.x, f.y, matter);
      }
      return { absorbed: Math.min(amount, n * CELL_DEPOSIT_COST) };
    }

    // 2. Heat & Lava (continuous heat field + boiling water + melting stone)
    if (measure === 'heat' || measure === 'lava' || measure === 'radiance') {
      const cs = cellsIn(region, region.falloff, () => true);
      if (cs.length === 0) return { absorbed: 0 };
      const shares = distribute(amount, cs.map((c) => c.w));
      const mult = measure === 'lava' ? HEAT_SCALE * 1.4 : HEAT_SCALE;
      let absorbed = 0;
      cs.forEach((c, k) => {
        const m = world.mat[c.i]!;
        const cap = CAPACITY[m]!;
        const prev = world.temp[c.i]!;
        const dT = (signed * shares[k]! * mult) / Math.max(cap, 4000);
        const nextT = clamp(prev + dT, -200, 2200);
        world.temp[c.i] = nextT;
        absorbed += shares[k]!;
      });
      // Lava also deposits glowing hot sand/stone crust in empty cells
      if (measure === 'lava' && signed > 0) {
        const airCells = cs.filter((c) => world.mat[c.i] === AIR);
        const n = Math.min(airCells.length, Math.floor(amount / 4));
        for (let k = 0; k < n; k++) {
          const c = airCells[k]!;
          world.set(c.x, c.y, SAND);
          world.temp[c.i] = 900;
        }
      }
      return { absorbed: Math.min(amount, absorbed) };
    }

    // 3. Frost (cools cells, condenses steam, freezes water into stone/ice)
    if (measure === 'frost') {
      const cs = cellsIn(region, region.falloff, () => true);
      if (cs.length === 0) return { absorbed: 0 };
      const shares = distribute(amount, cs.map((c) => c.w));
      cs.forEach((c, k) => {
        const cap = CAPACITY[world.mat[c.i]!]!;
        const dT = (signed * shares[k]! * HEAT_SCALE) / Math.max(cap, 4000);
        world.temp[c.i] = clamp(world.temp[c.i]! - dT, -200, 2200);
        if (world.mat[c.i] === WATER && world.temp[c.i]! < -25) {
          world.set(c.x, c.y, STONE);
        }
      });
      return { absorbed: amount };
    }

    // 4. Kinetic & Electricity (launches sand/water into ballistic particles & cracks stone)
    if (measure === 'kinetic' || measure === 'electricity' || measure === 'mana') {
      const cs = cellsIn(region, region.falloff, (m) => m !== AIR);
      if (cs.length === 0) return { absorbed: 0 };
      const mult = measure === 'mana' ? KINETIC_SCALE * 0.5 : KINETIC_SCALE;
      const shares = distribute(amount, cs.map((c) => c.w));
      let absorbed = 0;
      cs.forEach((c, k) => {
        const m = world.mat[c.i]!;
        const s = shares[k]!;
        const e = s * mult;
        if (m === STONE) {
          world.integ[c.i]! -= e * 0.8;
          if (world.integ[c.i]! <= 0) {
            world.mat[c.i] = SAND;
            world.crumbled++;
          }
          absorbed += s;
        } else if (world.particles.length < MAX_PARTICLES) {
          const v = Math.min(80, Math.sqrt((2 * e) / MASS[m]!) / CELL);
          const dir = resolveImpulseDir(region, [(c.x + 0.5) * CELL, (c.y + 0.5) * CELL, 0], dirMode, UP);
          world.particles.push({
            x: c.x + 0.5,
            y: c.y + 0.5,
            vx: dir[0] * v,
            vy: dir[1] * v + 4,
            mat: m,
            temp: world.temp[c.i]!,
          });
          world.mat[c.i] = AIR;
          absorbed += s;
        }
        if (measure === 'electricity') {
          world.temp[c.i] = clamp(world.temp[c.i]! + s * 6, -200, 2200);
        }
      });
      return { absorbed: Math.min(amount, absorbed) };
    }

    // 5. Cohesion, Acid & Healing (crumble/dissolve stone vs fuse sand -> stone)
    if (measure === 'cohesion' || measure === 'acid' || measure === 'healing') {
      const eroding = measure === 'acid' || (measure === 'cohesion' && signed < 0);
      const accept = eroding
        ? (m: number) => m === STONE || (measure === 'acid' && m === SAND)
        : (m: number) => m === SAND;
      const cs = cellsIn(region, region.falloff, accept);
      if (cs.length === 0) return { absorbed: 0 };
      const shares = distribute(amount, cs.map((c) => c.w));
      cs.forEach((c, k) => {
        const s = shares[k]!;
        if (!eroding) {
          world.set(c.x, c.y, STONE);
        } else if (world.mat[c.i] === STONE) {
          world.integ[c.i]! -= s * COHESION_SCALE;
          if (world.integ[c.i]! <= 0) {
            world.mat[c.i] = measure === 'acid' ? AIR : SAND;
            world.crumbled++;
          }
        } else if (measure === 'acid' && world.mat[c.i] === SAND) {
          world.mat[c.i] = AIR;
        }
      });
      return { absorbed: amount };
    }

    // 6. Transmute (STONE -> WATER, SAND -> STONE)
    if (measure === 'transmute') {
      const cs = cellsIn(region, region.falloff, (m) => m === STONE || m === SAND);
      if (cs.length === 0) return { absorbed: 0 };
      const maxCells = Math.min(cs.length, Math.max(1, Math.floor(amount / 1.5)));
      for (let k = 0; k < maxCells; k++) {
        const c = cs[k]!;
        world.set(c.x, c.y, world.mat[c.i] === STONE ? WATER : STONE);
      }
      return { absorbed: Math.min(amount, maxCells * 1.5) };
    }

    return { absorbed: 0 };
  };

  const applyModulate: SpatialWorldDriver['applyModulate'] = (
    kind,
    _measure,
    strength,
    region,
  ) => {
    if (Math.round(kind) !== MOD_KIND.GRAVITY && Math.round(kind) !== MOD_KIND.SHIELD) {
      return null;
    }
    const id = nextZoneId++;
    const val = Math.round(kind) === MOD_KIND.SHIELD ? -1.4 : strength;
    world.zones.push({
      id,
      x: region.center[0] / CELL,
      y: region.center[1] / CELL,
      r: region.radius / CELL,
      value: val,
    });
    return { handle: id, costScale: spatialCostScale(region, 2) };
  };

  const moveModulate: NonNullable<SpatialWorldDriver['moveModulate']> = (handle, locus) => {
    const z = world.zones.find((item) => item.id === handle);
    if (z) {
      z.x = locus.pos[0] / CELL;
      z.y = locus.pos[1] / CELL;
    }
  };

  const revokeModulate: SpatialWorldDriver['revokeModulate'] = (handle) => {
    const idx = world.zones.findIndex((z) => z.id === handle);
    if (idx >= 0) world.zones.splice(idx, 1);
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
      normal: [0, 0, 1],
      dir: [1, 0, 0],
    };

    let intensity = 0;
    if (k === SENSOR_KIND.WET) {
      intensity = cellsIn(region, 0, (m) => m === WATER).length;
    } else if (k === SENSOR_KIND.BURNING) {
      const cs = cellsIn(region, 0, () => true);
      for (const c of cs) {
        if (world.temp[c.i]! > intensity) intensity = world.temp[c.i]!;
      }
    } else if (k === SENSOR_KIND.FROZEN) {
      const cs = cellsIn(region, 0, () => true);
      for (const c of cs) {
        if (-world.temp[c.i]! > intensity) intensity = -world.temp[c.i]!;
      }
    } else {
      // PROXIMITY: moving particles or non-air cells in region
      let moving = 0;
      for (const p of world.particles) {
        if (Math.hypot(p.x * CELL - locus.pos[0], p.y * CELL - locus.pos[1]) <= radius) {
          moving++;
        }
      }
      intensity = moving > 0 ? moving : cellsIn(region, 0, (m) => m === SAND || m === WATER).length;
    }

    const effThresh = k === SENSOR_KIND.PROXIMITY ? Math.min(threshold, 1) : Math.max(1, threshold);
    return {
      triggered: intensity >= effThresh,
      intensity,
      hits: intensity >= effThresh ? [locus] : [],
    };
  };

  return {
    name: 'sand',
    dims: 2,
    gravity: [0, -9.81, 0],
    up: UP,
    nativeMeasures: SAND_NATIVE_MEASURES,
    nativeConcepts: ALL_SPATIAL_CONCEPTS,
    step: (dt) => world.step(dt),
    probe,
    locate,
    deliverMeasure,
    applyModulate,
    moveModulate,
    revokeModulate,
    senseCondition,
  };
}
