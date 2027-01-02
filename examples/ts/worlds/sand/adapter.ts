/**
 * OGMR v1.0.0 Spatial World Driver for the 2D Falling-Sand Cellular World (`worlds/sand/adapter.ts`).
 *
 * Bridges all `SpatialWorldDriver` operations onto `SandWorld` with:
 * - Strict SI-metre <-> cell-index coordinate conversion (`CELL = 0.25` m/cell).
 * - Honest absorption accounting across all 20 spatial/alchemy measures (zero fake absorption).
 * - Exact cellular shape awareness (`point`, `polygon`, `cone`, `wall`, `ring`) via `kits/physical-shapes.ts`.
 * - Cellular barriers, persistent force/status fields, elastic tethers, phase transitions,
 *   gunpowder chain blasts, acid dissolution, distillation, and alloying.
 */
import { locusEffectiveRadius, type SpatialLocusData } from '../../kits/locus.ts';
import {
  pointInSpatialLocus,
  samplePointsInSpatialLocus,
  spatialLocusBounds,
} from '../../kits/physical-shapes.ts';
import { distribute, makeSpatialFrame } from '../../kits/spatial.ts';
import { clamp } from '../../kits/util.ts';
import { addScaled, dist, norm, scale, type Vec3 } from '../../kits/vec.ts';
import { ALCHEMY_CONCEPTS, ALCHEMY_MEASURES } from '../../presets/lexicon.ts';
import type {
  SpatialEntitySnapshot,
  SpatialFieldKind,
  SpatialRaycastResult,
  SpatialWorldDriver,
} from '../spatial-adapter.ts';
import {
  ACID,
  AMBIENT_TEMP,
  BLOOD,
  CAPACITY,
  CELL,
  EMPTY,
  FIRE,
  GUNPOWDER,
  ICE,
  LAVA,
  MASS,
  MATERIAL_NAMES,
  METAL,
  OIL,
  POISON,
  SAND,
  SLIME,
  STEAM,
  STONE,
  WATER,
  WOOD,
  type SandWorld,
} from './world.ts';

const SAND_NATIVE_MEASURES: ReadonlySet<string> = new Set<string>(ALCHEMY_MEASURES);
const SAND_NATIVE_CONCEPTS: ReadonlySet<string> = new Set<string>(
  ALCHEMY_CONCEPTS.filter((c) => c !== 'swap'),
);

const UP: Vec3 = [0, 1, 0];
const DEFAULT_NORMAL: Vec3 = [0, 0, 1];
const GRAVITY: Vec3 = [0, -9.81, 0];
const MAX_PARTICLES = 2400;

const MEASURE_TO_MAT: Record<string, number> = {
  stone: STONE,
  water: WATER,
  ice: ICE,
  wood: WOOD,
  metal: METAL,
  oil: OIL,
  lava: LAVA,
  acid: ACID,
  poison: POISON,
  gunpowder: GUNPOWDER,
  blood: BLOOD,
  slime: SLIME,
  sand: SAND,
};

const SOLID_BASE_INTEG: Record<number, number> = {
  [STONE]: 400,
  [ICE]: 140,
  [WOOD]: 180,
  [METAL]: 700,
};

function isSolidCell(m: number): boolean {
  return m === STONE || m === WOOD || m === METAL || m === ICE;
}

function isFluidOrPowder(m: number): boolean {
  return (
    m === SAND ||
    m === WATER ||
    m === OIL ||
    m === LAVA ||
    m === ACID ||
    m === GUNPOWDER ||
    m === POISON ||
    m === SLIME ||
    m === BLOOD
  );
}

function isCircularLocus(locus: SpatialLocusData): boolean {
  const s = locus.shape;
  if (!s || s.kind === 'point') return true;
  if (s.kind === 'polygon') {
    const sides = Math.floor(s.sides);
    return sides < 3 || sides >= 16;
  }
  return false;
}

function calibrateFieldStrength(kind: SpatialFieldKind, value: number): number {
  const v = Number.isFinite(value) ? value : 1;
  switch (kind) {
    case 'attract':
    case 'repel':
    case 'vortex':
      return clamp(v / 10, 0.05, 25);
    case 'levitate':
      return clamp(v / 9.81, 0.05, 12);
    case 'accelerate':
      return clamp(v - 1, 0.1, 8);
    case 'damp':
      return clamp(-Math.log(clamp(v, 0.05, 0.98)) / 6, 0.08, 6);
    case 'weaken':
      return clamp((v - 1) / 0.65, 0.1, 8);
    case 'anchor':
      return clamp(v / 20, 0.5, 4);
    case 'cloak':
      return clamp(1 - clamp(v, 0.05, 1), 0.1, 1);
  }
}

export function createSandDriver(world: SandWorld): SpatialWorldDriver {
  const fieldKinds = new Map<number, SpatialFieldKind>();
  const tetherMaxLen = new Map<number, number>();

  const worldW = world.w * CELL;
  const worldH = world.h * CELL;

  const normalizeSideViewLocus = (locus: SpatialLocusData, liftGroundCenter = false): SpatialLocusData => {
    const isGroundProj =
      Math.abs(locus.normal[1]) > 0.7 || locus.tag === 'ground' || locus.tag === 'surface';
    const fwdX = locus.forward[0];
    const fwdY = locus.forward[1];
    const fwdLen = Math.hypot(fwdX, fwdY);
    const flatFwd: Vec3 = fwdLen > 1e-6 ? [fwdX / fwdLen, fwdY / fwdLen, 0] : [1, 0, 0];

    if (locus.shape?.kind === 'wall') {
      const width = Math.max(0.25, locus.shape.width);
      if (isGroundProj) {
        const yBase = clamp(locus.pos[1], 0, Math.max(0, worldH - 0.5));
        const yTop = Math.min(worldH, yBase + width);
        const effW = Math.max(0.25, yTop - yBase);
        const dirSign = flatFwd[0] >= 0 ? 1 : -1;
        return {
          ...locus,
          pos: [clamp(locus.pos[0], CELL, worldW - CELL), yBase + effW * 0.5, 0],
          forward: [dirSign, 0, 0],
          normal: [0, 0, 1],
          shape: { kind: 'wall', width: effW, thickness: locus.shape.thickness },
        };
      }
      const { side } = makeSpatialFrame(flatFwd, DEFAULT_NORMAL, 2);
      const hw = width * 0.5;
      const p1 = addScaled([locus.pos[0], locus.pos[1], 0], side, -hw);
      const p2 = addScaled([locus.pos[0], locus.pos[1], 0], side, hw);
      const minY = Math.min(p1[1], p2[1]);
      const liftY = minY < 0 ? -minY : 0;
      return {
        ...locus,
        pos: [locus.pos[0], clamp(locus.pos[1] + liftY, 0, worldH), 0],
        forward: flatFwd,
        normal: [0, 0, 1],
        shape: { ...locus.shape },
      };
    }

    let py = locus.pos[1];
    if (liftGroundCenter && isGroundProj && py < 0.5) {
      const r = locusEffectiveRadius(locus, 1.0);
      py = clamp(Math.max(py, r), 0, worldH * 0.85);
    }
    if (Math.abs(locus.normal[2]) < 0.5 || py !== locus.pos[1]) {
      return {
        ...locus,
        pos: [locus.pos[0], py, 0],
        forward: flatFwd,
        normal: [0, 0, 1],
        ...(locus.shape ? { shape: { ...locus.shape } } : {}),
      };
    }
    return locus;
  };

  const cellsInLocus = (
    rawLocus: SpatialLocusData,
    accept: (mat: number, idx: number) => boolean,
  ): Array<{ cx: number; cy: number; i: number; d: number; w: number }> => {
    const locus = normalizeSideViewLocus(rawLocus, false);
    const bounds = spatialLocusBounds(locus, 2);
    const x0 = Math.max(0, Math.floor(bounds.min[0] / CELL) - 1);
    const x1 = Math.min(world.w - 1, Math.ceil(bounds.max[0] / CELL) + 1);
    const y0 = Math.max(0, Math.floor(bounds.min[1] / CELL) - 1);
    const y1 = Math.min(world.h - 1, Math.ceil(bounds.max[1] / CELL) + 1);
    const isPoint = !locus.shape || locus.shape.kind === 'point';
    const pad = isPoint ? Math.max(0.5, CELL * 2) : CELL * 0.5;
    const out: Array<{ cx: number; cy: number; i: number; d: number; w: number }> = [];

    for (let cy = y0; cy <= y1; cy++) {
      for (let cx = x0; cx <= x1; cx++) {
        const i = world.idx(cx, cy);
        if (!accept(world.mat[i]!, i)) continue;
        const pt: Vec3 = [(cx + 0.5) * CELL, (cy + 0.5) * CELL, 0];
        const c = pointInSpatialLocus(pt, locus, 2, pad);
        if (c.inside) {
          out.push({ cx, cy, i, d: c.dist, w: Math.max(c.falloff, 0.1) });
        }
      }
    }
    out.sort((a, b) => a.d - b.d);
    return out;
  };

  const getEntities = (): SpatialEntitySnapshot[] => [];
  const getEntity = (_id: string): SpatialEntitySnapshot | null => null;
  const getCasterEntity = (): SpatialEntitySnapshot | null => null;

  const getBounds = (): { min: Vec3; max: Vec3 } => ({
    min: [0, 0, 0],
    max: [world.w * CELL, world.h * CELL, 0],
  });

  const raycast = (
    origin: Vec3,
    dir: Vec3,
    maxRange: number,
    _ignoreEntityId?: string,
  ): SpatialRaycastResult => {
    const d2 = norm([dir[0], dir[1], 0], [1, 0, 0]);
    const range = Math.max(0, maxRange);
    if (!(range > 0)) {
      return { hit: false, pos: [origin[0], origin[1], 0], normal: scale(d2, -1), dist: 0 };
    }
    const hit = world.raycast(origin[0] / CELL, origin[1] / CELL, d2[0], d2[1], range / CELL);
    if (!hit) {
      return {
        hit: false,
        pos: [origin[0] + d2[0] * range, origin[1] + d2[1] * range, 0],
        normal: scale(d2, -1),
        dist: range,
      };
    }
    const surfaceTag =
      hit.kind === 'boundary'
        ? hit.y <= 0.5
          ? 'ground'
          : 'boundary'
        : hit.kind === 'barrier'
          ? 'barrier'
          : hit.mat !== undefined
            ? MATERIAL_NAMES[hit.mat]
            : 'cell';
    return {
      hit: true,
      pos: [hit.x * CELL, hit.y * CELL, 0],
      normal: norm([hit.nx, hit.ny, 0], scale(d2, -1)),
      dist: hit.dist * CELL,
      ...(surfaceTag !== undefined ? { surfaceTag } : {}),
    };
  };

  const projectToSurface = (pos: Vec3, maxDrop: number): { pos: Vec3; normal: Vec3; tag?: string } => {
    const drop = Math.max(0, maxDrop);
    const x = clamp(pos[0], CELL * 0.5, world.w * CELL - CELL * 0.5);
    const y = clamp(pos[1], 0, world.h * CELL - CELL * 0.5);
    const hit = world.raycast(x / CELL, y / CELL, 0, -1, drop / CELL);
    if (hit) {
      const tag =
        hit.kind === 'boundary'
          ? 'ground'
          : hit.kind === 'barrier'
            ? 'barrier'
            : hit.mat !== undefined
              ? MATERIAL_NAMES[hit.mat]
              : 'cell';
      return {
        pos: [hit.x * CELL, hit.y * CELL, 0],
        normal: [0, 1, 0],
        tag,
      };
    }
    const ny = Math.max(0, y - drop);
    return { pos: [x, ny, 0], normal: [0, 1, 0], tag: ny <= 1e-4 ? 'ground' : 'air' };
  };

  const querySubstance = (
    locus: SpatialLocusData,
    measure: string,
  ): { concentration: number; hitPos: Vec3; entityId?: string } => {
    if (isCircularLocus(locus)) {
      const rCells = Math.max(1.5, locusEffectiveRadius(locus, 0.9) / CELL);
      const concentration = world.querySubstance(locus.pos[0] / CELL, locus.pos[1] / CELL, rCells, measure);
      return { concentration, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    const matId = MEASURE_TO_MAT[measure];
    let concentration = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    let found = false;

    if (matId !== undefined) {
      const cs = cellsInLocus(locus, (m) => m === matId);
      concentration = cs.length;
      if (cs[0]) hitPos = [(cs[0].cx + 0.5) * CELL, (cs[0].cy + 0.5) * CELL, 0];
      return { concentration, hitPos };
    }

    const cs = cellsInLocus(locus, () => true);
    for (const c of cs) {
      let val = 0;
      if (measure === 'heat' || measure === 'radiance') {
        val = Math.max(0, world.temp[c.i]! - AMBIENT_TEMP);
      } else if (measure === 'frost') {
        val = Math.max(0, AMBIENT_TEMP - world.temp[c.i]!) + (world.mat[c.i] === ICE ? 25 : 0);
      } else if (measure === 'electric') {
        val = world.charge[c.i]!;
      } else if (measure === 'cohesion') {
        const mt = world.mat[c.i]!;
        if (isSolidCell(mt)) val = Math.max(0, (SOLID_BASE_INTEG[mt] ?? 0) - world.integ[c.i]!);
        else if (mt === SAND) val = 10;
      } else if (measure === 'damage') {
        if (isSolidCell(world.mat[c.i]!)) val = world.integ[c.i]!;
      }
      if (val > 0) {
        concentration += val;
        if (!found) {
          found = true;
          hitPos = [(c.cx + 0.5) * CELL, (c.cy + 0.5) * CELL, 0];
        }
      }
    }

    if (measure === 'kinetic') {
      for (const p of world.particles) {
        const pt: Vec3 = [p.x * CELL, p.y * CELL, 0];
        if (pointInSpatialLocus(pt, locus, 2, CELL).inside) {
          concentration += 0.5 * (MASS[p.mat] ?? 10) * (p.vx * p.vx + p.vy * p.vy) * CELL * CELL;
          if (!found) {
            found = true;
            hitPos = pt;
          }
        }
      }
    } else if (measure === 'mana') {
      for (const bar of world.barriers.values()) {
        const pt: Vec3 = [bar.x * CELL, bar.y * CELL, 0];
        if (pointInSpatialLocus(pt, locus, 2, bar.radius * CELL).inside) {
          concentration += bar.hp;
          if (!found) {
            found = true;
            hitPos = pt;
          }
        }
      }
    }

    return { concentration, hitPos };
  };

  const applyManifest: SpatialWorldDriver['applyManifest'] = (
    locus,
    measure,
    amount,
    _isStream,
    _dt,
  ) => {
    if (!(amount > 0) || !Number.isFinite(amount) || !SAND_NATIVE_MEASURES.has(measure)) {
      return { absorbed: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    if (isCircularLocus(locus)) {
      const rCells = Math.max(1.5, locusEffectiveRadius(locus, 0.8) / CELL);
      const res = world.applyMeasure(locus.pos[0] / CELL, locus.pos[1] / CELL, rCells, measure, amount, {
        dirX: locus.forward[0],
        dirY: locus.forward[1],
      });
      return {
        absorbed: clamp(res.absorbed, 0, amount),
        hitPos: [locus.pos[0], locus.pos[1], 0],
        reactions: res.reactions,
      };
    }

    // Non-disk geometric shape (`polygon` N-gon, `cone`, `wall`, `ring`): exact per-cell execution.
    const effLocus = normalizeSideViewLocus(locus, false);
    const reactionsBefore = world.reactionCount;
    let absorbed = 0;
    let hitPos: Vec3 = [effLocus.pos[0], effLocus.pos[1], 0];
    const matId = MEASURE_TO_MAT[measure];

    const damageOverlappingBarriers = (budget: number): number => {
      if (!(budget > 0)) return 0;
      let used = 0;
      for (const bar of [...world.barriers.values()]) {
        if (used >= budget) break;
        const bx = (bar.x2 !== undefined ? 0.5 * (bar.x + bar.x2) : bar.x) * CELL;
        const by = (bar.y2 !== undefined ? 0.5 * (bar.y + bar.y2) : bar.y) * CELL;
        if (pointInSpatialLocus([bx, by, 0], effLocus, 2, bar.radius * CELL + CELL).inside) {
          const res = world.damageBarrier(bar.id, budget - used);
          if (res.absorbed > 0) {
            used += res.absorbed;
            hitPos = [bx, by, 0];
          }
        }
      }
      return used;
    };

    if (matId !== undefined) {
      if (matId === LAVA || matId === ACID) {
        absorbed += damageOverlappingBarriers(amount);
      }
      const remMat = Math.max(0, amount - absorbed);
      const costPerCell = 1.5;
      const free = remMat >= costPerCell ? cellsInLocus(effLocus, (m) => m === EMPTY || m === STEAM) : [];
      const maxCells = Math.min(free.length, Math.floor(remMat / costPerCell));
      for (let k = 0; k < maxCells; k++) {
        const c = free[k]!;
        world.set(c.cx, c.cy, matId);
      }
      absorbed = Math.min(amount, absorbed + maxCells * costPerCell);
      if (free[0] && maxCells > 0) hitPos = [(free[0].cx + 0.5) * CELL, (free[0].cy + 0.5) * CELL, 0];
      return {
        absorbed: clamp(absorbed, 0, amount),
        hitPos,
        reactions: Math.max(0, world.reactionCount - reactionsBefore),
      };
    }

    if (measure === 'heat' || measure === 'radiance' || measure === 'frost') {
      absorbed += damageOverlappingBarriers(amount);
      const rem = Math.max(0, amount - absorbed);
      const cooling = measure === 'frost';
      const cs =
        rem > 1e-6
          ? cellsInLocus(
              effLocus,
              (m, idx) => m !== EMPTY && (cooling ? world.temp[idx]! > -175 : world.temp[idx]! < 2195),
            )
          : [];
      if (cs.length === 0) {
        return {
          absorbed: clamp(absorbed, 0, amount),
          hitPos,
          reactions: Math.max(0, world.reactionCount - reactionsBefore),
        };
      }
      const weights = cs.map((c) => {
        const mt = world.mat[c.i]!;
        const prio = cooling
          ? mt === WATER || mt === LAVA || mt === FIRE || mt === STEAM
            ? 3.0
            : 1.0
          : mt === OIL || mt === GUNPOWDER || mt === WOOD || mt === ICE
            ? 3.2
            : 1.0;
        return c.w * prio;
      });
      const shares = distribute(rem, weights);
      const scaleJ = cooling ? 3_200_000 : measure === 'heat' ? 2_400_000 : 1_500_000;
      cs.forEach((c, k) => {
        const s = shares[k]!;
        const cap = Math.max(3000, CAPACITY[world.mat[c.i]!]!);
        const room = cooling ? Math.max(0, world.temp[c.i]! - -180) : Math.max(0, 2200 - world.temp[c.i]!);
        const dT = Math.min(room, (s * scaleJ) / cap);
        if (dT > 0) {
          world.temp[c.i] = cooling ? world.temp[c.i]! - dT : world.temp[c.i]! + dT;
          absorbed += Math.min(s, (dT * cap) / scaleJ);
        }
      });
      if (cs[0]) hitPos = [(cs[0].cx + 0.5) * CELL, (cs[0].cy + 0.5) * CELL, 0];
      return {
        absorbed: clamp(absorbed, 0, amount),
        hitPos,
        reactions: Math.max(0, world.reactionCount - reactionsBefore),
      };
    }

    if (measure === 'electric') {
      absorbed += damageOverlappingBarriers(amount);
      const rem = Math.max(0, amount - absorbed);
      const cs = rem > 1e-6 ? cellsInLocus(effLocus, (m, idx) => m !== EMPTY && world.charge[idx]! < 99) : [];
      if (cs.length === 0) {
        return {
          absorbed: clamp(absorbed, 0, amount),
          hitPos,
          reactions: Math.max(0, world.reactionCount - reactionsBefore),
        };
      }
      const weights = cs.map((c) => {
        const mt = world.mat[c.i]!;
        const prio =
          mt === METAL || mt === GUNPOWDER
            ? 3.2
            : mt === WATER || mt === BLOOD || mt === ACID
              ? 2.4
              : 0.45;
        return c.w * prio;
      });
      const shares = distribute(rem, weights);
      cs.forEach((c, k) => {
        const s = shares[k]!;
        const mt = world.mat[c.i]!;
        const chargeGain =
          mt === METAL
            ? 14.0
            : mt === GUNPOWDER
              ? 12.0
              : mt === WATER || mt === BLOOD || mt === ACID
                ? 12.5
                : 2.2;
        const room = Math.max(0, 100 - world.charge[c.i]!);
        const addC = Math.min(room, s * chargeGain);
        if (addC > 0) {
          world.charge[c.i] = world.charge[c.i]! + addC;
          const heatFactor = mt === WATER || mt === BLOOD || mt === ACID ? 3.6 : 0.9;
          world.temp[c.i] = clamp(world.temp[c.i]! + addC * heatFactor, -180, 2200);
          absorbed += Math.min(s, addC / chargeGain);
        }
      });
      if (cs[0]) hitPos = [(cs[0].cx + 0.5) * CELL, (cs[0].cy + 0.5) * CELL, 0];
      return {
        absorbed: clamp(absorbed, 0, amount),
        hitPos,
        reactions: Math.max(0, world.reactionCount - reactionsBefore),
      };
    }

    if (measure === 'kinetic') {
      absorbed += damageOverlappingBarriers(amount);
      const rem = Math.max(0, amount - absorbed);
      const cs = rem > 1e-6 ? cellsInLocus(effLocus, (m) => m !== EMPTY) : [];
      if (cs.length === 0) {
        return {
          absorbed: clamp(absorbed, 0, amount),
          hitPos,
          reactions: Math.max(0, world.reactionCount - reactionsBefore),
        };
      }
      const shares = distribute(rem, cs.map((c) => c.w));
      const dir = norm([effLocus.forward[0], effLocus.forward[1], 0], [1, 0, 0]);
      cs.forEach((c, k) => {
        const s = shares[k]!;
        const mt = world.mat[c.i]!;
        if (isSolidCell(mt)) {
          const dmg = Math.min(world.integ[c.i]!, s * 28);
          world.integ[c.i] = world.integ[c.i]! - dmg;
          absorbed += dmg / 28;
          if (world.integ[c.i]! <= 0) {
            world.mat[c.i] = mt === ICE ? WATER : mt === STONE ? SAND : EMPTY;
            world.crumbled++;
          }
        } else if (world.particles.length < MAX_PARTICLES) {
          const v = Math.min(85, Math.sqrt((2 * s * 60) / Math.max(1, MASS[mt]!)) / CELL);
          world.particles.push({
            x: c.cx + 0.5,
            y: c.cy + 0.5,
            vx: dir[0] * v,
            vy: dir[1] * v + 6,
            mat: mt,
            temp: world.temp[c.i]!,
          });
          world.mat[c.i] = EMPTY;
          world.life[c.i] = 0;
          absorbed += s;
        }
      });
      if (cs[0]) hitPos = [(cs[0].cx + 0.5) * CELL, (cs[0].cy + 0.5) * CELL, 0];
      return {
        absorbed: clamp(absorbed, 0, amount),
        hitPos,
        reactions: Math.max(0, world.reactionCount - reactionsBefore),
      };
    }

    if (measure === 'damage' || measure === 'cohesion' || measure === 'mana') {
      const pts = samplePointsInSpatialLocus(locus, CELL * 2, 2, 64);
      let rem = amount;
      const perPt = Math.max(4, amount / Math.max(1, pts.length));
      for (const pt of pts) {
        if (rem <= 0.25) break;
        const r = world.applyMeasure(pt[0] / CELL, pt[1] / CELL, 1.4, measure, Math.min(rem, perPt), {
          dirX: locus.forward[0],
          dirY: locus.forward[1],
        });
        if (r.absorbed > 0) {
          absorbed += r.absorbed;
          rem -= r.absorbed;
          hitPos = [pt[0], pt[1], 0];
        }
      }
      return {
        absorbed: clamp(absorbed, 0, amount),
        hitPos,
        reactions: Math.max(0, world.reactionCount - reactionsBefore),
      };
    }

    return { absorbed: 0, hitPos, reactions: 0 };
  };

  const applyTransmute: SpatialWorldDriver['applyTransmute'] = (locus, targetMeasure, amount) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, converted: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    if (isCircularLocus(locus)) {
      const rCells = Math.max(1.5, locusEffectiveRadius(locus, 0.9) / CELL);
      const res = world.transmuteCells(locus.pos[0] / CELL, locus.pos[1] / CELL, rCells, targetMeasure, amount);
      return { absorbed: clamp(res.absorbed, 0, amount), converted: res.converted, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    const isKineticPulverize = targetMeasure === 'kinetic';
    const matId = isKineticPulverize ? SAND : MEASURE_TO_MAT[targetMeasure];
    if (matId === undefined) return { absorbed: 0, converted: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    const costPerCell = 1.6;
    const cs = cellsInLocus(locus, (m) => (isKineticPulverize ? isSolidCell(m) : m !== EMPTY && m !== matId));
    const maxCount = Math.min(cs.length, Math.floor(amount / costPerCell));
    for (let k = 0; k < maxCount; k++) {
      world.set(cs[k]!.cx, cs[k]!.cy, matId);
    }
    if (isKineticPulverize && maxCount > 0) {
      world.crumbled += maxCount;
    }
    return {
      absorbed: clamp(maxCount * costPerCell, 0, amount),
      converted: maxCount,
      hitPos: cs[0] ? [(cs[0].cx + 0.5) * CELL, (cs[0].cy + 0.5) * CELL, 0] : [locus.pos[0], locus.pos[1], 0],
    };
  };

  const applyExcavate: SpatialWorldDriver['applyExcavate'] = (locus, _measure, amount, hardness) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, carved: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const worldHardnessScale = clamp(1.5 / Math.max(0.1, hardness), 0.25, 4.0);
    if (isCircularLocus(locus)) {
      const rCells = Math.max(1.5, locusEffectiveRadius(locus, 0.9) / CELL);
      const res = world.excavateCells(locus.pos[0] / CELL, locus.pos[1] / CELL, rCells, amount, worldHardnessScale);
      return {
        absorbed: clamp(res.absorbed, 0, amount),
        carved: res.carved,
        hitPos: res.hitPos ? [res.hitPos[0] * CELL, res.hitPos[1] * CELL, 0] : [locus.pos[0], locus.pos[1], 0],
      };
    }

    let rem = amount;
    let absorbed = 0;
    let carved = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    for (const c of cellsInLocus(locus, (m) => isSolidCell(m) || m === SAND || m === GUNPOWDER)) {
      if (rem <= 1e-6) break;
      const res = world.excavateCells(c.cx + 0.5, c.cy + 0.5, 0.6, rem, worldHardnessScale);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        carved += res.carved;
        if (res.hitPos) hitPos = [res.hitPos[0] * CELL, res.hitPos[1] * CELL, 0];
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), carved, hitPos };
  };

  const applyDispel: SpatialWorldDriver['applyDispel'] = (locus, _measure, amount, strength) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, dispelled: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const boost = clamp(strength / 10, 0.25, 3.0);
    if (isCircularLocus(locus)) {
      const rCells = Math.max(2, locusEffectiveRadius(locus, 1.5) / CELL);
      const res = world.dispelAt(locus.pos[0] / CELL, locus.pos[1] / CELL, rCells, amount * boost);
      return {
        absorbed: clamp(res.absorbed / boost, 0, amount),
        dispelled: res.dispelled,
        hitPos: [locus.pos[0], locus.pos[1], 0],
      };
    }

    let rem = amount * boost;
    let rawAbsorbed = 0;
    let dispelled = 0;
    for (const pt of samplePointsInSpatialLocus(locus, CELL * 2, 2, 64)) {
      if (rem <= 1e-6) break;
      const res = world.dispelAt(pt[0] / CELL, pt[1] / CELL, 1.5, rem);
      rawAbsorbed += res.absorbed;
      rem -= res.absorbed;
      dispelled += res.dispelled;
    }
    return {
      absorbed: clamp(rawAbsorbed / boost, 0, amount),
      dispelled,
      hitPos: [locus.pos[0], locus.pos[1], 0],
    };
  };

  const applyImbue: SpatialWorldDriver['applyImbue'] = (locus, reagent, amount, _duration) => {
    const matId = MEASURE_TO_MAT[reagent];
    if (matId === undefined || !(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    // Coat empty surface cells directly adjacent to solid/powder terrain inside the locus.
    const surfaceEmpty = cellsInLocus(locus, (m) => m === EMPTY || m === STEAM).filter(({ cx, cy }) => {
      for (const [dx, dy] of [[0, -1], [1, 0], [-1, 0], [0, 1]] as const) {
        if (!world.inside(cx + dx, cy + dy)) continue;
        const nm = world.mat[world.idx(cx + dx, cy + dy)]!;
        if (isSolidCell(nm) || nm === SAND) return true;
      }
      return false;
    });
    const costPerCell = 1.5;
    const count = Math.min(surfaceEmpty.length, Math.floor(amount / costPerCell));
    if (count <= 0) {
      return { absorbed: 0, count: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    for (let k = 0; k < count; k++) {
      world.set(surfaceEmpty[k]!.cx, surfaceEmpty[k]!.cy, matId);
    }
    return {
      absorbed: clamp(count * costPerCell, 0, amount),
      count,
      hitPos: [(surfaceEmpty[0]!.cx + 0.5) * CELL, (surfaceEmpty[0]!.cy + 0.5) * CELL, 0],
    };
  };

  const applyCatalyze: SpatialWorldDriver['applyCatalyze'] = (locus, _measure, amount, boost) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, reactions: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    if (isCircularLocus(locus)) {
      const rCells = Math.max(2, locusEffectiveRadius(locus, 1.5) / CELL);
      const res = world.catalyzeCells(locus.pos[0] / CELL, locus.pos[1] / CELL, rCells, boost, amount);
      return { absorbed: clamp(res.absorbed, 0, amount), reactions: res.reactions, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    let rem = amount;
    let absorbed = 0;
    let reactions = 0;
    let hitPos: Vec3 = [locus.pos[0], locus.pos[1], 0];
    for (const pt of samplePointsInSpatialLocus(locus, CELL * 3, 2, 48)) {
      if (rem <= 0.5) break;
      const res = world.catalyzeCells(pt[0] / CELL, pt[1] / CELL, 1.8, boost, rem);
      if (res.absorbed > 0) {
        absorbed += res.absorbed;
        rem -= res.absorbed;
        reactions += res.reactions;
        hitPos = [pt[0], pt[1], 0];
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), reactions, hitPos };
  };

  const applyDistill: SpatialWorldDriver['applyDistill'] = (locus, measure, amount, purity) => {
    const matId = MEASURE_TO_MAT[measure];
    if (
      matId === undefined ||
      !(amount > 0) ||
      !(matId === WATER || matId === OIL || matId === ACID || matId === POISON || matId === SLIME || matId === BLOOD)
    ) {
      return { absorbed: 0, refined: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    const pScale = clamp(purity, 0.25, 5.0);
    const matching = cellsInLocus(locus, (m) => m === matId);
    if (matching.length === 0) {
      return { absorbed: 0, refined: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }

    let rem = amount;
    let absorbed = 0;
    let refined = 0;
    let hitPos: Vec3 = [(matching[0]!.cx + 0.5) * CELL, (matching[0]!.cy + 0.5) * CELL, 0];
    const capLife = clamp(4 * pScale, 4, 14);

    for (const c of matching) {
      if (rem < 0.8) break;
      // Concentrate / refine existing reagent pool cells honestly up to purity cap.
      const room = Math.max(0, capLife - world.life[c.i]!);
      if (room > 0.2) {
        const gain = Math.min(room, rem / 1.5);
        world.life[c.i] = world.life[c.i]! + gain;
        const spent = Math.min(rem, gain * 1.5);
        rem -= spent;
        absorbed += spent;
        refined++;
      }
      // Purify adjacent mixed fluid/sand/steam impurities into the distilled reagent.
      for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
        if (rem < 1.5) break;
        const nx = c.cx + dx;
        const ny = c.cy + dy;
        if (!world.inside(nx, ny)) continue;
        const nm = world.mat[world.idx(nx, ny)]!;
        if (
          nm !== matId &&
          (nm === WATER ||
            nm === SAND ||
            nm === STEAM ||
            nm === SLIME ||
            nm === BLOOD ||
            nm === OIL ||
            nm === POISON)
        ) {
          world.set(nx, ny, matId);
          world.life[world.idx(nx, ny)] = Math.min(capLife, 2 * pScale);
          rem -= 1.5;
          absorbed += 1.5;
          refined++;
          hitPos = [(nx + 0.5) * CELL, (ny + 0.5) * CELL, 0];
        }
      }
    }

    return { absorbed: clamp(absorbed, 0, amount), refined, hitPos };
  };

  const applyAlloy: SpatialWorldDriver['applyAlloy'] = (locus, measure, amount, temper) => {
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, hardened: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const mult = clamp(1 + temper * 0.25, 1.1, 2.5);
    const cs = cellsInLocus(locus, (m) => isSolidCell(m) || m === SAND || m === LAVA);
    if (cs.length === 0) {
      return { absorbed: 0, hardened: 0, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    let rem = amount;
    let absorbed = 0;
    let hardened = 0;
    let hitPos: Vec3 = [(cs[0]!.cx + 0.5) * CELL, (cs[0]!.cy + 0.5) * CELL, 0];

    for (const c of cs) {
      if (rem < 1.5) break;
      const m = world.mat[c.i]!;
      if (m === SAND) {
        world.set(c.cx, c.cy, STONE);
        rem -= 2.0;
        absorbed += 2.0;
        hardened++;
      } else if ((m === STONE || m === LAVA) && (measure === 'metal' || measure === 'lava')) {
        world.set(c.cx, c.cy, METAL);
        rem -= 2.5;
        absorbed += 2.5;
        hardened++;
      } else if (isSolidCell(m)) {
        const cap = (SOLID_BASE_INTEG[m] ?? 200) * mult;
        const room = Math.max(0, cap - world.integ[c.i]!);
        if (room > 5) {
          const addI = Math.min(room, rem * 45);
          world.integ[c.i] = world.integ[c.i]! + addI;
          const spent = Math.min(rem, addI / 45);
          rem -= spent;
          absorbed += spent;
          hardened++;
        }
      }
    }

    return { absorbed: clamp(absorbed, 0, amount), hardened, hitPos };
  };

  const applyTeleport: SpatialWorldDriver['applyTeleport'] = (
    _entityId,
    origin,
    targetPos,
    maxRange,
    amount,
  ) => {
    if (!(amount > 0) || !(maxRange > 0)) {
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], 0] };
    }
    const d = Math.hypot(targetPos[0] - origin[0], targetPos[1] - origin[1]);
    if (d > maxRange + 1e-6 || d < CELL) {
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], 0] };
    }
    const ocx = Math.floor(origin[0] / CELL);
    const ocy = Math.floor(origin[1] / CELL);
    const tcx = Math.floor(targetPos[0] / CELL);
    const tcy = Math.floor(targetPos[1] / CELL);
    const costPerCell = 1.5;
    let rem = amount;
    let movedCount = 0;

    for (let dy = -2; dy <= 2 && rem >= costPerCell; dy++) {
      for (let dx = -2; dx <= 2 && rem >= costPerCell; dx++) {
        if (dx * dx + dy * dy > 5) continue;
        const sx = ocx + dx;
        const sy = ocy + dy;
        const tx = tcx + dx;
        const ty = tcy + dy;
        if (!world.inside(sx, sy) || !world.inside(tx, ty)) continue;
        const si = world.idx(sx, sy);
        const ti = world.idx(tx, ty);
        const sm = world.mat[si]!;
        if (sm === EMPTY || sm === STEAM || sm === FIRE) continue;
        if (world.mat[ti] !== EMPTY) continue;
        world.mat[ti] = sm;
        world.temp[ti] = world.temp[si]!;
        world.charge[ti] = world.charge[si]!;
        world.integ[ti] = world.integ[si]!;
        world.life[ti] = world.life[si]!;
        world.mat[si] = EMPTY;
        world.life[si] = 0;
        rem -= costPerCell;
        movedCount++;
      }
    }

    if (movedCount === 0) {
      return { absorbed: 0, moved: false, newPos: [origin[0], origin[1], 0] };
    }
    return {
      absorbed: clamp(movedCount * costPerCell, 0, amount),
      moved: true,
      newPos: [targetPos[0], targetPos[1], 0],
    };
  };

  const applySwap: SpatialWorldDriver['applySwap'] = (
    _sourceEntityId,
    _targetEntityId,
    maxRange,
    amount,
  ) => {
    if (!(amount > 0) || !(maxRange > 0)) {
      return { absorbed: 0, swapped: false, posA: [0, 0, 0], posB: [0, 0, 0] };
    }
    // Locate candidate granular/fluid patches across the cellular arena.
    const patches: Array<{ cx: number; cy: number; domMat: number; count: number }> = [];
    const step = 4;
    for (let cy = 4; cy < world.h - 2; cy += step) {
      for (let cx = 4; cx < world.w - 4; cx += step) {
        let count = 0;
        let domMat = EMPTY;
        for (let dy = -1; dy <= 1; dy++) {
          for (let dx = -1; dx <= 1; dx++) {
            const m = world.mat[world.idx(cx + dx, cy + dy)]!;
            if (isFluidOrPowder(m)) {
              count++;
              if (domMat === EMPTY) domMat = m;
            }
          }
        }
        if (count >= 3 && domMat !== EMPTY) {
          patches.push({ cx, cy, domMat, count });
        }
      }
    }
    if (patches.length < 2) {
      return { absorbed: 0, swapped: false, posA: [0, 0, 0], posB: [0, 0, 0] };
    }

    // Prefer swapping two patches of different movable materials separated by 1.0m..maxRange.
    let bestA: (typeof patches)[number] | undefined;
    let bestB: (typeof patches)[number] | undefined;
    let bestScore = -Infinity;
    for (let i = 0; i < patches.length; i++) {
      const a = patches[i]!;
      for (let j = i + 1; j < patches.length; j++) {
        const b = patches[j]!;
        const dMeters = Math.hypot(a.cx - b.cx, a.cy - b.cy) * CELL;
        if (dMeters < 1.0 || dMeters > maxRange) continue;
        const diffBonus = a.domMat !== b.domMat ? 1000 : 0;
        const score = diffBonus + (a.count + b.count) - dMeters * 2;
        if (score > bestScore) {
          bestScore = score;
          bestA = a;
          bestB = b;
        }
      }
    }
    if (!bestA || !bestB) {
      return { absorbed: 0, swapped: false, posA: [0, 0, 0], posB: [0, 0, 0] };
    }

    const costPerCell = 1.5;
    let rem = amount;
    let swappedCount = 0;
    for (let dy = -2; dy <= 2 && rem >= costPerCell; dy++) {
      for (let dx = -2; dx <= 2 && rem >= costPerCell; dx++) {
        if (dx * dx + dy * dy > 5) continue;
        const ax = bestA.cx + dx;
        const ay = bestA.cy + dy;
        const bx = bestB.cx + dx;
        const by = bestB.cy + dy;
        if (!world.inside(ax, ay) || !world.inside(bx, by)) continue;
        const ai = world.idx(ax, ay);
        const bi = world.idx(bx, by);
        const ma = world.mat[ai]!;
        const mb = world.mat[bi]!;
        if (isSolidCell(ma) || isSolidCell(mb)) continue;
        if (ma === EMPTY && mb === EMPTY) continue;
        if (ma === mb && Math.abs(world.temp[ai]! - world.temp[bi]!) < 1) continue;
        world.mat[ai] = mb;
        world.mat[bi] = ma;
        const ta = world.temp[ai]!;
        world.temp[ai] = world.temp[bi]!;
        world.temp[bi] = ta;
        const ca = world.charge[ai]!;
        world.charge[ai] = world.charge[bi]!;
        world.charge[bi] = ca;
        const ia = world.integ[ai]!;
        world.integ[ai] = world.integ[bi]!;
        world.integ[bi] = ia;
        const la = world.life[ai]!;
        world.life[ai] = world.life[bi]!;
        world.life[bi] = la;
        rem -= costPerCell;
        swappedCount++;
      }
    }

    const posA: Vec3 = [(bestA.cx + 0.5) * CELL, (bestA.cy + 0.5) * CELL, 0];
    const posB: Vec3 = [(bestB.cx + 0.5) * CELL, (bestB.cy + 0.5) * CELL, 0];
    if (swappedCount === 0) {
      return { absorbed: 0, swapped: false, posA, posB };
    }
    return {
      absorbed: clamp(swappedCount * costPerCell, 0, amount),
      swapped: true,
      posA,
      posB,
    };
  };

  const applyLaunch: SpatialWorldDriver['applyLaunch'] = (locus, _measure, amount, impulseScale) => {
    if (!(amount > 0) || !(impulseScale > 0)) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const cs = cellsInLocus(locus, (m) => isFluidOrPowder(m));
    if (cs.length === 0 || world.particles.length >= MAX_PARTICLES) {
      return { absorbed: 0, launched: false, hitPos: [locus.pos[0], locus.pos[1], 0] };
    }
    const dir = norm([locus.forward[0], locus.forward[1], 0], [1, 0, 0]);
    const shares = distribute(amount, cs.map((c) => c.w));
    let absorbed = 0;
    let launchedAny = false;

    for (let k = 0; k < cs.length; k++) {
      if (world.particles.length >= MAX_PARTICLES) break;
      const c = cs[k]!;
      const s = shares[k]!;
      const m = world.mat[c.i]!;
      const v = clamp(Math.sqrt((2 * s * impulseScale * 18) / Math.max(1, MASS[m]!)) / CELL, 4, 95);
      world.particles.push({
        x: c.cx + 0.5,
        y: c.cy + 0.5,
        vx: dir[0] * v,
        vy: dir[1] * v + 4,
        mat: m,
        temp: world.temp[c.i]!,
      });
      world.mat[c.i] = EMPTY;
      world.life[c.i] = 0;
      absorbed += s;
      launchedAny = true;
    }

    return {
      absorbed: clamp(absorbed, 0, amount),
      launched: launchedAny,
      hitPos: cs[0] ? [(cs[0].cx + 0.5) * CELL, (cs[0].cy + 0.5) * CELL, 0] : [locus.pos[0], locus.pos[1], 0],
    };
  };

  const setBarrier: SpatialWorldDriver['setBarrier'] = (channelId, locus, measure, strength) => {
    const hp = Math.max(1, strength);
    const effLocus = normalizeSideViewLocus(locus, true);
    if (effLocus.shape?.kind === 'wall') {
      const { side } = makeSpatialFrame(effLocus.forward, DEFAULT_NORMAL, 2);
      const hw = Math.max(0.25, effLocus.shape.width * 0.5);
      const p1 = addScaled(effLocus.pos, side, -hw);
      const p2 = addScaled(effLocus.pos, side, hw);
      const minY = Math.min(p1[1], p2[1]);
      const liftY = minY < 0 ? -minY : 0;
      const y1 = p1[1] + liftY;
      const y2 = p2[1] + liftY;
      const liftedLocus: SpatialLocusData = {
        ...effLocus,
        pos: [0.5 * (p1[0] + p2[0]), 0.5 * (y1 + y2), 0],
      };
      world.setBarrier(channelId, {
        channelId,
        x: p1[0] / CELL,
        y: y1 / CELL,
        x2: p2[0] / CELL,
        y2: y2 / CELL,
        radius: Math.max(1, (effLocus.shape.thickness * 0.5) / CELL),
        hp,
        maxHp: hp,
        element: measure,
        locus: liftedLocus,
      });
      return;
    }
    world.setBarrier(channelId, {
      channelId,
      x: effLocus.pos[0] / CELL,
      y: effLocus.pos[1] / CELL,
      radius: Math.max(1.5, locusEffectiveRadius(effLocus, 1.0) / CELL),
      hp,
      maxHp: hp,
      element: measure,
      locus: effLocus,
    });
  };

  const updateBarrier: SpatialWorldDriver['updateBarrier'] = (channelId, locus, strength) => {
    const bar = world.barriers.get(channelId);
    if (!bar) return; // Never resurrect a shattered barrier.
    const effLocus = normalizeSideViewLocus(locus, true);
    if (effLocus.shape?.kind === 'wall') {
      const { side } = makeSpatialFrame(effLocus.forward, DEFAULT_NORMAL, 2);
      const hw = Math.max(0.25, effLocus.shape.width * 0.5);
      const p1 = addScaled(effLocus.pos, side, -hw);
      const p2 = addScaled(effLocus.pos, side, hw);
      const minY = Math.min(p1[1], p2[1]);
      const liftY = minY < 0 ? -minY : 0;
      bar.x = p1[0] / CELL;
      bar.y = (p1[1] + liftY) / CELL;
      bar.x2 = p2[0] / CELL;
      bar.y2 = (p2[1] + liftY) / CELL;
      bar.radius = Math.max(1, (effLocus.shape.thickness * 0.5) / CELL);
      bar.locus = {
        ...effLocus,
        pos: [0.5 * (bar.x + bar.x2) * CELL, 0.5 * (bar.y + bar.y2) * CELL, 0],
      };
    } else {
      bar.x = effLocus.pos[0] / CELL;
      bar.y = effLocus.pos[1] / CELL;
      bar.radius = Math.max(1.5, locusEffectiveRadius(effLocus, bar.radius * CELL) / CELL);
      bar.locus = {
        ...effLocus,
        pos: [bar.x * CELL, bar.y * CELL, 0],
      };
    }
    if (strength > bar.maxHp) bar.maxHp = strength;
    bar.hp = Math.min(bar.hp, bar.maxHp);
  };

  const removeBarrier = (channelId: number): void => {
    world.removeBarrier(channelId);
  };

  const drainBrokenBarriers = (): number[] => world.drainBrokenBarriers();

  const setField: SpatialWorldDriver['setField'] = (channelId, kind, locus, _measure, value) => {
    fieldKinds.set(channelId, kind);
    const effLocus = normalizeSideViewLocus(locus, true);
    const innerRadius =
      effLocus.shape?.kind === 'ring' ? Math.max(0, effLocus.shape.innerRadius / CELL) : 0;
    world.setField(channelId, {
      kind,
      x: effLocus.pos[0] / CELL,
      y: effLocus.pos[1] / CELL,
      radius: Math.max(2, locusEffectiveRadius(effLocus, 1.5) / CELL),
      ...(innerRadius > 0 ? { innerRadius } : {}),
      strength: calibrateFieldStrength(kind, value),
      dirX: effLocus.forward[0],
      dirY: effLocus.forward[1],
      locus: effLocus,
    });
  };

  const updateField: SpatialWorldDriver['updateField'] = (channelId, locus, value) => {
    const kind = fieldKinds.get(channelId);
    const existing = world.fields.get(channelId);
    if (!kind || !existing) return;
    const effLocus = normalizeSideViewLocus(locus, true);
    existing.x = effLocus.pos[0] / CELL;
    existing.y = effLocus.pos[1] / CELL;
    existing.radius = Math.max(2, locusEffectiveRadius(effLocus, existing.radius * CELL) / CELL);
    existing.innerRadius =
      effLocus.shape?.kind === 'ring' ? Math.max(0, effLocus.shape.innerRadius / CELL) : 0;
    existing.strength = calibrateFieldStrength(kind, value);
    existing.dirX = effLocus.forward[0];
    existing.dirY = effLocus.forward[1];
    existing.locus = effLocus;
  };

  const removeField = (channelId: number): void => {
    fieldKinds.delete(channelId);
    world.removeField(channelId);
  };

  const setTether: SpatialWorldDriver['setTether'] = (
    channelId,
    fromPos,
    toPos,
    _fromEntityId,
    _toEntityId,
    _measure,
    stiffness,
    maxLength,
  ) => {
    world.setTether(channelId, {
      ax: fromPos[0] / CELL,
      ay: fromPos[1] / CELL,
      bx: toPos[0] / CELL,
      by: toPos[1] / CELL,
      restLength: Math.max(1, dist(fromPos, toPos) / CELL),
      stiffness: Math.max(0.5, stiffness),
      damping: Math.sqrt(Math.max(1, stiffness)) * 2,
    });
    tetherMaxLen.set(channelId, Math.max(0.5, maxLength));
  };

  const removeTether = (channelId: number): void => {
    tetherMaxLen.delete(channelId);
    world.removeTether(channelId);
  };

  const isTetherSnapped = (channelId: number): boolean => !world.tethers.has(channelId);

  return {
    name: 'sand',
    dims: 2,
    gravity: GRAVITY,
    up: UP,
    defaultNormal: DEFAULT_NORMAL,
    nativeMeasures: SAND_NATIVE_MEASURES,
    nativeConcepts: SAND_NATIVE_CONCEPTS,
    step: (dt) => world.step(dt),
    getEntities,
    getEntity,
    getCasterEntity,
    getBounds,
    raycast,
    projectToSurface,
    querySubstance,
    applyManifest,
    applyTransmute,
    applyExcavate,
    applyDispel,
    applyImbue,
    applyCatalyze,
    applyDistill,
    applyAlloy,
    applyTeleport,
    applySwap,
    applyLaunch,
    setBarrier,
    updateBarrier,
    removeBarrier,
    drainBrokenBarriers,
    setField,
    updateField,
    removeField,
    setTether,
    removeTether,
    isTetherSnapped,
  };
}
