/**
 * 2D Falling-Sand Cellular Automata & Alchemy World (`worlds/sand/world.ts`).
 *
 * Authentic cellular physics & chemistry backing OGMR v1.0.0:
 * - 16 distinct cell materials (`EMPTY`, `SAND`, `WATER`, `STONE`, `STEAM`, `ICE`, `WOOD`,
 *   `METAL`, `OIL`, `LAVA`, `ACID`, `GUNPOWDER`, `POISON`, `SLIME`, `BLOOD`, `FIRE`).
 * - Continuous thermal field (`temp: Float32Array`, ambient 20 C) and electrical conduction
 *   field (`charge: Float32Array` across `METAL`, `WATER`, `BLOOD`, `ACID`).
 * - Density-ordered fluid flow (`OIL` floats on `WATER`, viscous `SLIME`/`LAVA`), phase
 *   transitions (`WATER <-> STEAM`, `WATER <-> ICE`), lava+water -> stone+steam, oil & wood
 *   combustion, gunpowder chain explosions, and finite self-consuming acid dissolution.
 * - Real persistent force/status fields (`attract`, `repel`, `vortex`, `levitate`,
 *   `accelerate`, `damp`, `weaken`, `anchor`, `cloak`), physical force barriers blocking
 *   cells & particles (pushing broken channel IDs to `brokenBarriers`), and spring tethers.
 * - All spatial coordinates `(x, y, radius)` on `SandWorld` methods are in cell units
 *   (`[0..w] x [0..h]`, where `1 cell = CELL = 0.25 m`).
 */
import type { SpatialLocusData } from '../../kits/locus.ts';
import { pointInSpatialLocus } from '../../kits/physical-shapes.ts';
import { clamp, Rng } from '../../kits/util.ts';

export const CELL = 0.25; // metres per cell
export const AMBIENT_TEMP = 20; // deg C

export const EMPTY = 0;
/** Compatibility alias for `EMPTY`. */
export const AIR = EMPTY;
export const SAND = 1;
export const WATER = 2;
export const STONE = 3;
export const STEAM = 4;
export const ICE = 5;
export const WOOD = 6;
export const METAL = 7;
export const OIL = 8;
export const LAVA = 9;
export const ACID = 10;
export const GUNPOWDER = 11;
export const POISON = 12;
export const SLIME = 13;
export const BLOOD = 14;
export const FIRE = 15;

export const MATERIAL_COUNT = 16;

export const MATERIAL_NAMES = [
  'empty',
  'sand',
  'water',
  'stone',
  'steam',
  'ice',
  'wood',
  'metal',
  'oil',
  'lava',
  'acid',
  'gunpowder',
  'poison',
  'slime',
  'blood',
  'fire',
] as const;

/** Heat capacity per cell (J/K) indexed by material ID 0..15. */
export const CAPACITY = [
  19,    // 0 EMPTY
  21000, // 1 SAND
  65000, // 2 WATER
  33000, // 3 STONE
  12,    // 4 STEAM
  30000, // 5 ICE
  22000, // 6 WOOD
  38000, // 7 METAL
  28000, // 8 OIL
  42000, // 9 LAVA
  48000, // 10 ACID
  18000, // 11 GUNPOWDER
  52000, // 12 POISON
  58000, // 13 SLIME
  62000, // 14 BLOOD
  14,    // 15 FIRE
] as const;

/** Mass per cell (kg) indexed by material ID 0..15. */
export const MASS = [
  0.02, // 0 EMPTY
  25.0, // 1 SAND
  15.6, // 2 WATER
  40.6, // 3 STONE
  0.01, // 4 STEAM
  14.4, // 5 ICE
  11.5, // 6 WOOD
  78.0, // 7 METAL
  12.8, // 8 OIL (lighter than water -> floats!)
  34.0, // 9 LAVA
  17.0, // 10 ACID
  19.5, // 11 GUNPOWDER
  16.0, // 12 POISON
  18.5, // 13 SLIME
  16.4, // 14 BLOOD
  0.01, // 15 FIRE
] as const;

const MATERIAL_INTEGRITY = [
  0,   // EMPTY
  0,   // SAND
  0,   // WATER
  400, // STONE
  0,   // STEAM
  140, // ICE
  180, // WOOD
  700, // METAL
  0,   // OIL
  0,   // LAVA
  0,   // ACID
  0,   // GUNPOWDER
  0,   // POISON
  0,   // SLIME
  0,   // BLOOD
  0,   // FIRE
] as const;

const MATERIAL_HARDNESS = [
  0,    // EMPTY
  0.25, // SAND
  0.1,  // WATER
  1.1,  // STONE
  0,    // STEAM
  0.45, // ICE
  0.55, // WOOD
  1.75, // METAL
  0.1,  // OIL
  0.2,  // LAVA
  0.1,  // ACID
  0.25, // GUNPOWDER
  0.1,  // POISON
  0.15, // SLIME
  0.1,  // BLOOD
  0,    // FIRE
] as const;

/** Fluid/powder density rank for sinking/floating swaps (higher sinks beneath lower). */
const DENSITY_RANK = [
  0, // EMPTY
  6, // SAND
  3, // WATER
  9, // STONE (solid)
  0, // STEAM
  9, // ICE (solid)
  9, // WOOD (solid)
  9, // METAL (solid)
  2, // OIL (floats on WATER!)
  5, // LAVA
  3, // ACID
  6, // GUNPOWDER
  3, // POISON
  4, // SLIME
  3, // BLOOD
  0, // FIRE
] as const;

const THERMAL_COND = [
  0.05, // EMPTY
  0.12, // SAND
  0.18, // WATER
  0.06, // STONE (natural rock insulator around lava crucibles)
  0.08, // STEAM
  0.16, // ICE
  0.07, // WOOD
  0.38, // METAL
  0.10, // OIL
  0.22, // LAVA
  0.15, // ACID
  0.10, // GUNPOWDER
  0.15, // POISON
  0.12, // SLIME
  0.17, // BLOOD
  0.20, // FIRE
] as const;

const ELEC_COND = [
  0,    // EMPTY
  0.02, // SAND
  0.42, // WATER
  0.02, // STONE
  0.04, // STEAM
  0.05, // ICE
  0.01, // WOOD
  0.96, // METAL (high-conductivity bridge/wire)
  0.01, // OIL
  0.12, // LAVA
  0.32, // ACID
  0.28, // GUNPOWDER (spark-sensitive conductive grains)
  0.22, // POISON
  0.14, // SLIME
  0.40, // BLOOD
  0.05, // FIRE
] as const;

export type FieldKind =
  | 'attract'
  | 'repel'
  | 'vortex'
  | 'levitate'
  | 'accelerate'
  | 'damp'
  | 'weaken'
  | 'anchor'
  | 'cloak';

export interface SandParticle {
  x: number;
  y: number;
  vx: number;
  vy: number;
  mat: number;
  temp: number;
}

/** Alias retained for clean interoperability. */
export type Particle = SandParticle;

export interface Zone {
  id: number;
  x: number;
  y: number;
  r: number;
  value: number;
}

export interface SandField {
  id: number;
  kind: FieldKind;
  x: number;
  y: number;
  radius: number;
  innerRadius?: number;
  strength: number;
  dirX?: number;
  dirY?: number;
  locus?: SpatialLocusData;
}

export interface SandBarrier {
  id: number;
  channelId: number;
  x: number;
  y: number;
  radius: number;
  hp: number;
  maxHp: number;
  element: string;
  x2?: number;
  y2?: number;
  locus?: SpatialLocusData;
}

export interface SandTether {
  id: number;
  ax: number;
  ay: number;
  bx: number;
  by: number;
  restLength: number;
  stiffness: number;
  damping: number;
}

export interface ReactionCallout {
  /** World X in metres (`cellX * CELL`). */
  x: number;
  /** World Y in metres (`cellY * CELL`). */
  y: number;
  text: string;
  color: string;
  ttl: number;
}

export interface SandRaycastHit {
  kind: 'cell' | 'barrier' | 'boundary';
  x: number;
  y: number;
  nx: number;
  ny: number;
  dist: number;
  mat?: number;
  barrierId?: number;
  cell?: [number, number];
}

export interface SandMeasureOpts {
  dirX?: number;
  dirY?: number;
  falloff?: number;
}

const MAX_PARTICLES = 2400;
const MAX_DETONATIONS_PER_STEP = 24;

const MEASURE_TO_MAT: Record<string, number> = {
  sand: SAND,
  water: WATER,
  stone: STONE,
  steam: STEAM,
  ice: ICE,
  wood: WOOD,
  metal: METAL,
  oil: OIL,
  lava: LAVA,
  acid: ACID,
  gunpowder: GUNPOWDER,
  poison: POISON,
  slime: SLIME,
  blood: BLOOD,
  fire: FIRE,
};

const SUPPORTED_MEASURES = new Set<string>([
  'mana',
  'kinetic',
  'damage',
  'cohesion',
  'heat',
  'frost',
  'electric',
  'electricity',
  'radiance',
  'stone',
  'water',
  'ice',
  'wood',
  'metal',
  'oil',
  'lava',
  'acid',
  'poison',
  'gunpowder',
  'blood',
  'slime',
  'sand',
]);

function normalizeMeasure(measure: string): string {
  if (measure === 'electricity') return 'electric';
  return measure;
}

function resolveMaterialId(material: number | string): number | null {
  if (typeof material === 'number') {
    const id = Math.floor(material);
    return id >= 0 && id < MATERIAL_COUNT ? id : null;
  }
  const m = normalizeMeasure(material.toLowerCase());
  const id = MEASURE_TO_MAT[m];
  return id !== undefined ? id : null;
}

function isSolid(m: number): boolean {
  return m === STONE || m === WOOD || m === METAL || m === ICE;
}

function isLiquid(m: number): boolean {
  return (
    m === WATER ||
    m === OIL ||
    m === LAVA ||
    m === ACID ||
    m === POISON ||
    m === SLIME ||
    m === BLOOD
  );
}

function isPowder(m: number): boolean {
  return m === SAND || m === GUNPOWDER;
}

function isGas(m: number): boolean {
  return m === STEAM || m === FIRE;
}

function isMovable(m: number): boolean {
  return isPowder(m) || isLiquid(m) || isGas(m);
}

function cloneLocus(loc: SpatialLocusData): SpatialLocusData {
  return {
    ...loc,
    pos: [loc.pos[0], loc.pos[1], loc.pos[2]],
    forward: [loc.forward[0], loc.forward[1], loc.forward[2]],
    normal: [loc.normal[0], loc.normal[1], loc.normal[2]],
    ...(loc.shape ? { shape: { ...loc.shape } } : {}),
    ...(loc.pairPos ? { pairPos: [loc.pairPos[0], loc.pairPos[1], loc.pairPos[2]] } : {}),
  };
}

function isNonDiskShape(loc: SpatialLocusData | undefined): boolean {
  const s = loc?.shape;
  if (!s || s.kind === 'point') return false;
  if (s.kind === 'polygon') {
    const sides = Math.floor(s.sides);
    return sides >= 3 && sides < 16;
  }
  return true;
}

function pointInConeSectorSand(
  bar: SandBarrier,
  cx: number,
  cy: number,
  padCells = 0,
  angleTol = 0.08,
): boolean {
  const shape = bar.locus?.shape;
  if (!bar.locus || shape?.kind !== 'cone') return false;
  const dx = cx - bar.x;
  const dy = cy - bar.y;
  const d = Math.hypot(dx, dy);
  if (d > shape.range / CELL + padCells + 1e-6) return false;
  if (d <= 0.6) return false;
  const fx = bar.locus.forward[0];
  const fy = bar.locus.forward[1];
  const fl = Math.hypot(fx, fy) || 1;
  const cosTheta = clamp((dx * (fx / fl) + dy * (fy / fl)) / d, -1, 1);
  const halfAngle = clamp(shape.angle * 0.5, 0, Math.PI);
  return Math.acos(cosTheta) <= halfAngle + angleTol;
}

function barrierDistSand(bar: SandBarrier, cx: number, cy: number): number {
  if (bar.x2 !== undefined && bar.y2 !== undefined) {
    return pointToSegmentDist(cx, cy, bar.x, bar.y, bar.x2, bar.y2);
  }
  return Math.hypot(bar.x - cx, bar.y - cy);
}

function pointInBarrierShapeSand(bar: SandBarrier, cx: number, cy: number, padCells = 0): boolean {
  if (bar.x2 !== undefined && bar.y2 !== undefined) {
    return pointToSegmentDist(cx, cy, bar.x, bar.y, bar.x2, bar.y2) <= Math.max(0.85, bar.radius) + padCells;
  }
  if (bar.locus?.shape?.kind === 'cone') {
    return pointInConeSectorSand(bar, cx, cy, padCells, padCells > 0 ? 0.12 : 0.02);
  }
  if (isNonDiskShape(bar.locus) && bar.locus) {
    return pointInSpatialLocus([cx * CELL, cy * CELL, 0], bar.locus, 2, padCells * CELL).inside;
  }
  return Math.hypot(cx - bar.x, cy - bar.y) <= bar.radius + padCells;
}

function pointToSegmentDist(
  px: number,
  py: number,
  x1: number,
  y1: number,
  x2: number,
  y2: number,
): number {
  const dx = x2 - x1;
  const dy = y2 - y1;
  const lenSq = dx * dx + dy * dy;
  if (lenSq < 1e-12) return Math.hypot(px - x1, py - y1);
  const t = clamp(((px - x1) * dx + (py - y1) * dy) / lenSq, 0, 1);
  return Math.hypot(px - (x1 + t * dx), py - (y1 + t * dy));
}

export class SandWorld {
  readonly w: number;
  readonly h: number;
  readonly mat: Uint8Array;
  readonly temp: Float32Array;
  readonly charge: Float32Array;
  readonly integ: Float32Array;
  readonly life: Float32Array;
  readonly particles: SandParticle[] = [];
  readonly zones: Zone[] = [];
  readonly fields = new Map<number, SandField>();
  readonly barriers = new Map<number, SandBarrier>();
  readonly tethers = new Map<number, SandTether>();
  readonly brokenBarriers: number[] = [];
  readonly reactionLog: ReactionCallout[] = [];
  readonly g = 9.81 / CELL; // cells/s^2
  t = 0;
  crumbled = 0;
  reactionCount = 0;
  phaseChanges = 0;
  detonations = 0;
  barriersBrokenCount = 0;
  private readonly rng: Rng;
  private readonly tempScratch: Float32Array;
  private readonly chargeScratch: Float32Array;
  private readonly moved: Uint8Array;

  constructor(w = 120, h = 64, seed = 7) {
    this.w = Math.max(8, Math.floor(w));
    this.h = Math.max(8, Math.floor(h));
    const n = this.w * this.h;
    this.mat = new Uint8Array(n);
    this.temp = new Float32Array(n);
    this.temp.fill(AMBIENT_TEMP);
    this.charge = new Float32Array(n);
    this.integ = new Float32Array(n);
    this.life = new Float32Array(n);
    this.tempScratch = new Float32Array(n);
    this.chargeScratch = new Float32Array(n);
    this.moved = new Uint8Array(n);
    this.rng = new Rng(seed);
  }

  idx(x: number, y: number): number {
    return y * this.w + x;
  }

  inside(x: number, y: number): boolean {
    return x >= 0 && y >= 0 && x < this.w && y < this.h;
  }

  get(x: number, y: number): number {
    return this.inside(x, y) ? this.mat[this.idx(x, y)]! : STONE;
  }

  set(x: number, y: number, m: number): void {
    if (!this.inside(x, y)) return;
    const i = this.idx(x, y);
    const matId = m >= 0 && m < MATERIAL_COUNT ? m : EMPTY;
    this.mat[i] = matId;
    this.integ[i] = MATERIAL_INTEGRITY[matId]!;
    this.charge[i] = 0;
    if (matId === ICE) {
      this.temp[i] = -18;
      this.life[i] = 0;
    } else if (matId === LAVA) {
      this.temp[i] = 950;
      this.life[i] = 0;
    } else if (matId === FIRE) {
      this.temp[i] = 460;
      this.life[i] = 1.6;
    } else if (matId === STEAM) {
      this.temp[i] = 115;
      this.life[i] = 4.5;
    } else if (matId === ACID) {
      this.temp[i] = AMBIENT_TEMP;
      this.life[i] = 4.0;
    } else if (matId !== EMPTY) {
      this.temp[i] = AMBIENT_TEMP;
      this.life[i] = 0;
    } else {
      this.life[i] = 0;
    }
  }

  fill(x0: number, y0: number, x1: number, y1: number, m: number): void {
    const lx = Math.max(0, Math.min(x0, x1));
    const hx = Math.min(this.w - 1, Math.max(x0, x1));
    const ly = Math.max(0, Math.min(y0, y1));
    const hy = Math.min(this.h - 1, Math.max(y0, y1));
    for (let y = ly; y <= hy; y++) {
      for (let x = lx; x <= hx; x++) {
        this.set(x, y, m);
      }
    }
  }

  count(m: number): number {
    let n = 0;
    for (let i = 0; i < this.mat.length; i++) {
      if (this.mat[i] === m) n++;
    }
    return n;
  }

  private pushCallout(cellX: number, cellY: number, text: string, color: string, ttl = 1.6): void {
    const x = cellX * CELL;
    const y = cellY * CELL;
    for (let i = this.reactionLog.length - 1; i >= 0; i--) {
      const prev = this.reactionLog[i]!;
      if (prev.text === text && Math.hypot(prev.x - x, prev.y - y) < 1.6 && prev.ttl > ttl * 0.55) {
        prev.ttl = Math.max(prev.ttl, ttl);
        return;
      }
    }
    this.reactionLog.push({ x, y, text, color, ttl });
    if (this.reactionLog.length > 24) {
      this.reactionLog.shift();
    }
  }

  /**
   * Sculpt the default Cross-Section Cellular Alchemy Terrarium (`w = 120, h = 64, CELL = 0.25`):
   * - Left elevated water reservoir held by a destructible `STONE`/`WOOD` dam (`x = 24..46`).
   * - Mid-floor sand dune & oil pool (`x = 50..74`).
   * - Elevated `METAL` conductor bridge spanning over a `GUNPOWDER` pocket (`x = 64..82`).
   * - Right recessed `LAVA` pit separated by a thin `ICE`/`STONE` barrier (`x = 86..108`).
   *
   * Stable before casting; breaking the dam floods water into lava (`STONE + STEAM`),
   * heat/electric across the metal bridge detonates gunpowder & ignites oil, frost freezes
   * the reservoir into `ICE`, and vortex/levitate lifts sand & liquid cyclones.
   */
  buildStage(): this {
    this.mat.fill(EMPTY);
    this.temp.fill(AMBIENT_TEMP);
    this.charge.fill(0);
    this.integ.fill(0);
    this.life.fill(0);
    this.particles.length = 0;
    this.zones.length = 0;
    this.fields.clear();
    this.barriers.clear();
    this.tethers.clear();
    this.brokenBarriers.length = 0;
    this.reactionLog.length = 0;
    this.t = 0;
    this.crumbled = 0;
    this.reactionCount = 0;
    this.phaseChanges = 0;
    this.detonations = 0;
    this.barriersBrokenCount = 0;

    const exact = this.w >= 116 && this.h >= 56;
    const sx = (x: number): number =>
      exact ? Math.min(this.w - 1, x) : clamp(Math.round((x * (this.w - 1)) / 119), 0, this.w - 1);
    const sy = (y: number): number =>
      exact ? Math.min(this.h - 1, y) : clamp(Math.round((y * (this.h - 1)) / 63), 0, this.h - 1);
    const box = (x0: number, y0: number, x1: number, y1: number, m: number): void => {
      this.fill(sx(x0), sy(y0), sx(x1), sy(y1), m);
    };

    // 1. Bedrock floor, boundary walls, and left caster ledge
    box(0, 0, 119, 3, STONE);
    box(0, 4, 2, 34, STONE);
    box(115, 4, 119, 26, STONE);
    box(3, 4, 21, 9, STONE);

    // 2. Left elevated WATER reservoir held by a destructible 2-cell STONE/WOOD dam (x = 24..46)
    box(22, 4, 46, 17, STONE); // elevated pedestal
    box(22, 18, 24, 35, STONE); // left basin retaining wall
    box(45, 18, 46, 28, WOOD); // thin destructible wood sluice dam
    box(45, 29, 46, 34, STONE); // upper stone dam cap
    box(25, 18, 44, 33, WATER); // 320-cell elevated water reservoir (enough volume to flood lava pit!)
    box(47, 4, 48, 9, STONE); // spillway apron step

    // 3. Mid-floor SAND dune & OIL pool (x = 50..74)
    box(49, 4, 49, 9, STONE); // west sand curb
    const duneCenter = sx(54);
    const duneL = sx(50);
    const duneR = sx(58);
    const duneBase = sy(4);
    const duneBaseTop = sy(6);
    for (let cx = duneL; cx <= duneR; cx++) {
      const rise = Math.max(0, Math.floor((duneR - duneL) * 0.5) - Math.abs(cx - duneCenter));
      const topY = Math.min(this.h - 2, duneBaseTop + rise);
      this.fill(cx, duneBase, cx, topY, SAND);
    }
    box(59, 4, 59, 9, STONE); // low divider lip between sand & oil
    box(60, 4, 73, 9, OIL); // mid-floor flammable oil pool
    box(74, 4, 74, 10, STONE); // east oil curb

    // 4. Elevated METAL conductor bridge spanning over a GUNPOWDER pocket (x = 64..82)
    box(74, 4, 83, 10, STONE); // raised stone pedestal under gunpowder pocket
    box(74, 11, 74, 13, STONE); // low west gunpowder rim
    box(83, 11, 83, 13, STONE); // low east gunpowder rim
    box(75, 11, 82, 13, GUNPOWDER); // enclosed gunpowder pocket directly beneath bridge
    box(64, 17, 82, 18, METAL); // elevated metal conductor bridge deck
    box(74, 14, 74, 16, METAL); // west bridge pier
    box(83, 14, 83, 16, METAL); // east bridge pier
    box(78, 14, 79, 16, METAL); // twin conductive lightning prongs touching gunpowder pocket
    box(67, 14, 67, 16, METAL); // conductive fin suspended over oil pool

    // 5. Right recessed LAVA pit separated by a thin ICE/STONE barrier (x = 86..108)
    box(84, 4, 85, 10, STONE); // low spillway sill into lava barrier
    box(86, 4, 87, 12, ICE); // outer ice barrier slab (melts into water -> quenches lava!)
    box(88, 4, 90, 11, STONE); // thin insulating stone crucible wall (water cascades over y=12!)
    box(91, 4, 108, 10, LAVA); // recessed molten lava pit
    box(109, 4, 114, 20, STONE); // east lava crucible wall

    return this;
  }

  /* ----------------------------------------------------------------------- */
  /* Fields, Barriers & Tethers Registry                                     */
  /* ----------------------------------------------------------------------- */

  private fieldContainsPoint(f: SandField, cx: number, cy: number, padCells = 0.5): boolean {
    if (isNonDiskShape(f.locus) && f.locus) {
      return pointInSpatialLocus([cx * CELL, cy * CELL, 0], f.locus, 2, padCells * CELL).inside;
    }
    const d = Math.hypot(cx - f.x, cy - f.y);
    const innerR = f.innerRadius ?? 0;
    return d <= f.radius && !(innerR > 1e-6 && d < innerR);
  }

  setField(id: number, spec: Omit<SandField, 'id'>): void {
    const radius = Math.max(0.5, spec.radius);
    const innerRadius = Math.max(0, Math.min(spec.innerRadius ?? 0, radius));
    const locus = spec.locus
      ? {
          ...cloneLocus(spec.locus),
          pos: [spec.x * CELL, spec.y * CELL, spec.locus.pos[2]] as [number, number, number],
        }
      : undefined;
    this.fields.set(id, {
      id,
      kind: spec.kind,
      x: spec.x,
      y: spec.y,
      radius,
      ...(innerRadius > 0 ? { innerRadius } : {}),
      strength: Number.isFinite(spec.strength) ? spec.strength : 1,
      ...(spec.dirX !== undefined ? { dirX: spec.dirX } : {}),
      ...(spec.dirY !== undefined ? { dirY: spec.dirY } : {}),
      ...(locus ? { locus } : {}),
    });
  }

  removeField(id: number): boolean {
    return this.fields.delete(id);
  }

  setBarrier(
    id: number,
    spec: Omit<SandBarrier, 'id' | 'maxHp' | 'channelId' | 'element'> & {
      channelId?: number;
      maxHp?: number;
      element?: string;
    },
  ): void {
    const hp = Math.max(0.01, spec.hp);
    const maxHp = Math.max(hp, spec.maxHp ?? hp);
    const isWall = spec.x2 !== undefined && spec.y2 !== undefined;
    const locus = spec.locus
      ? {
          ...cloneLocus(spec.locus),
          pos: [
            (isWall ? 0.5 * (spec.x + spec.x2!) : spec.x) * CELL,
            (isWall ? 0.5 * (spec.y + spec.y2!) : spec.y) * CELL,
            spec.locus.pos[2],
          ] as [number, number, number],
        }
      : undefined;
    this.barriers.set(id, {
      id,
      channelId: spec.channelId ?? id,
      x: spec.x,
      y: spec.y,
      radius: Math.max(0.8, spec.radius),
      hp,
      maxHp,
      element: spec.element ?? 'arcane',
      ...(spec.x2 !== undefined ? { x2: spec.x2 } : {}),
      ...(spec.y2 !== undefined ? { y2: spec.y2 } : {}),
      ...(locus ? { locus } : {}),
    });
  }

  removeBarrier(id: number): boolean {
    return this.barriers.delete(id);
  }

  drainBrokenBarriers(): number[] {
    if (this.brokenBarriers.length === 0) return [];
    return this.brokenBarriers.splice(0, this.brokenBarriers.length);
  }

  damageBarrier(id: number, rawDmg: number): { absorbed: number; broken: boolean } {
    const bar = this.barriers.get(id);
    if (!bar || !(rawDmg > 0)) return { absorbed: 0, broken: false };
    const blocked = Math.min(bar.hp, rawDmg);
    bar.hp -= blocked;
    if (bar.hp <= 1e-6) {
      this.shatterBarrier(bar);
      return { absorbed: blocked, broken: true };
    }
    return { absorbed: blocked, broken: false };
  }

  private shatterBarrier(bar: SandBarrier): void {
    if (!this.barriers.delete(bar.id)) return;
    this.brokenBarriers.push(bar.channelId);
    this.barriersBrokenCount++;
    this.reactionCount++;
    this.pushCallout(bar.x, bar.y, 'SHATTER!', '#22d3ee');

    // Elemental backlash on barrier break
    const elem = normalizeMeasure(bar.element);
    if (elem === 'heat' || elem === 'electric' || elem === 'frost') {
      const r = Math.max(3, bar.radius + 2.5);
      const x0 = Math.max(0, Math.floor(bar.x - r));
      const x1 = Math.min(this.w - 1, Math.ceil(bar.x + r));
      const y0 = Math.max(0, Math.floor(bar.y - r));
      const y1 = Math.min(this.h - 1, Math.ceil(bar.y + r));
      for (let y = y0; y <= y1; y++) {
        for (let x = x0; x <= x1; x++) {
          if (Math.hypot(x + 0.5 - bar.x, y + 0.5 - bar.y) > r) continue;
          const i = this.idx(x, y);
          if (elem === 'heat') this.temp[i] = clamp(this.temp[i]! + 260, -180, 2200);
          else if (elem === 'frost') this.temp[i] = clamp(this.temp[i]! - 140, -180, 2200);
          else if (elem === 'electric') this.charge[i] = clamp(this.charge[i]! + 60, 0, 100);
        }
      }
    }
  }

  setTether(id: number, spec: Omit<SandTether, 'id'>): void {
    this.tethers.set(id, {
      id,
      ax: spec.ax,
      ay: spec.ay,
      bx: spec.bx,
      by: spec.by,
      restLength: Math.max(0.5, spec.restLength),
      stiffness: Math.max(0, spec.stiffness),
      damping: Math.max(0, spec.damping),
    });
  }

  removeTether(id: number): boolean {
    return this.tethers.delete(id);
  }

  gravityFactor(x: number, y: number): number {
    let f = 1;
    for (const z of this.zones) {
      if (Math.hypot(x - z.x, y - z.y) <= z.r) f += z.value;
    }
    for (const fld of this.fields.values()) {
      if (fld.kind === 'levitate' && this.fieldContainsPoint(fld, x, y, 0.5)) {
        f -= fld.strength;
      }
    }
    return f;
  }

  private isCellAnchored(x: number, y: number): boolean {
    for (const fld of this.fields.values()) {
      if (fld.kind === 'anchor' && this.fieldContainsPoint(fld, x + 0.5, y + 0.5, 0.5)) {
        return true;
      }
    }
    return false;
  }

  private weakenFactorAt(x: number, y: number): number {
    let mult = 1;
    for (const fld of this.fields.values()) {
      if (fld.kind === 'weaken' && this.fieldContainsPoint(fld, x + 0.5, y + 0.5, 0.5)) {
        mult += Math.max(0.1, fld.strength) * 0.65;
      }
    }
    return mult;
  }

  private barrierAtCell(x: number, y: number): SandBarrier | null {
    const cx = x + 0.5;
    const cy = y + 0.5;
    for (const bar of this.barriers.values()) {
      if (bar.x2 !== undefined && bar.y2 !== undefined) {
        if (pointToSegmentDist(cx, cy, bar.x, bar.y, bar.x2, bar.y2) <= Math.max(0.85, bar.radius)) {
          return bar;
        }
      } else if (bar.locus?.shape?.kind === 'cone') {
        if (pointInConeSectorSand(bar, cx, cy, 0, 0.04)) {
          return bar;
        }
      } else if (isNonDiskShape(bar.locus) && bar.locus) {
        if (pointInBarrierShapeSand(bar, cx, cy, 0)) {
          return bar;
        }
      } else {
        const d = Math.hypot(cx - bar.x, cy - bar.y);
        if (d <= bar.radius && d >= Math.max(0, bar.radius - 1.35)) {
          return bar;
        }
      }
    }
    return null;
  }

  /* ----------------------------------------------------------------------- */
  /* Cellular Simulation Step                                                */
  /* ----------------------------------------------------------------------- */

  private swap(a: number, b: number): void {
    const m = this.mat[a]!;
    this.mat[a] = this.mat[b]!;
    this.mat[b] = m;
    const t = this.temp[a]!;
    this.temp[a] = this.temp[b]!;
    this.temp[b] = t;
    const c = this.charge[a]!;
    this.charge[a] = this.charge[b]!;
    this.charge[b] = c;
    const g = this.integ[a]!;
    this.integ[a] = this.integ[b]!;
    this.integ[b] = g;
    const l = this.life[a]!;
    this.life[a] = this.life[b]!;
    this.life[b] = l;
    this.moved[a] = 1;
    this.moved[b] = 1;
  }

  private tryMove(x: number, y: number, dy: number, canDisplace: (other: number) => boolean): boolean {
    const i = this.idx(x, y);
    const order = this.rng.next() < 0.5 ? [0, -1, 1] : [0, 1, -1];
    for (const dx of order) {
      const nx = x + dx;
      const ny = y + dy;
      if (!this.inside(nx, ny)) continue;
      const ni = this.idx(nx, ny);
      if (this.moved[ni]) continue;
      const bar = this.barrierAtCell(nx, ny);
      if (bar) {
        const m = this.mat[i]!;
        if (m === LAVA || m === FIRE || m === ACID) {
          this.damageBarrier(bar.id, m === LAVA ? 3.5 : m === ACID ? 2.5 : 1.2);
        }
        continue;
      }
      if (canDisplace(this.mat[ni]!)) {
        this.swap(i, ni);
        return true;
      }
    }
    return false;
  }

  private detonateCell(cx: number, cy: number, boost = 1.0): void {
    const blastR = Math.round(4.2 * clamp(boost, 0.5, 1.8));
    const ci = this.idx(cx, cy);
    this.set(cx, cy, FIRE);
    this.temp[ci] = 650;
    this.detonations++;
    this.reactionCount++;
    this.pushCallout(cx + 0.5, cy + 0.5, 'DETONATE!', '#ef4444');

    // Damage barriers overlapping blast
    for (const bar of [...this.barriers.values()]) {
      const d = Math.hypot(bar.x - (cx + 0.5), bar.y - (cy + 0.5));
      if (d <= blastR + bar.radius) {
        const fall = clamp(1 - d / (blastR + bar.radius + 1), 0.25, 1);
        this.damageBarrier(bar.id, 38 * boost * fall);
      }
    }

    const x0 = Math.max(0, cx - blastR);
    const x1 = Math.min(this.w - 1, cx + blastR);
    const y0 = Math.max(0, cy - blastR);
    const y1 = Math.min(this.h - 1, cy + blastR);
    for (let y = y0; y <= y1; y++) {
      for (let x = x0; x <= x1; x++) {
        const dx = x - cx;
        const dy = y - cy;
        const d = Math.hypot(dx, dy);
        if (d > blastR || (dx === 0 && dy === 0)) continue;
        const i = this.idx(x, y);
        const fall = clamp(1 - d / (blastR + 0.5), 0.2, 1);
        this.temp[i] = clamp(this.temp[i]! + 260 * fall * boost, -180, 2200);
        const m = this.mat[i]!;
        if (m === EMPTY) {
          if (d <= blastR * 0.55 && this.rng.next() < 0.4) {
            this.set(x, y, FIRE);
            this.life[i] = 0.7;
          }
          continue;
        }
        if (isSolid(m)) {
          const weak = this.weakenFactorAt(x, y);
          this.integ[i] = this.integ[i]! - 260 * fall * boost * weak;
          if (this.integ[i]! <= 0) {
            this.mat[i] = m === ICE ? WATER : m === STONE ? SAND : EMPTY;
            this.integ[i] = 0;
            this.crumbled++;
          }
        } else if (m === GUNPOWDER) {
          // Prime adjacent gunpowder to chain on this or next pass
          this.temp[i] = Math.max(this.temp[i]!, 320);
        } else if (this.particles.length < MAX_PARTICLES && !this.isCellAnchored(x, y)) {
          const nx = dx / d;
          const ny = dy / d;
          const spd = (26 + this.rng.next() * 18) * fall * boost;
          this.particles.push({
            x: x + 0.5,
            y: y + 0.5,
            vx: nx * spd,
            vy: ny * spd + 10,
            mat: m === OIL ? FIRE : m,
            temp: this.temp[i]!,
          });
          this.mat[i] = EMPTY;
          this.life[i] = 0;
        }
      }
    }
  }

  step(dt: number): void {
    if (!(dt > 0) || !Number.isFinite(dt)) return;
    const h = Math.min(dt, 0.08);
    const { w, h: gh } = this;

    // Decay floating reaction callouts for live visualization
    if (this.reactionLog.length > 0) {
      let write = 0;
      for (let i = 0; i < this.reactionLog.length; i++) {
        const item = this.reactionLog[i]!;
        item.ttl -= h;
        if (item.ttl > 0) {
          this.reactionLog[write++] = item;
        }
      }
      this.reactionLog.length = write;
    }

    // 1. Heat diffusion & electrical charge conduction
    const tempCool = Math.exp(-0.08 * h);
    const chargeDecay = Math.exp(-1.1 * h);
    const metalChargeDecay = Math.exp(-0.28 * h);
    const dtScale = Math.min(0.24, 3.2 * h);
    const chargeScale = Math.min(0.24, 11.0 * h);

    for (let y = 0; y < gh; y++) {
      for (let x = 0; x < w; x++) {
        const i = this.idx(x, y);
        const m = this.mat[i]!;
        const ti = this.temp[i]!;
        const ci = this.charge[i]!;
        const kt = THERMAL_COND[m]!;
        const ke = ELEC_COND[m]!;

        let tFlux = 0;
        let cFlux = 0;
        let maxMetalC = 0;
        const addNeighbor = (j: number): void => {
          const mj = this.mat[j]!;
          const tj = this.temp[j]!;
          const cj = this.charge[j]!;
          // Frozen ice ignores mere ambient room-temperature neighbors; requires active heat (> 28 C) to melt
          if (m !== ICE || tj > 28 || tj < ti) {
            tFlux += (tj - ti) * Math.min(kt, THERMAL_COND[mj]!);
          }
          cFlux += (cj - ci) * Math.min(ke, ELEC_COND[mj]!);
          if (mj === METAL && cj > maxMetalC) maxMetalC = cj;
        };
        if (x > 0) addNeighbor(i - 1);
        if (x + 1 < w) addNeighbor(i + 1);
        if (y > 0) addNeighbor(i - w);
        if (y + 1 < gh) addNeighbor(i + w);

        let nextT =
          m === ICE && ti < AMBIENT_TEMP
            ? ti + tFlux * dtScale
            : AMBIENT_TEMP + (ti + tFlux * dtScale - AMBIENT_TEMP) * tempCool;
        if (m === LAVA) nextT = Math.max(nextT, ti + (900 - ti) * 0.25 * h);
        if (ci > 16) {
          const jouleRate = m === WATER || m === BLOOD || m === ACID ? 2.4 : 0.75;
          nextT += ci * jouleRate * h;
        }
        this.tempScratch[i] = clamp(nextT, -180, 2200);
        const cDecay = m === METAL ? metalChargeDecay : chargeDecay;
        let nextC = (ci + cFlux * chargeScale) * cDecay;
        // Metal acts as a low-resistance equipotential conductor bus across connected spans
        if (m === METAL && maxMetalC > 2) {
          nextC = Math.max(nextC, maxMetalC * 0.992 * metalChargeDecay);
        } else if (m === GUNPOWDER && maxMetalC > 10) {
          nextC = Math.max(nextC, maxMetalC * 0.88);
        }
        this.chargeScratch[i] = clamp(nextC, 0, 100);
      }
    }
    this.temp.set(this.tempScratch);
    this.charge.set(this.chargeScratch);

    // 2. Phase transitions & chemical reactions
    let stepDetonations = 0;
    for (let y = 0; y < gh; y++) {
      for (let x = 0; x < w; x++) {
        const i = this.idx(x, y);
        const m = this.mat[i]!;
        if (m === EMPTY) continue;
        const ti = this.temp[i]!;

        if (m === WATER) {
          if (ti >= 100) {
            this.mat[i] = STEAM;
            this.life[i] = 4.5;
            this.phaseChanges++;
          } else if (ti <= -10) {
            this.mat[i] = ICE;
            this.integ[i] = MATERIAL_INTEGRITY[ICE];
            this.phaseChanges++;
            this.pushCallout(x + 0.5, y + 0.5, 'FREEZE!', '#67e8f9');
          }
          continue;
        }

        if (m === ICE) {
          if (ti >= 32) {
            this.mat[i] = WATER;
            this.integ[i] = 0;
            this.phaseChanges++;
            this.pushCallout(x + 0.5, y + 0.5, 'MELT!', '#38bdf8');
          }
          continue;
        }

        if (m === STEAM) {
          this.life[i] = this.life[i]! - h;
          if (ti <= 60) {
            this.mat[i] = WATER;
            this.life[i] = 0;
            this.phaseChanges++;
          } else if (this.life[i]! <= 0) {
            this.mat[i] = EMPTY;
          }
          continue;
        }

        if (m === FIRE) {
          this.life[i] = this.life[i]! - h;
          // Radiate heat to neighbors
          for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
            if (!this.inside(x + dx, y + dy)) continue;
            const ni = this.idx(x + dx, y + dy);
            this.temp[ni] = clamp(this.temp[ni]! + 160 * h, -180, 2200);
            if (this.mat[ni] === WATER) {
              this.life[i] = 0;
            }
          }
          if (this.life[i]! <= 0) {
            this.mat[i] = EMPTY;
          }
          continue;
        }

        if (m === LAVA) {
          // Check adjacent water -> STONE + STEAM!
          let quenched = false;
          for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
            if (!this.inside(x + dx, y + dy)) continue;
            const ni = this.idx(x + dx, y + dy);
            if (this.mat[ni] === WATER) {
              this.mat[i] = STONE;
              this.integ[i] = MATERIAL_INTEGRITY[STONE];
              this.temp[i] = 130;
              this.mat[ni] = STEAM;
              this.temp[ni] = 145;
              this.life[ni] = 4.5;
              this.reactionCount++;
              this.pushCallout(x + 0.5, y + 0.5, 'STONE!', '#9ca3af');
              quenched = true;
              break;
            }
          }
          if (quenched) continue;
        }

        if (m === OIL) {
          let ignite = ti >= 140;
          if (!ignite) {
            for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
              if (!this.inside(x + dx, y + dy)) continue;
              const nm = this.mat[this.idx(x + dx, y + dy)]!;
              if (nm === FIRE || nm === LAVA) {
                ignite = true;
                break;
              }
            }
          }
          if (ignite) {
            this.mat[i] = FIRE;
            this.temp[i] = 430;
            this.life[i] = 1.7;
            for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
              if (!this.inside(x + dx, y + dy)) continue;
              const ni = this.idx(x + dx, y + dy);
              this.temp[ni] = clamp(this.temp[ni]! + 95, -180, 2200);
            }
            this.reactionCount++;
            this.pushCallout(x + 0.5, y + 0.5, 'IGNITE!', '#ff7a1a');
          }
          continue;
        }

        if (m === WOOD) {
          let hot = ti >= 280;
          if (!hot) {
            for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
              if (!this.inside(x + dx, y + dy)) continue;
              const nm = this.mat[this.idx(x + dx, y + dy)]!;
              if (nm === FIRE || nm === LAVA) {
                hot = true;
                break;
              }
            }
          }
          if (hot) {
            const weak = this.weakenFactorAt(x, y);
            this.integ[i] = this.integ[i]! - 75 * weak * h;
            this.temp[i] = clamp(ti + 90 * h, -180, 2200);
            if (this.inside(x, y + 1) && this.mat[this.idx(x, y + 1)] === EMPTY && this.rng.next() < 0.15) {
              this.set(x, y + 1, FIRE);
              this.life[this.idx(x, y + 1)] = 0.8;
            }
            if (this.integ[i]! <= 0) {
              this.set(x, y, FIRE);
              this.reactionCount++;
            }
          }
          continue;
        }

        if (m === GUNPOWDER) {
          let spark = ti >= 160 || this.charge[i]! >= 18;
          if (!spark) {
            for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
              if (!this.inside(x + dx, y + dy)) continue;
              const nm = this.mat[this.idx(x + dx, y + dy)]!;
              if (nm === FIRE || nm === LAVA) {
                spark = true;
                break;
              }
            }
          }
          if (spark && stepDetonations < MAX_DETONATIONS_PER_STEP) {
            stepDetonations++;
            this.detonateCell(x, y, 1.0);
          }
          continue;
        }

        if (m === ACID) {
          // Acid dissolves adjacent STONE/WOOD/METAL/SAND/ICE while consuming its own finite life!
          if (this.life[i]! <= 0) {
            this.mat[i] = EMPTY;
            continue;
          }
          const dirs = [[0, -1], [1, 0], [-1, 0], [0, 1]] as const;
          for (const [dx, dy] of dirs) {
            if (!this.inside(x + dx, y + dy)) continue;
            const ni = this.idx(x + dx, y + dy);
            const nm = this.mat[ni]!;
            if (nm === STONE || nm === WOOD || nm === METAL || nm === ICE || nm === SAND) {
              const weak = this.weakenFactorAt(x + dx, y + dy);
              if (nm === SAND) {
                this.mat[ni] = EMPTY;
                this.life[i] = this.life[i]! - 1.0;
                this.reactionCount++;
              } else {
                const maxWork = this.life[i]! * 240;
                const dmg = Math.min(this.integ[ni]!, 520 * weak * h, maxWork);
                this.integ[ni] = this.integ[ni]! - dmg;
                this.life[i] = this.life[i]! - dmg / 240;
                if (this.integ[ni]! <= 1e-6) {
                  this.mat[ni] = EMPTY;
                  this.integ[ni] = 0;
                  this.crumbled++;
                  this.reactionCount++;
                }
              }
              if (this.life[i]! <= 1e-6) {
                this.mat[i] = EMPTY;
                this.life[i] = 0;
              }
              break;
            }
          }
          continue;
        }

        if (m === POISON) {
          if (ti >= 200) {
            this.mat[i] = EMPTY;
            this.reactionCount++;
            this.pushCallout(x + 0.5, y + 0.5, 'IGNITE!', '#ff7a1a');
          }
          continue;
        }

        if (m === STONE && ti > 900) {
          const weak = this.weakenFactorAt(x, y);
          this.integ[i] = this.integ[i]! - (ti - 900) * 6 * weak * h;
          if (this.integ[i]! <= 0) {
            this.mat[i] = ti > 1100 ? LAVA : SAND;
            this.integ[i] = 0;
            this.crumbled++;
          }
        }
      }
    }

    // 3. Active fields lifting movable cells into flying particles
    this.liftCellsByFields(h);

    // 4. Cellular gravity, buoyancy & viscous flow (with per-tick moved stamp)
    this.moved.fill(0);
    // Bottom-up pass for falling powders & liquids
    for (let y = 0; y < gh; y++) {
      const leftToRight = (y & 1) === 0;
      for (let stepX = 0; stepX < w; stepX++) {
        const x = leftToRight ? stepX : w - 1 - stepX;
        const i = this.idx(x, y);
        if (this.moved[i]) continue;
        const m = this.mat[i]!;
        if (m === EMPTY || isSolid(m) || isGas(m)) continue;
        if (this.isCellAnchored(x, y)) continue;

        const gf = this.gravityFactor(x + 0.5, y + 0.5);
        const dir = gf > 0.15 ? -1 : gf < -0.15 ? 1 : 0;
        const myRank = DENSITY_RANK[m]!;

        if (isPowder(m)) {
          if (dir !== 0) {
            this.tryMove(x, y, dir, (o) => o === EMPTY || isGas(o) || (isLiquid(o) && DENSITY_RANK[o]! < myRank));
          }
        } else if (isLiquid(m)) {
          // Viscosity throttle for heavy fluids
          if (m === LAVA && this.rng.next() > 0.25) continue;
          if (m === SLIME && this.rng.next() > 0.42) continue;

          let movedNow = false;
          if (dir !== 0) {
            // OIL (rank 2) will NOT sink into WATER (rank 3); WATER (rank 3) WILL sink through OIL (rank 2)!
            movedNow = this.tryMove(x, y, dir, (o) => o === EMPTY || isGas(o) || DENSITY_RANK[o]! < myRank);
          }
          if (!movedNow) {
            const belowDissolvable =
              m === ACID &&
              y > 0 &&
              (isSolid(this.mat[this.idx(x, y - 1)]!) || this.mat[this.idx(x, y - 1)] === SAND);
            const horizChance = belowDissolvable
              ? 0.14
              : m === LAVA
                ? 0.25
                : m === SLIME
                  ? 0.35
                  : 0.92;
            if (this.rng.next() < horizChance) {
              this.tryMove(x, y, 0, (o) => o === EMPTY || isGas(o) || (isLiquid(o) && DENSITY_RANK[o]! < myRank));
            }
          }
        }
      }
    }

    // Top-down pass for rising gases (`STEAM`, `FIRE`)
    for (let y = gh - 1; y >= 0; y--) {
      for (let x = 0; x < w; x++) {
        const i = this.idx(x, y);
        if (this.moved[i]) continue;
        const m = this.mat[i]!;
        if (!isGas(m)) continue;
        if (this.rng.next() < 0.65) {
          this.tryMove(x, y, 1, (o) => o === EMPTY);
        }
      }
    }

    // 5. Ballistic particles driven by gravity, fields, tethers & barriers
    this.stepParticles(h);
    this.t += h;
  }

  private liftCellsByFields(dt: number): void {
    if (this.fields.size === 0 || this.particles.length >= MAX_PARTICLES) return;
    let spawnedThisStep = 0;
    const maxLiftPerStep = 48;

    for (const f of this.fields.values()) {
      if (
        f.kind !== 'attract' &&
        f.kind !== 'repel' &&
        f.kind !== 'vortex' &&
        f.kind !== 'levitate' &&
        f.kind !== 'accelerate'
      ) {
        continue;
      }
      const x0 = Math.max(0, Math.floor(f.x - f.radius));
      const x1 = Math.min(this.w - 1, Math.ceil(f.x + f.radius));
      const y0 = Math.max(0, Math.floor(f.y - f.radius));
      const y1 = Math.min(this.h - 1, Math.ceil(f.y + f.radius));
      const prob = clamp(Math.abs(f.strength) * 2.2 * dt, 0.02, 0.35);

      for (let y = y0; y <= y1 && spawnedThisStep < maxLiftPerStep; y++) {
        for (let x = x0; x <= x1 && spawnedThisStep < maxLiftPerStep; x++) {
          if (this.particles.length >= MAX_PARTICLES) return;
          if (!this.fieldContainsPoint(f, x + 0.5, y + 0.5, 0.5)) continue;
          const dx = x + 0.5 - f.x;
          const dy = y + 0.5 - f.y;
          const d = Math.hypot(dx, dy);
          const i = this.idx(x, y);
          const m = this.mat[i]!;
          if (!isMovable(m) || isGas(m)) continue;
          if (this.isCellAnchored(x, y)) continue;
          if (this.rng.next() > prob) continue;

          let vx = 0;
          let vy = 0;
          const s = Math.max(0.2, Math.abs(f.strength));
          if (f.kind === 'attract' && d > 0.3) {
            vx = (-dx / d) * 14 * s;
            vy = (-dy / d) * 14 * s + 5;
          } else if (f.kind === 'repel') {
            const nx = d > 1e-4 ? dx / d : 0;
            const ny = d > 1e-4 ? dy / d : 1;
            vx = nx * 16 * s;
            vy = ny * 16 * s + 6;
          } else if (f.kind === 'vortex') {
            const nx = d > 1e-4 ? dx / d : 1;
            const ny = d > 1e-4 ? dy / d : 0;
            vx = (-ny * 18 * f.strength) - nx * 4 * s;
            vy = (nx * 18 * f.strength) - ny * 4 * s + 8;
          } else if (f.kind === 'levitate') {
            vx = (this.rng.next() - 0.5) * 4;
            vy = 14 * s;
          } else if (f.kind === 'accelerate') {
            vx = (f.dirX ?? 1) * 18 * s;
            vy = (f.dirY ?? 0.3) * 18 * s + 4;
          }

          this.particles.push({
            x: x + 0.5,
            y: y + 0.5,
            vx,
            vy,
            mat: m,
            temp: this.temp[i]!,
          });
          this.mat[i] = EMPTY;
          this.life[i] = 0;
          spawnedThisStep++;
        }
      }
    }
  }

  private stepParticles(dt: number): void {
    const keep: SandParticle[] = [];
    for (const p of this.particles) {
      let anchored = false;
      p.vy -= this.g * this.gravityFactor(p.x, p.y) * dt;

      // Apply fields to flying particles
      for (const f of this.fields.values()) {
        if (!this.fieldContainsPoint(f, p.x, p.y, 0.5)) continue;
        const dx = p.x - f.x;
        const dy = p.y - f.y;
        const d = Math.hypot(dx, dy);
        const fall = clamp(1 - d / (f.radius + 1), 0.2, 1);
        switch (f.kind) {
          case 'attract':
            if (d > 0.2) {
              p.vx -= (dx / d) * 38 * Math.max(0.1, f.strength) * fall * dt;
              p.vy -= (dy / d) * 38 * Math.max(0.1, f.strength) * fall * dt;
            }
            break;
          case 'repel': {
            const nx = d > 1e-4 ? dx / d : 0;
            const ny = d > 1e-4 ? dy / d : 1;
            p.vx += nx * 42 * Math.max(0.1, f.strength) * fall * dt;
            p.vy += ny * 42 * Math.max(0.1, f.strength) * fall * dt;
            break;
          }
          case 'vortex': {
            const nx = d > 1e-4 ? dx / d : 1;
            const ny = d > 1e-4 ? dy / d : 0;
            p.vx += (-ny * 45 * f.strength - nx * 16 * Math.abs(f.strength)) * fall * dt;
            p.vy += (nx * 45 * f.strength - ny * 16 * Math.abs(f.strength)) * fall * dt;
            break;
          }
          case 'accelerate': {
            const spd = Math.hypot(p.vx, p.vy);
            const ux = f.dirX ?? (spd > 0.1 ? p.vx / spd : 1);
            const uy = f.dirY ?? (spd > 0.1 ? p.vy / spd : 0);
            const ul = Math.hypot(ux, uy) || 1;
            p.vx += (ux / ul) * 32 * Math.max(0.1, f.strength) * fall * dt;
            p.vy += (uy / ul) * 32 * Math.max(0.1, f.strength) * fall * dt;
            break;
          }
          case 'damp': {
            const damp = Math.exp(-Math.max(0.1, f.strength) * 6 * fall * dt);
            p.vx *= damp;
            p.vy *= damp;
            break;
          }
          case 'anchor':
            anchored = true;
            p.vx *= Math.exp(-14 * dt);
            p.vy *= Math.exp(-14 * dt);
            break;
          default:
            break;
        }
      }

      // Apply tethers as elastic particle-pulling strands
      for (const tether of this.tethers.values()) {
        const distToSeg = pointToSegmentDist(p.x, p.y, tether.ax, tether.ay, tether.bx, tether.by);
        if (distToSeg <= 3.5) {
          const mx = 0.5 * (tether.ax + tether.bx);
          const my = 0.5 * (tether.ay + tether.by);
          p.vx += (mx - p.x) * tether.stiffness * 0.08 * dt;
          p.vy += (my - p.y) * tether.stiffness * 0.08 * dt;
        }
      }

      if (anchored && Math.hypot(p.vx, p.vy) < 1) {
        keep.push(p);
        continue;
      }

      p.vx = clamp(p.vx, -120, 120);
      p.vy = clamp(p.vy, -120, 120);
      const nx = p.x + p.vx * dt;
      const ny = p.y + p.vy * dt;
      const cx = Math.floor(nx);
      const cy = Math.floor(ny);

      if (!this.inside(cx, cy)) continue;

      // Barrier interception on flying particles
      const bar = this.barrierAtCell(cx, cy);
      if (bar) {
        const spd = Math.hypot(p.vx, p.vy);
        const mKg = MASS[p.mat] ?? 10;
        this.damageBarrier(bar.id, Math.max(0.8, 0.002 * mKg * spd * spd));
        const dx = p.x - bar.x;
        const dy = p.y - bar.y;
        const dl = Math.hypot(dx, dy) || 1;
        const bnx = dx / dl;
        const bny = dy / dl;
        const vn = p.vx * bnx + p.vy * bny;
        if (vn < 0) {
          p.vx -= 1.6 * vn * bnx;
          p.vy -= 1.6 * vn * bny;
        } else {
          p.vx = -p.vx * 0.5;
          p.vy = -p.vy * 0.5;
        }
        keep.push(p);
        continue;
      }

      // Deposit back into grid when hitting non-empty cell
      const hitMat = this.mat[this.idx(cx, cy)]!;
      if (hitMat !== EMPTY && hitMat !== STEAM && hitMat !== FIRE) {
        const px = Math.floor(p.x);
        const py = Math.floor(p.y);
        if (this.inside(px, py) && (this.mat[this.idx(px, py)] === EMPTY || isGas(this.mat[this.idx(px, py)]!))) {
          this.set(px, py, p.mat);
          this.temp[this.idx(px, py)] = p.temp;
        }
        continue;
      }

      p.x = nx;
      p.y = ny;
      keep.push(p);
    }
    this.particles.length = 0;
    this.particles.push(...keep);
  }

  /* ----------------------------------------------------------------------- */
  /* Adapter Operations (Strictly Honest Absorption)                         */
  /* ----------------------------------------------------------------------- */

  spawnMaterial(
    x: number,
    y: number,
    radius: number,
    material: number | string,
    budget: number,
  ): { absorbed: number; spawned: number } {
    const matId = resolveMaterialId(material);
    if (matId === null || matId === EMPTY || !(budget > 0) || !(radius > 0)) {
      return { absorbed: 0, spawned: 0 };
    }
    const costPerCell = 1.5;
    const r = Math.max(0.5, radius);
    const candidates: Array<{ cx: number; cy: number; d: number }> = [];
    const x0 = Math.max(0, Math.floor(x - r));
    const x1 = Math.min(this.w - 1, Math.ceil(x + r));
    const y0 = Math.max(0, Math.floor(y - r));
    const y1 = Math.min(this.h - 1, Math.ceil(y + r));

    for (let cy = y0; cy <= y1; cy++) {
      for (let cx = x0; cx <= x1; cx++) {
        const d = Math.hypot(cx + 0.5 - x, cy + 0.5 - y);
        if (d > r) continue;
        if (this.barrierAtCell(cx, cy)) continue;
        const cur = this.mat[this.idx(cx, cy)]!;
        if (cur === EMPTY || cur === STEAM) {
          candidates.push({ cx, cy, d });
        }
      }
    }
    candidates.sort((a, b) => a.d - b.d);
    const maxCells = Math.min(candidates.length, Math.floor(budget / costPerCell));
    if (maxCells <= 0) return { absorbed: 0, spawned: 0 };

    for (let k = 0; k < maxCells; k++) {
      const c = candidates[k]!;
      this.set(c.cx, c.cy, matId);
    }
    return { absorbed: Math.min(budget, maxCells * costPerCell), spawned: maxCells };
  }

  private interceptBarriersAt(
    x: number,
    y: number,
    radius: number,
    budget: number,
    dmgScale = 1.0,
  ): number {
    if (!(budget > 0) || !(dmgScale > 0)) return 0;
    let used = 0;
    for (const bar of [...this.barriers.values()]) {
      if (used >= budget) break;
      const hit =
        bar.x2 !== undefined && bar.y2 !== undefined
          ? pointToSegmentDist(x, y, bar.x, bar.y, bar.x2, bar.y2) <= Math.max(0.85, bar.radius) + radius
          : bar.locus?.shape?.kind === 'cone'
            ? pointInConeSectorSand(bar, x, y, radius + 0.5, 0.12)
            : isNonDiskShape(bar.locus) && bar.locus
              ? pointInSpatialLocus([x * CELL, y * CELL, 0], bar.locus, 2, (radius + 0.5) * CELL).inside
              : Math.hypot(bar.x - x, bar.y - y) <= bar.radius + radius + 0.5;
      if (!hit) continue;
      const res = this.damageBarrier(bar.id, (budget - used) * dmgScale);
      used += Math.min(budget - used, res.absorbed / dmgScale);
    }
    return Math.min(budget, used);
  }

  applyMeasure(
    x: number,
    y: number,
    radius: number,
    measure: string,
    amount: number,
    opts: SandMeasureOpts = {},
  ): { absorbed: number; affected: number; reactions: number } {
    const m = normalizeMeasure(measure);
    if (!(amount > 0) || !Number.isFinite(amount) || !SUPPORTED_MEASURES.has(m)) {
      return { absorbed: 0, affected: 0, reactions: 0 };
    }

    const r = Math.max(0.6, radius);
    const falloff = Math.max(0, opts.falloff ?? 0.5);
    const reactionsBefore = this.reactionCount;

    const cellsInDisk = (accept: (mat: number, idx: number) => boolean) => {
      const out: Array<{ cx: number; cy: number; i: number; w: number }> = [];
      const x0 = Math.max(0, Math.floor(x - r));
      const x1 = Math.min(this.w - 1, Math.ceil(x + r));
      const y0 = Math.max(0, Math.floor(y - r));
      const y1 = Math.min(this.h - 1, Math.ceil(y + r));
      for (let cy = y0; cy <= y1; cy++) {
        for (let cx = x0; cx <= x1; cx++) {
          const d = Math.hypot(cx + 0.5 - x, cy + 0.5 - y);
          if (d > r) continue;
          const i = this.idx(cx, cy);
          if (!accept(this.mat[i]!, i)) continue;
          out.push({
            cx,
            cy,
            i,
            w: Math.max(0.15, Math.pow(clamp(1 - d / (r + 0.5), 0.1, 1), falloff)),
          });
        }
      }
      return out;
    };

    const done = (absorbed: number, affected: number) => ({
      absorbed: Math.min(amount, Math.max(0, absorbed)),
      affected,
      reactions: Math.max(0, this.reactionCount - reactionsBefore),
    });

    // 1. Direct material deposition measures
    const matId = MEASURE_TO_MAT[m];
    if (matId !== undefined) {
      let absorbed = 0;
      let affected = 0;
      if (matId === LAVA || matId === ACID) {
        const barUsed = this.interceptBarriersAt(x, y, r, amount, 1.0);
        if (barUsed > 0) {
          absorbed += barUsed;
          affected++;
        }
      }
      const remForSpawn = Math.max(0, amount - absorbed);
      if (remForSpawn > 0) {
        const sp = this.spawnMaterial(x, y, r, matId, remForSpawn);
        absorbed += sp.absorbed;
        affected += sp.spawned;
      }
      const rem = amount - absorbed;

      // Secondary contact effect when region is partially/fully occupied
      if (rem > 0 && matId === LAVA) {
        const cs = cellsInDisk((mt) => mt !== EMPTY);
        if (cs.length > 0) {
          const share = rem / cs.length;
          for (const c of cs) {
            const room = Math.max(0, 2200 - this.temp[c.i]!);
            const dT = Math.min(room, share * 28);
            this.temp[c.i] = this.temp[c.i]! + dT;
            if (dT > 0) {
              absorbed += dT / 28;
              affected++;
            }
          }
        }
      } else if (rem > 0 && matId === ACID) {
        const cs = cellsInDisk((mt) => isSolid(mt) || mt === SAND);
        let budget = rem;
        for (const c of cs) {
          if (budget <= 0.2) break;
          if (this.mat[c.i] === SAND) {
            this.mat[c.i] = EMPTY;
            const cost = Math.min(budget, 2.0);
            budget -= cost;
            absorbed += cost;
            affected++;
          } else {
            const dmg = Math.min(this.integ[c.i]!, budget * 22);
            this.integ[c.i] = this.integ[c.i]! - dmg;
            budget -= dmg / 22;
            absorbed += dmg / 22;
            affected++;
            if (this.integ[c.i]! <= 0) {
              this.mat[c.i] = EMPTY;
              this.crumbled++;
            }
          }
        }
      }
      return done(absorbed, affected);
    }

    // 2. Heat & Radiance (strictly non-EMPTY cells + barrier interception + reactive fuel priority)
    if (m === 'heat' || m === 'radiance') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, m === 'heat' ? 1.0 : 0.75);
      let affected = absorbed > 0 ? 1 : 0;
      const rem = Math.max(0, amount - absorbed);
      if (rem <= 1e-6) return done(absorbed, affected);
      const cs = cellsInDisk((mt, idx) => mt !== EMPTY && this.temp[idx]! < 2195);
      if (cs.length === 0) return done(absorbed, affected);
      const weighted = cs.map((c) => {
        const mt = this.mat[c.i]!;
        const prio =
          mt === OIL || mt === GUNPOWDER || mt === WOOD || mt === ICE
            ? 3.2
            : mt === WATER || mt === POISON
              ? 1.8
              : 1.0;
        return { c, w: c.w * prio };
      });
      const wSum = weighted.reduce((s, xw) => s + xw.w, 0) || 1;
      const heatJ = m === 'heat' ? 2_400_000 : 1_500_000;
      for (const { c, w } of weighted) {
        const share = (rem * w) / wSum;
        const cap = Math.max(3000, CAPACITY[this.mat[c.i]!]!);
        const room = Math.max(0, 2200 - this.temp[c.i]!);
        const dT = Math.min(room, (share * heatJ) / cap);
        if (dT > 0) {
          this.temp[c.i] = this.temp[c.i]! + dT;
          absorbed += Math.min(share, (dT * cap) / heatJ);
          affected++;
        }
      }
      return done(absorbed, affected);
    }

    // 3. Frost (strictly non-EMPTY cells + barrier interception + liquid/thermal target priority)
    if (m === 'frost') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, 0.9);
      let affected = absorbed > 0 ? 1 : 0;
      const rem = Math.max(0, amount - absorbed);
      if (rem <= 1e-6) return done(absorbed, affected);
      const cs = cellsInDisk((mt, idx) => mt !== EMPTY && this.temp[idx]! > -175);
      if (cs.length === 0) return done(absorbed, affected);
      const weighted = cs.map((c) => {
        const mt = this.mat[c.i]!;
        const prio =
          mt === WATER || mt === LAVA || mt === FIRE || mt === STEAM
            ? 3.0
            : mt === OIL || mt === ACID || mt === BLOOD || mt === SLIME
              ? 1.8
              : 1.0;
        return { c, w: c.w * prio };
      });
      const wSum = weighted.reduce((s, xw) => s + xw.w, 0) || 1;
      const coolJ = 3_200_000;
      for (const { c, w } of weighted) {
        const share = (rem * w) / wSum;
        const cap = Math.max(3000, CAPACITY[this.mat[c.i]!]!);
        const room = Math.max(0, this.temp[c.i]! - -180);
        const dT = Math.min(room, (share * coolJ) / cap);
        if (dT > 0) {
          this.temp[c.i] = this.temp[c.i]! - dT;
          absorbed += Math.min(share, (dT * cap) / coolJ);
          affected++;
        }
      }
      return done(absorbed, affected);
    }

    // 4. Electric (barrier interception + conductive priority & boosted gain on METAL/WATER/GUNPOWDER)
    if (m === 'electric') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, 1.0);
      let affected = absorbed > 0 ? 1 : 0;
      const rem = Math.max(0, amount - absorbed);
      if (rem <= 1e-6) return done(absorbed, affected);
      const cs = cellsInDisk((mt, idx) => mt !== EMPTY && this.charge[idx]! < 99);
      if (cs.length === 0) return done(absorbed, affected);
      const weighted = cs.map((c) => {
        const mt = this.mat[c.i]!;
        const prio =
          mt === METAL || mt === GUNPOWDER
            ? 3.2
            : mt === WATER || mt === BLOOD || mt === ACID
              ? 2.4
              : 0.45;
        return { c, w: c.w * prio };
      });
      const wSum = weighted.reduce((s, xw) => s + xw.w, 0) || 1;
      for (const { c, w } of weighted) {
        const share = (rem * w) / wSum;
        const mt = this.mat[c.i]!;
        const cond = Math.max(0.15, ELEC_COND[mt]!);
        const chargeGain =
          mt === METAL
            ? 14.0
            : mt === GUNPOWDER
              ? 12.0
              : mt === WATER || mt === BLOOD || mt === ACID
                ? 12.5
                : 1.5 + cond * 3.0;
        const room = Math.max(0, 100 - this.charge[c.i]!);
        const addC = Math.min(room, share * chargeGain);
        if (addC > 0) {
          this.charge[c.i] = this.charge[c.i]! + addC;
          const heatFactor = mt === WATER || mt === BLOOD || mt === ACID ? 3.6 : 0.9;
          this.temp[c.i] = clamp(this.temp[c.i]! + addC * heatFactor, -180, 2200);
          absorbed += Math.min(share, addC / chargeGain);
          affected++;
        }
      }
      return done(absorbed, affected);
    }

    // 5. Kinetic (barrier interception + launches movable cells into ballistic particles & cracks solids)
    if (m === 'kinetic') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, 1.0);
      let affected = absorbed > 0 ? 1 : 0;
      const rem = Math.max(0, amount - absorbed);
      if (rem <= 1e-6) return done(absorbed, affected);
      const cs = cellsInDisk((mt) => mt !== EMPTY);
      if (cs.length === 0) return done(absorbed, affected);
      const wSum = cs.reduce((s, c) => s + c.w, 0) || 1;
      for (const c of cs) {
        const share = (rem * c.w) / wSum;
        const mt = this.mat[c.i]!;
        if (isSolid(mt)) {
          const weak = this.weakenFactorAt(c.cx, c.cy);
          const dmg = Math.min(this.integ[c.i]!, share * 28 * weak);
          this.integ[c.i] = this.integ[c.i]! - dmg;
          absorbed += dmg / (28 * weak);
          affected++;
          if (this.integ[c.i]! <= 0) {
            this.mat[c.i] = mt === ICE ? WATER : mt === STONE ? SAND : EMPTY;
            this.crumbled++;
          }
        } else if (this.particles.length < MAX_PARTICLES && !this.isCellAnchored(c.cx, c.cy)) {
          const dx = opts.dirX ?? c.cx + 0.5 - x;
          const dy = opts.dirY ?? c.cy + 0.5 - y;
          const dl = Math.hypot(dx, dy);
          const nx = dl > 1e-4 ? dx / dl : 0;
          const ny = dl > 1e-4 ? dy / dl : 1;
          const v = Math.min(85, Math.sqrt((2 * share * 60) / Math.max(1, MASS[mt]!)) / CELL);
          this.particles.push({
            x: c.cx + 0.5,
            y: c.cy + 0.5,
            vx: nx * v,
            vy: ny * v + 6,
            mat: mt,
            temp: this.temp[c.i]!,
          });
          this.mat[c.i] = EMPTY;
          this.life[c.i] = 0;
          absorbed += share;
          affected++;
        }
      }
      return done(absorbed, affected);
    }

    // 6. Damage (fractures solids & blasts barriers/cells)
    if (m === 'damage') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, 1.0);
      let affected = absorbed > 0 ? 1 : 0;
      const remSolids = Math.max(0, amount - absorbed);
      const cs = remSolids > 0 ? cellsInDisk((mt) => isSolid(mt)) : [];
      if (cs.length > 0) {
        const wSum = cs.reduce((s, c) => s + c.w, 0) || 1;
        for (const c of cs) {
          const share = (remSolids * c.w) / wSum;
          const weak = this.weakenFactorAt(c.cx, c.cy);
          const dmg = Math.min(this.integ[c.i]!, share * 42 * weak);
          this.integ[c.i] = this.integ[c.i]! - dmg;
          if (dmg > 0) {
            absorbed += dmg / (42 * weak);
            affected++;
          }
          if (this.integ[c.i]! <= 0) {
            const mt = this.mat[c.i]!;
            this.mat[c.i] = mt === STONE ? SAND : mt === ICE ? WATER : EMPTY;
            this.crumbled++;
          }
        }
      }
      const rem = amount - absorbed;
      if (rem > 0) {
        const extraBar = this.interceptBarriersAt(x, y, r, rem, 1.0);
        if (extraBar > 0) {
          absorbed += extraBar;
          affected++;
        }
      }
      return done(absorbed, affected);
    }

    // 7. Cohesion (fuses SAND -> STONE & repairs damaged solid integrity -- 0 if nothing loose/damaged!)
    if (m === 'cohesion') {
      let absorbed = 0;
      let affected = 0;
      let rem = amount;

      // Repair damaged solid cells
      const damaged = cellsInDisk((mt, idx) => isSolid(mt) && this.integ[idx]! < MATERIAL_INTEGRITY[mt]!);
      for (const c of damaged) {
        if (rem <= 0.1) break;
        const maxI = MATERIAL_INTEGRITY[this.mat[c.i]!]!;
        const room = maxI - this.integ[c.i]!;
        const addI = Math.min(room, rem * 35);
        this.integ[c.i] = this.integ[c.i]! + addI;
        rem -= addI / 35;
        absorbed += addI / 35;
        affected++;
      }

      // Fuse loose SAND into STONE
      if (rem >= 1.5) {
        const sands = cellsInDisk((mt) => mt === SAND);
        const fuseCost = 2.0;
        const maxFuse = Math.min(sands.length, Math.floor(rem / fuseCost));
        for (let k = 0; k < maxFuse; k++) {
          const c = sands[k]!;
          this.set(c.cx, c.cy, STONE);
          rem -= fuseCost;
          absorbed += fuseCost;
          affected++;
        }
      }

      // Recharge damaged barriers
      if (rem > 0) {
        for (const bar of this.barriers.values()) {
          if (rem <= 0.1) break;
          if (bar.hp >= bar.maxHp) continue;
          if (Math.hypot(bar.x - x, bar.y - y) <= r + bar.radius) {
            const addHp = Math.min(bar.maxHp - bar.hp, rem);
            bar.hp += addHp;
            rem -= addHp;
            absorbed += addHp;
            affected++;
          }
        }
      }
      return done(absorbed, affected);
    }

    // 8. Mana (recharges active barriers + mild charge/spark on non-empty cells)
    if (m === 'mana') {
      let absorbed = 0;
      let affected = 0;
      for (const bar of this.barriers.values()) {
        if (absorbed >= amount) break;
        if (bar.hp >= bar.maxHp) continue;
        if (Math.hypot(bar.x - x, bar.y - y) <= r + bar.radius) {
          const addHp = Math.min(bar.maxHp - bar.hp, amount - absorbed);
          bar.hp += addHp;
          absorbed += addHp;
          affected++;
        }
      }
      const rem = amount - absorbed;
      if (rem > 0) {
        const cs = cellsInDisk((mt, idx) => mt !== EMPTY && this.charge[idx]! < 80);
        if (cs.length > 0) {
          const share = rem / cs.length;
          for (const c of cs) {
            const addC = Math.min(80 - this.charge[c.i]!, share * 0.8);
            this.charge[c.i] = this.charge[c.i]! + addC;
            absorbed += addC;
            if (addC > 0) affected++;
          }
        }
      }
      return done(absorbed, affected);
    }

    return done(0, 0);
  }

  transmuteCells(
    x: number,
    y: number,
    radius: number,
    targetMaterial: number | string,
    budget: number,
  ): { absorbed: number; converted: number } {
    const isKineticPulverize =
      typeof targetMaterial === 'string' && normalizeMeasure(targetMaterial.toLowerCase()) === 'kinetic';
    const matId = isKineticPulverize ? SAND : resolveMaterialId(targetMaterial);
    if (matId === null || !(budget > 0) || !(radius > 0)) {
      return { absorbed: 0, converted: 0 };
    }
    const costPerCell = 1.6;
    const r = Math.max(0.5, radius);
    const candidates: Array<{ cx: number; cy: number; d: number }> = [];
    const x0 = Math.max(0, Math.floor(x - r));
    const x1 = Math.min(this.w - 1, Math.ceil(x + r));
    const y0 = Math.max(0, Math.floor(y - r));
    const y1 = Math.min(this.h - 1, Math.ceil(y + r));

    for (let cy = y0; cy <= y1; cy++) {
      for (let cx = x0; cx <= x1; cx++) {
        const d = Math.hypot(cx + 0.5 - x, cy + 0.5 - y);
        if (d > r) continue;
        const cur = this.mat[this.idx(cx, cy)]!;
        if (isKineticPulverize) {
          if (isSolid(cur)) candidates.push({ cx, cy, d });
        } else if (cur !== EMPTY && cur !== matId) {
          candidates.push({ cx, cy, d });
        }
      }
    }
    candidates.sort((a, b) => a.d - b.d);
    const maxCount = Math.min(candidates.length, Math.floor(budget / costPerCell));
    if (maxCount <= 0) return { absorbed: 0, converted: 0 };
    for (let k = 0; k < maxCount; k++) {
      const c = candidates[k]!;
      this.set(c.cx, c.cy, matId);
    }
    if (isKineticPulverize && maxCount > 0) {
      this.crumbled += maxCount;
      this.pushCallout(x, y, 'SAND!', '#f59e0b');
    }
    return { absorbed: Math.min(budget, maxCount * costPerCell), converted: maxCount };
  }

  excavateCells(
    x: number,
    y: number,
    radius: number,
    power: number,
    hardness = 1.0,
  ): { absorbed: number; carved: number; hitPos?: [number, number] } {
    if (!(power > 0) || !(radius > 0)) return { absorbed: 0, carved: 0 };
    const hScale = Math.max(0.1, hardness);
    const r = Math.max(0.5, radius);
    const candidates: Array<{ cx: number; cy: number; i: number; d: number }> = [];
    const x0 = Math.max(0, Math.floor(x - r));
    const x1 = Math.min(this.w - 1, Math.ceil(x + r));
    const y0 = Math.max(0, Math.floor(y - r));
    const y1 = Math.min(this.h - 1, Math.ceil(y + r));

    for (let cy = y0; cy <= y1; cy++) {
      for (let cx = x0; cx <= x1; cx++) {
        const d = Math.hypot(cx + 0.5 - x, cy + 0.5 - y);
        if (d > r) continue;
        const i = this.idx(cx, cy);
        const m = this.mat[i]!;
        if (isSolid(m) || isPowder(m)) {
          candidates.push({ cx, cy, i, d });
        }
      }
    }
    candidates.sort((a, b) => a.d - b.d);

    let rem = power;
    let absorbed = 0;
    let carved = 0;
    let hitPos: [number, number] | undefined;

    for (const c of candidates) {
      if (rem <= 1e-6) break;
      const m = this.mat[c.i]!;
      const weak = this.weakenFactorAt(c.cx, c.cy);
      const effHard = (MATERIAL_HARDNESS[m]! * hScale) / weak;
      if (isPowder(m)) {
        const cost = Math.max(0.3, 1.2 * effHard);
        if (rem < cost * 0.5) break;
        const spent = Math.min(rem, cost);
        this.mat[c.i] = EMPTY;
        rem -= spent;
        absorbed += spent;
        carved++;
        if (!hitPos) hitPos = [c.cx + 0.5, c.cy + 0.5];
      } else {
        const needed = (this.integ[c.i]! * effHard) / 38;
        const spent = Math.min(rem, needed);
        this.integ[c.i] = this.integ[c.i]! - (spent * 38) / effHard;
        rem -= spent;
        absorbed += spent;
        if (!hitPos && spent > 0) hitPos = [c.cx + 0.5, c.cy + 0.5];
        if (this.integ[c.i]! <= 1e-6) {
          this.mat[c.i] = EMPTY;
          this.integ[c.i] = 0;
          carved++;
          this.crumbled++;
        }
      }
    }
    return { absorbed: Math.min(power, absorbed), carved, ...(hitPos ? { hitPos } : {}) };
  }

  catalyzeCells(
    x: number,
    y: number,
    radius: number,
    boost: number,
    amount: number,
  ): { absorbed: number; reactions: number } {
    if (!(amount > 0) || !(radius > 0)) return { absorbed: 0, reactions: 0 };
    const b = clamp(boost, 0.4, 2.5);
    const r = Math.max(0.6, radius);
    const x0 = Math.max(0, Math.floor(x - r));
    const x1 = Math.min(this.w - 1, Math.ceil(x + r));
    const y0 = Math.max(0, Math.floor(y - r));
    const y1 = Math.min(this.h - 1, Math.ceil(y + r));

    let absorbed = 0;
    let reactions = 0;
    let blasts = 0;

    for (let cy = y0; cy <= y1 && absorbed < amount; cy++) {
      for (let cx = x0; cx <= x1 && absorbed < amount; cx++) {
        if (Math.hypot(cx + 0.5 - x, cy + 0.5 - y) > r) continue;
        const i = this.idx(cx, cy);
        const m = this.mat[i]!;
        if (m === GUNPOWDER && blasts < 8) {
          blasts++;
          this.detonateCell(cx, cy, b);
          absorbed += Math.min(amount - absorbed, 12);
          reactions++;
        } else if (m === OIL) {
          this.set(cx, cy, FIRE);
          this.temp[i] = 460 * b;
          absorbed += Math.min(amount - absorbed, 4);
          reactions++;
        } else if (m === WATER && this.temp[i]! >= 55) {
          this.mat[i] = STEAM;
          this.temp[i] = 135;
          this.life[i] = 4.5;
          absorbed += Math.min(amount - absorbed, 3);
          reactions++;
        } else if (m === ACID) {
          this.life[i] = Math.min(8, this.life[i]! + 2 * b);
          absorbed += Math.min(amount - absorbed, 3);
          reactions++;
        } else if (this.charge[i]! > 15) {
          this.temp[i] = clamp(this.temp[i]! + this.charge[i]! * 2.5 * b, -180, 2200);
          absorbed += Math.min(amount - absorbed, 3);
          reactions++;
        }
      }
    }
    this.reactionCount += reactions;
    return { absorbed: Math.min(amount, absorbed), reactions };
  }

  dispelAt(
    x: number,
    y: number,
    radius: number,
    strength: number,
  ): { absorbed: number; dispelled: number } {
    if (!(strength > 0) || !(radius > 0)) return { absorbed: 0, dispelled: 0 };
    let rem = strength;
    let absorbed = 0;
    let dispelled = 0;

    // 1. Dispel fields
    for (const [fid, f] of [...this.fields.entries()]) {
      if (rem <= 1e-6) break;
      if (Math.hypot(f.x - x, f.y - y) <= radius + f.radius) {
        const cost = Math.max(10, Math.abs(f.strength) * 15);
        if (rem >= cost * 0.5) {
          this.fields.delete(fid);
          const spent = Math.min(rem, cost);
          rem -= spent;
          absorbed += spent;
          dispelled++;
        }
      }
    }

    // 2. Dispel barriers
    for (const bar of [...this.barriers.values()]) {
      if (rem <= 1e-6) break;
      if (barrierDistSand(bar, x, y) <= radius + bar.radius) {
        const res = this.damageBarrier(bar.id, rem);
        if (res.absorbed > 0) {
          rem -= res.absorbed;
          absorbed += res.absorbed;
          if (res.broken) dispelled++;
        }
      }
    }

    // 3. Sever tethers
    for (const [tid, t] of [...this.tethers.entries()]) {
      if (rem <= 1e-6) break;
      if (pointToSegmentDist(x, y, t.ax, t.ay, t.bx, t.by) <= radius) {
        this.tethers.delete(tid);
        const spent = Math.min(rem, 12);
        rem -= spent;
        absorbed += spent;
        dispelled++;
      }
    }

    // 4. Extinguish fire, neutralize acid/poison, drain charge & normalize temperature
    const x0 = Math.max(0, Math.floor(x - radius));
    const x1 = Math.min(this.w - 1, Math.ceil(x + radius));
    const y0 = Math.max(0, Math.floor(y - radius));
    const y1 = Math.min(this.h - 1, Math.ceil(y + radius));
    for (let cy = y0; cy <= y1 && rem > 0.2; cy++) {
      for (let cx = x0; cx <= x1 && rem > 0.2; cx++) {
        if (Math.hypot(cx + 0.5 - x, cy + 0.5 - y) > radius) continue;
        const i = this.idx(cx, cy);
        const m = this.mat[i]!;
        if (m === FIRE || m === ACID || m === POISON) {
          this.mat[i] = EMPTY;
          this.life[i] = 0;
          const cost = Math.min(rem, 1.5);
          rem -= cost;
          absorbed += cost;
          dispelled++;
        }
        if (this.charge[i]! > 2 && rem > 0.1) {
          const take = Math.min(this.charge[i]!, rem * 5);
          this.charge[i] = this.charge[i]! - take;
          rem -= take / 5;
          absorbed += take / 5;
        }
        const tDiff = Math.abs(this.temp[i]! - AMBIENT_TEMP);
        if (tDiff > 25 && rem > 0.1) {
          const pull = Math.min(tDiff, rem * 40);
          this.temp[i] = this.temp[i]! + (this.temp[i]! > AMBIENT_TEMP ? -pull : pull);
          rem -= pull / 40;
          absorbed += pull / 40;
        }
      }
    }

    return { absorbed: Math.min(strength, absorbed), dispelled };
  }

  raycast(
    ox: number,
    oy: number,
    dx: number,
    dy: number,
    maxRange: number,
  ): SandRaycastHit | null {
    const len = Math.hypot(dx, dy);
    if (len < 1e-9 || !(maxRange > 0)) return null;
    const ux = dx / len;
    const uy = dy / len;
    const stepSize = 0.4;
    const steps = Math.max(1, Math.ceil(maxRange / stepSize));

    for (let s = 1; s <= steps; s++) {
      const dist = Math.min(maxRange, (s / steps) * maxRange);
      const px = ox + ux * dist;
      const py = oy + uy * dist;
      const cx = Math.floor(px);
      const cy = Math.floor(py);

      if (!this.inside(cx, cy)) {
        const nx = cx < 0 ? 1 : cx >= this.w ? -1 : 0;
        const ny = cy < 0 ? 1 : cy >= this.h ? -1 : 0;
        return { kind: 'boundary', x: px, y: py, nx: nx || -ux, ny: ny || -uy, dist };
      }

      // Check barriers with full shape awareness (`wall`, `cone`, `polygon`, `ring`, circle)
      for (const bar of this.barriers.values()) {
        if (bar.x2 !== undefined && bar.y2 !== undefined) {
          const wallR = Math.max(0.85, bar.radius);
          const originOut = pointToSegmentDist(ox, oy, bar.x, bar.y, bar.x2, bar.y2) > wallR;
          if (originOut && pointToSegmentDist(px, py, bar.x, bar.y, bar.x2, bar.y2) <= wallR) {
            return {
              kind: 'barrier',
              x: px,
              y: py,
              nx: -ux,
              ny: -uy,
              dist,
              barrierId: bar.id,
            };
          }
        } else if (bar.locus?.shape?.kind === 'cone') {
          const originOut = !pointInConeSectorSand(bar, ox, oy, 0, 0.02);
          if (originOut && Math.hypot(px - bar.x, py - bar.y) > 0.8 && pointInConeSectorSand(bar, px, py, 0, 0.02)) {
            const bdx = px - bar.x;
            const bdy = py - bar.y;
            const bl = Math.hypot(bdx, bdy) || 1;
            return {
              kind: 'barrier',
              x: px,
              y: py,
              nx: bdx / bl,
              ny: bdy / bl,
              dist,
              barrierId: bar.id,
            };
          }
        } else if (bar.locus?.shape?.kind === 'ring') {
          const originOut = Math.hypot(ox - bar.x, oy - bar.y) > bar.radius;
          if (originOut && pointInBarrierShapeSand(bar, px, py, 0)) {
            const bdx = px - bar.x;
            const bdy = py - bar.y;
            const bl = Math.hypot(bdx, bdy) || 1;
            return {
              kind: 'barrier',
              x: px,
              y: py,
              nx: bdx / bl,
              ny: bdy / bl,
              dist,
              barrierId: bar.id,
            };
          }
        } else if (isNonDiskShape(bar.locus)) {
          const originOut = !pointInBarrierShapeSand(bar, ox, oy, 0);
          if (originOut && pointInBarrierShapeSand(bar, px, py, 0)) {
            const bdx = px - bar.x;
            const bdy = py - bar.y;
            const bl = Math.hypot(bdx, bdy) || 1;
            return {
              kind: 'barrier',
              x: px,
              y: py,
              nx: bdx / bl,
              ny: bdy / bl,
              dist,
              barrierId: bar.id,
            };
          }
        } else {
          const originOut = Math.hypot(ox - bar.x, oy - bar.y) > bar.radius;
          if (originOut && Math.hypot(px - bar.x, py - bar.y) <= bar.radius) {
            const bdx = px - bar.x;
            const bdy = py - bar.y;
            const bl = Math.hypot(bdx, bdy) || 1;
            return {
              kind: 'barrier',
              x: px,
              y: py,
              nx: bdx / bl,
              ny: bdy / bl,
              dist,
              barrierId: bar.id,
            };
          }
        }
      }

      const m = this.mat[this.idx(cx, cy)]!;
      if (m !== EMPTY && m !== STEAM && m !== FIRE) {
        return {
          kind: 'cell',
          x: px,
          y: py,
          nx: -ux,
          ny: -uy,
          dist,
          mat: m,
          cell: [cx, cy],
        };
      }
    }
    return null;
  }

  querySubstance(x: number, y: number, radius: number, measure: string): number {
    const m = normalizeMeasure(measure);
    if (!(radius > 0)) return 0;
    const r = Math.max(0.5, radius);
    const x0 = Math.max(0, Math.floor(x - r));
    const x1 = Math.min(this.w - 1, Math.ceil(x + r));
    const y0 = Math.max(0, Math.floor(y - r));
    const y1 = Math.min(this.h - 1, Math.ceil(y + r));

    const matId = MEASURE_TO_MAT[m];
    let total = 0;

    if (matId !== undefined) {
      for (let cy = y0; cy <= y1; cy++) {
        for (let cx = x0; cx <= x1; cx++) {
          if (Math.hypot(cx + 0.5 - x, cy + 0.5 - y) <= r && this.mat[this.idx(cx, cy)] === matId) {
            total += 1;
          }
        }
      }
      return total;
    }

    if (m === 'heat' || m === 'radiance') {
      for (let cy = y0; cy <= y1; cy++) {
        for (let cx = x0; cx <= x1; cx++) {
          if (Math.hypot(cx + 0.5 - x, cy + 0.5 - y) <= r) {
            total += Math.max(0, this.temp[this.idx(cx, cy)]! - AMBIENT_TEMP);
          }
        }
      }
      return total;
    }

    if (m === 'frost') {
      for (let cy = y0; cy <= y1; cy++) {
        for (let cx = x0; cx <= x1; cx++) {
          if (Math.hypot(cx + 0.5 - x, cy + 0.5 - y) <= r) {
            const i = this.idx(cx, cy);
            total += Math.max(0, AMBIENT_TEMP - this.temp[i]!) + (this.mat[i] === ICE ? 25 : 0);
          }
        }
      }
      return total;
    }

    if (m === 'electric') {
      for (let cy = y0; cy <= y1; cy++) {
        for (let cx = x0; cx <= x1; cx++) {
          if (Math.hypot(cx + 0.5 - x, cy + 0.5 - y) <= r) {
            total += this.charge[this.idx(cx, cy)]!;
          }
        }
      }
      return total;
    }

    if (m === 'kinetic') {
      for (const p of this.particles) {
        if (Math.hypot(p.x - x, p.y - y) <= r) {
          total += 0.5 * (MASS[p.mat] ?? 10) * (p.vx * p.vx + p.vy * p.vy) * CELL * CELL;
        }
      }
      return total;
    }

    if (m === 'cohesion') {
      for (let cy = y0; cy <= y1; cy++) {
        for (let cx = x0; cx <= x1; cx++) {
          if (Math.hypot(cx + 0.5 - x, cy + 0.5 - y) <= r) {
            const i = this.idx(cx, cy);
            const mt = this.mat[i]!;
            if (isSolid(mt)) total += Math.max(0, MATERIAL_INTEGRITY[mt]! - this.integ[i]!);
            else if (mt === SAND) total += 10;
          }
        }
      }
      return total;
    }

    if (m === 'damage') {
      for (let cy = y0; cy <= y1; cy++) {
        for (let cx = x0; cx <= x1; cx++) {
          if (Math.hypot(cx + 0.5 - x, cy + 0.5 - y) <= r) {
            const i = this.idx(cx, cy);
            if (isSolid(this.mat[i]!)) total += this.integ[i]!;
          }
        }
      }
      return total;
    }

    if (m === 'mana') {
      for (const bar of this.barriers.values()) {
        if (Math.hypot(bar.x - x, bar.y - y) <= r + bar.radius) total += bar.hp;
      }
      return total;
    }

    return 0;
  }

  metrics(): Record<string, number> {
    const counts = new Int32Array(MATERIAL_COUNT);
    let totalMass = 0;
    let thermalEnergy = 0;
    let totalCharge = 0;
    for (let i = 0; i < this.mat.length; i++) {
      const m = this.mat[i]!;
      counts[m] = counts[m]! + 1;
      if (m !== EMPTY) {
        totalMass += MASS[m]!;
        thermalEnergy += CAPACITY[m]! * Math.max(0, this.temp[i]! - AMBIENT_TEMP);
      }
      totalCharge += this.charge[i]!;
    }
    for (const p of this.particles) {
      totalMass += MASS[p.mat] ?? 10;
    }
    let barrierHp = 0;
    for (const bar of this.barriers.values()) barrierHp += bar.hp;

    return {
      sandCells: counts[SAND]!,
      waterCells: counts[WATER]!,
      stoneCells: counts[STONE]!,
      steamCells: counts[STEAM]!,
      iceCells: counts[ICE]!,
      woodCells: counts[WOOD]!,
      metalCells: counts[METAL]!,
      oilCells: counts[OIL]!,
      lavaCells: counts[LAVA]!,
      acidCells: counts[ACID]!,
      gunpowderCells: counts[GUNPOWDER]!,
      poisonCells: counts[POISON]!,
      slimeCells: counts[SLIME]!,
      bloodCells: counts[BLOOD]!,
      fireCells: counts[FIRE]!,
      particles: this.particles.length,
      crumbled: this.crumbled,
      reactions: this.reactionCount,
      phaseChanges: this.phaseChanges,
      detonations: this.detonations,
      totalMass,
      thermalEnergy,
      totalCharge,
      activeFields: this.fields.size,
      activeBarriers: this.barriers.size,
      totalBarrierHp: barrierHp,
      barriersBroken: this.barriersBrokenCount,
    };
  }
}
