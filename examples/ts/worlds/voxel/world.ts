/**
 * 3D Destructible Voxel Alchemy World (`worlds/voxel/world.ts`).
 *
 * A 3D grid of 1 m blocks (stone, dirt, wood, water, ice, lava, metal, oil, acid, gunpowder,
 * slime) with wandering mobs, 3D force/status fields, intercepting 3D barriers (with broken
 * barrier queue), 3D damped Hooke spring tethers, cellular block reactions, and honest
 * measure absorption & alchemical operations.
 * z is up.
 */
import type { SpatialLocusData } from '../../kits/locus.ts';
import { pointInSpatialLocus, spatialLocusBounds } from '../../kits/physical-shapes.ts';
import { distribute, falloffWeight, makeSpatialFrame } from '../../kits/spatial.ts';
import { clamp } from '../../kits/util.ts';
import { dist, dot, len, norm, sub, type Vec3 } from '../../kits/vec.ts';

export const AIR = 0;
export const STONE = 1;
export const DIRT = 2;
export const WOOD = 3;
export const WATER = 4;
export const ICE = 5;
export const LAVA = 6;
export const METAL = 7;
export const OIL = 8;
export const ACID = 9;
export const GUNPOWDER = 10;
export const SLIME = 11;
export const BLOOD = 12;
export const POISON = 13;

export const BLOCK_NAMES: Record<number, string> = {
  [AIR]: 'air',
  [STONE]: 'stone',
  [DIRT]: 'dirt',
  [WOOD]: 'wood',
  [WATER]: 'water',
  [ICE]: 'ice',
  [LAVA]: 'lava',
  [METAL]: 'metal',
  [OIL]: 'oil',
  [ACID]: 'acid',
  [GUNPOWDER]: 'gunpowder',
  [SLIME]: 'slime',
  [BLOOD]: 'blood',
  [POISON]: 'poison',
};

/** Breakage (J) a solid block absorbs before breaking into AIR. Fluids do not break. */
export const HARDNESS: Record<number, number> = {
  [STONE]: 3000,
  [DIRT]: 800,
  [WOOD]: 1200,
  [ICE]: 600,
  [METAL]: 5500,
  [GUNPOWDER]: 400,
  [SLIME]: 500,
};

/** Heat (J) thresholds for voxel phase transitions and combustion. */
export const WOOD_IGNITES = 2000;
export const OIL_IGNITES = 600;
export const GUNPOWDER_IGNITES = 450;
export const ICE_MELTS = 350;
export const WATER_FREEZES = -400;
export const WATER_BOILS = 5000;

const HEAT_J_PER_UNIT = 55;
const BREAK_J_PER_UNIT = 50;
const KINETIC_J_PER_UNIT = 35;
const PLACE_BLOCK_COST = 14;
const MAX_HEAT_J = 8000;
const MIN_HEAT_J = -2000;
const ACID_MAX_POTENCY = 3600;
const MAX_REACTION_LOG = 48;

export function isFluidBlock(code: number): boolean {
  return (
    code === WATER ||
    code === LAVA ||
    code === OIL ||
    code === ACID ||
    code === BLOOD ||
    code === POISON
  );
}

export function blockCodeFromName(name: string): number | null {
  switch (name) {
    case 'air':
      return AIR;
    case 'stone':
    case 'solid':
      return STONE;
    case 'dirt':
    case 'granular':
    case 'sand':
      return DIRT;
    case 'wood':
      return WOOD;
    case 'water':
    case 'liquid':
      return WATER;
    case 'ice':
      return ICE;
    case 'lava':
      return LAVA;
    case 'metal':
      return METAL;
    case 'oil':
      return OIL;
    case 'acid':
      return ACID;
    case 'gunpowder':
    case 'explosive':
      return GUNPOWDER;
    case 'slime':
      return SLIME;
    case 'blood':
      return BLOOD;
    case 'poison':
      return POISON;
    default:
      return null;
  }
}

function heatBlockPriority(code: number): number {
  switch (code) {
    case GUNPOWDER:
      return 12.0;
    case OIL:
      return 10.0;
    case ICE:
      return 8.0;
    case WOOD:
      return 6.0;
    case SLIME:
      return 3.0;
    case WATER:
    case BLOOD:
    case POISON:
      return 2.5;
    case STONE:
    case METAL:
    case DIRT:
      return 0.15;
    default:
      return 0.5;
  }
}

function frostBlockPriority(code: number): number {
  switch (code) {
    case WATER:
      return 12.0;
    case LAVA:
      return 10.0;
    case OIL:
    case ACID:
    case BLOOD:
    case POISON:
      return 3.0;
    case STONE:
    case METAL:
    case DIRT:
      return 0.15;
    default:
      return 0.5;
  }
}

function raycast3DBarrier(
  origin: Vec3,
  dir: Vec3,
  maxDist: number,
  bar: { center: Vec3; radius: number; locus?: SpatialLocusData },
): { t: number; point: Vec3; normal: Vec3 } | null {
  const loc = bar.locus;
  const shape = loc?.shape;

  if (
    !loc ||
    !shape ||
    shape.kind === 'point' ||
    (shape.kind === 'polygon' && (Math.floor(shape.sides) < 3 || Math.floor(shape.sides) >= 16))
  ) {
    const center = loc ? loc.pos : bar.center;
    const radius = shape?.kind === 'polygon' ? Math.max(0.2, shape.radius) : bar.radius;
    const oc = sub(origin, center);
    const b = dot(oc, dir);
    const c = dot(oc, oc) - radius * radius;
    const disc = b * b - c;
    if (disc < 0) return null;
    const t = -b - Math.sqrt(disc);
    if (t < 0 || t > maxDist) return null;
    const pt: Vec3 = [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t];
    return { t, point: pt, normal: norm(sub(pt, center), [0, 0, 1]) };
  }

  const { forward: f, side, normal: n } = makeSpatialFrame(loc.forward, loc.normal, 3);
  const o = sub(origin, loc.pos);

  if (shape.kind === 'wall') {
    const hx = Math.max(0.05, shape.thickness * 0.5);
    const hy = Math.max(0.1, shape.width * 0.5);
    const hz = hy;
    const lo = [dot(o, f), dot(o, side), dot(o, n)] as const;
    const ld = [dot(dir, f), dot(dir, side), dot(dir, n)] as const;
    const h = [hx, hy, hz] as const;
    let tMin = -Infinity;
    let tMax = maxDist;
    let hitAxis = -1;
    let hitSign = 0;
    for (let axis = 0; axis < 3; axis++) {
      const oa = lo[axis]!;
      const da = ld[axis]!;
      const ha = h[axis]!;
      if (Math.abs(da) < 1e-12) {
        if (oa < -ha || oa > ha) return null;
      } else {
        let t1 = (-ha - oa) / da;
        let t2 = (ha - oa) / da;
        let s1 = -1;
        if (t1 > t2) {
          const tmp = t1;
          t1 = t2;
          t2 = tmp;
          s1 = 1;
        }
        if (t1 > tMin) {
          tMin = t1;
          hitAxis = axis;
          hitSign = s1;
        }
        if (t2 < tMax) tMax = t2;
        if (tMin > tMax) return null;
      }
    }
    if (tMin < 0 || tMin > maxDist) return null;
    const pt: Vec3 = [origin[0] + dir[0] * tMin, origin[1] + dir[1] * tMin, origin[2] + dir[2] * tMin];
    let normal: Vec3;
    if (hitAxis === 0) normal = [f[0] * hitSign, f[1] * hitSign, f[2] * hitSign];
    else if (hitAxis === 1) normal = [side[0] * hitSign, side[1] * hitSign, side[2] * hitSign];
    else if (hitAxis === 2) normal = [n[0] * hitSign, n[1] * hitSign, n[2] * hitSign];
    else normal = norm([-dir[0], -dir[1], -dir[2]], [0, 0, 1]);
    return { t: tMin, point: pt, normal };
  }

  if (shape.kind === 'polygon') {
    const sides = Math.floor(shape.sides);
    const R = Math.max(0.2, shape.radius);
    const halfSlab = R * 0.5;
    const apothem = R * Math.cos(Math.PI / sides);
    const sector = (2 * Math.PI) / sides;
    const halfSector = Math.PI / sides;
    let tMin = -Infinity;
    let tMax = maxDist;
    let hitNormal: Vec3 | null = null;

    const clipHalfSpace = (pNorm: Vec3, distLimit: number): boolean => {
      const num = distLimit - dot(o, pNorm);
      const den = dot(dir, pNorm);
      if (Math.abs(den) < 1e-12) {
        return num >= -1e-9;
      }
      const t = num / den;
      if (den < 0) {
        if (t > tMin) {
          tMin = t;
          hitNormal = pNorm;
        }
      } else {
        if (t < tMax) tMax = t;
      }
      return tMin <= tMax;
    };

    if (!clipHalfSpace(n, halfSlab)) return null;
    if (!clipHalfSpace([-n[0], -n[1], -n[2]], halfSlab)) return null;
    for (let k = 0; k < sides; k++) {
      const theta = k * sector + halfSector;
      const c = Math.cos(theta);
      const s = Math.sin(theta);
      const en: Vec3 = [f[0] * c + side[0] * s, f[1] * c + side[1] * s, f[2] * c + side[2] * s];
      if (!clipHalfSpace(en, apothem)) return null;
    }
    if (tMin < 0 || tMin > maxDist) return null;
    const pt: Vec3 = [origin[0] + dir[0] * tMin, origin[1] + dir[1] * tMin, origin[2] + dir[2] * tMin];
    return { t: tMin, point: pt, normal: hitNormal ?? norm([-dir[0], -dir[1], -dir[2]], [0, 0, 1]) };
  }

  if (shape.kind === 'cone') {
    const R = Math.max(0.2, shape.range);
    const halfAngle = clamp(shape.angle * 0.5, 0.02, Math.PI);
    const cosA = Math.cos(halfAngle);
    let best: { t: number; point: Vec3; normal: Vec3 } | null = null;

    const b = dot(o, dir);
    const c = dot(o, o) - R * R;
    const disc = b * b - c;
    if (disc >= 0) {
      const t = -b - Math.sqrt(disc);
      if (t >= 0 && t <= maxDist) {
        const pt: Vec3 = [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t];
        const rel = sub(pt, loc.pos);
        const rLen = len(rel);
        if (rLen > 1e-9 && dot(rel, f) / rLen >= cosA - 1e-6) {
          const outN = norm(rel, f);
          if (dot(dir, outN) < 0) {
            best = { t, point: pt, normal: outN };
          }
        }
      }
    }

    if (halfAngle < Math.PI - 1e-3) {
      const df = dot(dir, f);
      const of = dot(o, f);
      const cos2 = cosA * cosA;
      const qa = df * df - cos2;
      const qb = 2 * (df * of - dot(dir, o) * cos2);
      const qc = of * of - dot(o, o) * cos2;
      const tryConeT = (t: number) => {
        if (t < 0 || t > maxDist || (best && t >= best.t)) return;
        const pt: Vec3 = [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t];
        const rel = sub(pt, loc.pos);
        const h = dot(rel, f);
        const rLen = len(rel);
        if (h <= 0.05 || rLen > R + 1e-6) return;
        const outN = norm(
          [rel[0] * cos2 - f[0] * h, rel[1] * cos2 - f[1] * h, rel[2] * cos2 - f[2] * h],
          side,
        );
        if (dot(dir, outN) < 0) {
          best = { t, point: pt, normal: outN };
        }
      };
      if (Math.abs(qa) > 1e-12) {
        const dCone = qb * qb - 4 * qa * qc;
        if (dCone >= 0) {
          const sq = Math.sqrt(dCone);
          tryConeT((-qb - sq) / (2 * qa));
          tryConeT((-qb + sq) / (2 * qa));
        }
      } else if (Math.abs(qb) > 1e-12) {
        tryConeT(-qc / qb);
      }
    }
    return best;
  }

  // Ring barrier
  const rOut = Math.max(0.2, shape.outerRadius);
  const rIn = clamp(shape.innerRadius, 0, rOut);
  const d0 = len(o);
  const b = dot(o, dir);
  if (d0 >= rOut) {
    const disc = b * b - (dot(o, o) - rOut * rOut);
    if (disc < 0) return null;
    const t = -b - Math.sqrt(disc);
    if (t < 0 || t > maxDist) return null;
    const pt: Vec3 = [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t];
    return { t, point: pt, normal: norm(sub(pt, loc.pos), [0, 0, 1]) };
  }
  if (d0 <= rIn && rIn > 0.05) {
    const disc = b * b - (dot(o, o) - rIn * rIn);
    if (disc < 0) return null;
    const t = -b + Math.sqrt(disc);
    if (t < 0 || t > maxDist) return null;
    const pt: Vec3 = [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t];
    return { t, point: pt, normal: norm(sub(loc.pos, pt), [0, 0, 1]) };
  }
  return null;
}

export type VoxelFieldKind =
  | 'attract'
  | 'repel'
  | 'vortex'
  | 'levitate'
  | 'accelerate'
  | 'damp'
  | 'weaken'
  | 'anchor'
  | 'cloak';

export interface Mob {
  id: number;
  name: string;
  pos: [number, number, number];
  vel: [number, number, number];
  hp: number;
  maxHp: number;
  mass: number;
  burn: number;
  frost: number;
  wet: number;
  oiled: number;
  charge: number;
  poison: number;
  acidCoat: number;
  blood: number;
  vulnerability: number;
  barrierHp: number;
  anchored: boolean;
  cloaked: boolean;
  lift: number;
  imbued: string | null;
  imbuePower: number;
  patrolAnchor?: [number, number, number];
  patrolAxis?: 'x' | 'y';
  patrolPhase?: number;
}

export interface VoxelReactionLogEntry {
  pos: Vec3;
  text: string;
  color: string;
  ttl: number;
}

export interface VoxelField {
  channelId: number;
  kind: VoxelFieldKind;
  center: [number, number, number];
  radius: number;
  strength: number;
  forward?: [number, number, number];
  axis?: [number, number, number];
  locus?: SpatialLocusData;
}

export interface VoxelFieldSpec {
  kind: VoxelFieldKind;
  center: Vec3;
  radius: number;
  strength?: number;
  forward?: Vec3;
  axis?: Vec3;
  locus?: SpatialLocusData;
}

export interface VoxelBarrier {
  channelId: number;
  center: [number, number, number];
  radius: number;
  hp: number;
  maxHp: number;
  measure: string;
  ownerId?: number;
  locus?: SpatialLocusData;
  alive: boolean;
}

export interface VoxelBarrierSpec {
  center: Vec3;
  radius: number;
  hp: number;
  measure?: string;
  ownerId?: number;
  locus?: SpatialLocusData;
}

export interface VoxelTether {
  channelId: number;
  aId: number;
  bId?: number;
  anchor?: [number, number, number];
  restLength: number;
  stiffness: number;
  damping: number;
  maxForce: number;
}

export interface VoxelTetherSpec {
  aId: number;
  bId?: number;
  anchor?: Vec3;
  restLength?: number;
  stiffness?: number;
  damping?: number;
  maxForce?: number;
}

export interface VoxelApplyOptions {
  dir?: Vec3;
  locus?: SpatialLocusData;
  falloff?: number;
  targetMobId?: number;
  sign?: number;
  isStream?: boolean;
}

export interface VoxelApplyResult {
  absorbed: number;
  mobHits: Mob[];
  blocksAffected: number;
  reactions: string[];
  brokenBarriers: number[];
}

export interface VoxelRaycastHit {
  kind: 'mob' | 'barrier' | 'voxel';
  t: number;
  point: Vec3;
  normal: Vec3;
  id?: number;
  voxel?: [number, number, number];
  block?: number;
}

export interface VoxelSubstanceQuery {
  blockCount: number;
  mobCount: number;
  intensity: number;
  mobs: Mob[];
}

const NEIGHBORS_6: readonly (readonly [number, number, number])[] = [
  [1, 0, 0],
  [-1, 0, 0],
  [0, 1, 0],
  [0, -1, 0],
  [0, 0, 1],
  [0, 0, -1],
];

export class VoxelWorld {
  readonly nx: number;
  readonly ny: number;
  readonly nz: number;
  readonly cells: Uint8Array;
  readonly damage: Float64Array;
  readonly heat: Float64Array;
  readonly mobs: Mob[] = [];
  readonly fields = new Map<number, VoxelField>();
  readonly barriers = new Map<number, VoxelBarrier>();
  readonly tethers = new Map<number, VoxelTether>();
  readonly brokenBarriers: number[] = [];
  readonly reactionLog: VoxelReactionLogEntry[] = [];

  readonly g = 9.81;
  broken = 0;
  burned = 0;
  explosions = 0;
  reactionsCount = 0;
  brokenBarriersTotal = 0;
  t = 0;

  private nextId = 1;
  private stepTick = 0;
  private readonly manualAnchor = new Set<number>();
  private readonly manualCloak = new Set<number>();
  private readonly placementCredit = new Map<number, number>();
  private readonly transmuteCredit = new Map<number, number>();

  constructor(nx: number, ny: number, nz: number, stage = true) {
    this.nx = nx;
    this.ny = ny;
    this.nz = nz;
    this.cells = new Uint8Array(nx * ny * nz);
    this.damage = new Float64Array(nx * ny * nz);
    this.heat = new Float64Array(nx * ny * nz);
    if (stage && nx >= 20 && ny >= 10 && nz >= 8) {
      this.stageAqueductFortress();
    }
  }

  /**
   * Stages a 3D Destructible Voxel Aqueduct Fortress:
   * - Front STONE + WOOD fortress wall with an arched gate & ICE watchtower pillar
   * - Overhead STONE aqueduct channel carrying WATER and LAVA separated by a thin ICE/WOOD sluice
   * - Recessed GUNPOWDER + OIL magazine vault below the aqueduct bridge
   * - 4 patrolling 3D mobs in front of the gate and atop the bridge walkways
   */
  stageAqueductFortress(): void {
    this.cells.fill(AIR);
    this.damage.fill(0);
    this.heat.fill(0);
    this.mobs.length = 0;
    this.reactionLog.length = 0;
    this.placementCredit.clear();
    this.transmuteCredit.clear();
    this.nextId = 1;

    // 1. Solid bedrock/stone ground foundation (z = 0..1)
    this.fill(0, 0, 0, this.nx - 1, this.ny - 1, 1, STONE);

    // 2. Front destructible STONE + WOOD fortress wall (x = 8..9) with arched gate & ICE watchtower
    this.fill(8, 1, 2, 9, 3, 4, STONE);
    this.fill(8, 8, 2, 9, 10, 4, STONE);
    // Battlement merlons
    this.setCell(8, 1, 5, STONE);
    this.setCell(8, 3, 5, STONE);
    this.setCell(8, 8, 5, STONE);
    // Wood gatehouse jambs & overhead arch lintel (open arched gate at y = 5..6, z = 2..3)
    this.fill(8, 4, 2, 9, 4, 4, WOOD);
    this.fill(8, 7, 2, 9, 7, 4, WOOD);
    this.fill(8, 5, 4, 9, 6, 4, WOOD);
    this.fill(8, 5, 2, 9, 6, 3, AIR);
    // Tall ICE watchtower pillar at the north corner
    this.fill(8, 9, 2, 9, 10, Math.min(this.nz - 1, 7), ICE);

    // 3. Overhead STONE aqueduct bridge & dual-fluid trough (x = 12..24, z = 5..6)
    const xEnd = Math.min(this.nx - 2, 24);
    // Supporting bridge piers (west & east) with vaulted pass-through
    this.fill(12, 3, 2, 12, 4, 4, STONE);
    this.fill(12, 7, 2, 12, 8, 4, STONE);
    this.fill(xEnd - 1, 3, 2, xEnd, 8, 4, STONE);
    this.fill(xEnd - 1, 5, 2, xEnd, 6, 3, AIR);
    // Aqueduct floor deck (z = 5)
    this.fill(12, 3, 5, xEnd, 8, 5, STONE);
    // Aqueduct side walls & end caps (z = 6)
    this.fill(12, 4, 6, xEnd, 4, 6, STONE);
    this.fill(12, 7, 6, xEnd, 7, 6, STONE);
    this.fill(12, 4, 6, 12, 7, 6, STONE);
    this.fill(xEnd, 4, 6, xEnd, 7, 6, STONE);
    // West channel WATER, center thin ICE/WOOD sluice, East channel LAVA
    this.fill(13, 5, 6, 16, 6, 6, WATER);
    this.fill(17, 5, 6, 17, 6, 6, ICE);
    this.fill(18, 5, 6, 18, 6, 6, WOOD);
    this.fill(19, 5, 6, xEnd - 1, 6, 6, LAVA);

    // 4. Recessed GUNPOWDER + OIL magazine vault sheltered beneath the aqueduct bridge (x = 15..17, z = 2)
    this.fill(15, 4, 2, 17, 4, 2, STONE);
    this.fill(15, 7, 2, 17, 7, 2, STONE);
    this.fill(15, 5, 2, 16, 6, 2, GUNPOWDER);
    this.fill(17, 5, 2, 17, 6, 2, OIL);

    // 5. Four 3D mobs patrolling in front of the gate and atop the bridge walkways
    const m1 = this.addMob([6.5, 5.5, 2.5], 200, 60, 'gate_guard');
    m1.patrolAnchor = [6.5, 5.5, 2.5];
    m1.patrolAxis = 'y';
    m1.patrolPhase = 0;

    const m2 = this.addMob([10.5, 5.5, 2.5], 200, 60, 'vault_warden');
    m2.patrolAnchor = [10.5, 5.5, 2.5];
    m2.patrolAxis = 'y';
    m2.patrolPhase = 1.6;

    const m3 = this.addMob([16.5, 3.5, 6.2], 180, 55, 'aqueduct_sentry_n');
    m3.patrolAnchor = [16.5, 3.5, 6.2];
    m3.patrolAxis = 'x';
    m3.patrolPhase = 0.7;

    const m4 = this.addMob([20.5, 8.5, 6.2], 180, 55, 'aqueduct_sentry_s');
    m4.patrolAnchor = [20.5, 8.5, 6.2];
    m4.patrolAxis = 'x';
    m4.patrolPhase = 2.4;
  }

  logReaction(pos: Vec3, text: string, color: string, ttl = 1.6): void {
    this.reactionLog.push({
      pos: [pos[0], pos[1], pos[2]],
      text,
      color,
      ttl,
    });
    if (this.reactionLog.length > MAX_REACTION_LOG) {
      this.reactionLog.splice(0, this.reactionLog.length - MAX_REACTION_LOG);
    }
  }

  idx(x: number, y: number, z: number): number {
    return x + this.nx * (y + this.ny * z);
  }

  inside(x: number, y: number, z: number): boolean {
    return x >= 0 && y >= 0 && z >= 0 && x < this.nx && y < this.ny && z < this.nz;
  }

  at(x: number, y: number, z: number): number {
    return this.inside(x, y, z) ? this.cells[this.idx(x, y, z)]! : STONE;
  }

  setCell(x: number, y: number, z: number, block: number): void {
    if (!this.inside(x, y, z)) return;
    const i = this.idx(x, y, z);
    this.cells[i] = block;
    this.damage[i] = 0;
    if (block === LAVA) this.heat[i] = Math.max(this.heat[i]!, 2400);
    else if (block === ICE) this.heat[i] = Math.min(this.heat[i]!, -500);
    else if (block === AIR) this.heat[i] = 0;
  }

  solidAt(p: Vec3): boolean {
    const c = this.at(Math.floor(p[0]), Math.floor(p[1]), Math.floor(p[2]));
    return c !== AIR && !isFluidBlock(c);
  }

  fill(x0: number, y0: number, z0: number, x1: number, y1: number, z1: number, m: number): void {
    for (let z = z0; z <= z1; z++) {
      for (let y = y0; y <= y1; y++) {
        for (let x = x0; x <= x1; x++) {
          this.setCell(x, y, z, m);
        }
      }
    }
  }

  addMob(pos: Vec3, hp = 200, mass = 60, name?: string): Mob {
    const id = this.nextId++;
    const m: Mob = {
      id,
      name: name ?? `mob_${id}`,
      pos: [pos[0], pos[1], pos[2]],
      vel: [0, 0, 0],
      hp,
      maxHp: hp,
      mass,
      burn: 0,
      frost: 0,
      wet: 0,
      oiled: 0,
      charge: 0,
      poison: 0,
      acidCoat: 0,
      blood: 0,
      vulnerability: 0,
      barrierHp: 0,
      anchored: false,
      cloaked: false,
      lift: 0,
      imbued: null,
      imbuePower: 0,
    };
    this.mobs.push(m);
    this.syncFieldAndBarrierState();
    return m;
  }

  alive(): Mob[] {
    return this.mobs.filter((m) => m.hp > 0);
  }

  mobById(id: number): Mob | undefined {
    const m = this.mobs.find((x) => x.id === id);
    return m && m.hp > 0 ? m : undefined;
  }

  // ---- Reversible Fields, Barriers, Tethers -------------------------------------------

  setField(channelId: number, spec: VoxelFieldSpec): VoxelField {
    const f: VoxelField = {
      channelId,
      kind: spec.kind,
      center: [spec.center[0], spec.center[1], spec.center[2]],
      radius: Math.max(0.1, spec.radius),
      strength: spec.strength ?? 1,
      ...(spec.forward ? { forward: [spec.forward[0], spec.forward[1], spec.forward[2]] as [number, number, number] } : {}),
      ...(spec.axis ? { axis: [spec.axis[0], spec.axis[1], spec.axis[2]] as [number, number, number] } : {}),
      ...(spec.locus ? { locus: spec.locus } : {}),
    };
    this.fields.set(channelId, f);
    this.syncFieldAndBarrierState();
    return f;
  }

  moveField(channelId: number, center: Vec3): void {
    const f = this.fields.get(channelId);
    if (!f) return;
    f.center = [center[0], center[1], center[2]];
    if (f.locus) f.locus = { ...f.locus, pos: [center[0], center[1], center[2]] };
    this.syncFieldAndBarrierState();
  }

  removeField(channelId: number): boolean {
    const removed = this.fields.delete(channelId);
    if (removed) this.syncFieldAndBarrierState();
    return removed;
  }

  setBarrier(channelId: number, spec: VoxelBarrierSpec): VoxelBarrier {
    const maxHp = Math.max(1, spec.hp);
    const bar: VoxelBarrier = {
      channelId,
      center: [spec.center[0], spec.center[1], spec.center[2]],
      radius: Math.max(0.25, spec.radius),
      hp: maxHp,
      maxHp,
      measure: spec.measure ?? 'solid',
      ...(spec.ownerId !== undefined ? { ownerId: spec.ownerId } : {}),
      ...(spec.locus ? { locus: { ...spec.locus, pos: [spec.center[0], spec.center[1], spec.center[2]] } } : {}),
      alive: true,
    };
    this.barriers.set(channelId, bar);
    this.syncFieldAndBarrierState();
    return bar;
  }

  moveBarrier(channelId: number, center: Vec3): void {
    const bar = this.barriers.get(channelId);
    if (!bar) return;
    bar.center = [center[0], center[1], center[2]];
    if (bar.locus) bar.locus = { ...bar.locus, pos: [center[0], center[1], center[2]] };
    this.syncFieldAndBarrierState();
  }

  removeBarrier(channelId: number): boolean {
    const removed = this.barriers.delete(channelId);
    if (removed) this.syncFieldAndBarrierState();
    return removed;
  }

  setTether(channelId: number, spec: VoxelTetherSpec): VoxelTether | null {
    const a = this.mobById(spec.aId);
    if (!a) return null;
    const b = spec.bId !== undefined ? this.mobById(spec.bId) : undefined;
    const posB: Vec3 | undefined = b ? b.pos : spec.anchor;
    if (!posB) return null;
    const tether: VoxelTether = {
      channelId,
      aId: spec.aId,
      ...(spec.bId !== undefined ? { bId: spec.bId } : {}),
      ...(spec.anchor ? { anchor: [spec.anchor[0], spec.anchor[1], spec.anchor[2]] as [number, number, number] } : {}),
      restLength: Math.max(0.1, spec.restLength ?? dist(a.pos, posB)),
      stiffness: Math.max(0.1, spec.stiffness ?? 90),
      damping: Math.max(0, spec.damping ?? 14),
      maxForce: Math.max(20, spec.maxForce ?? 2500),
    };
    this.tethers.set(channelId, tether);
    return tether;
  }

  removeTether(channelId: number): boolean {
    return this.tethers.delete(channelId);
  }

  drainBrokenBarriers(): number[] {
    return this.brokenBarriers.splice(0, this.brokenBarriers.length);
  }

  private fieldContains(f: VoxelField, p: Vec3, pad: number): number {
    if (f.locus) {
      const c = pointInSpatialLocus(p, f.locus, 3, pad);
      return c.inside ? c.dist : -1;
    }
    const d = dist(f.center, p);
    return d <= f.radius + pad ? d : -1;
  }

  private barrierContains(bar: VoxelBarrier, p: Vec3, pad: number): boolean {
    if (bar.locus && bar.locus.shape && bar.locus.shape.kind !== 'point') {
      return pointInSpatialLocus(p, bar.locus, 3, pad).inside;
    }
    return dist(bar.center, p) <= bar.radius + pad;
  }

  private syncFieldAndBarrierState(): void {
    for (const bar of this.barriers.values()) {
      if (bar.ownerId !== undefined) {
        const owner = this.mobById(bar.ownerId);
        if (owner) {
          bar.center = [owner.pos[0], owner.pos[1], owner.pos[2]];
          if (bar.locus) bar.locus = { ...bar.locus, pos: [owner.pos[0], owner.pos[1], owner.pos[2]] };
        }
      }
    }
    for (const m of this.mobs) {
      if (m.hp <= 0) {
        m.anchored = false;
        m.cloaked = false;
        m.barrierHp = 0;
        m.vulnerability = 0;
        continue;
      }
      let weakenSum = 0;
      let anchored = this.manualAnchor.has(m.id);
      let cloaked = this.manualCloak.has(m.id);
      for (const f of this.fields.values()) {
        if (this.fieldContains(f, m.pos, 0.4) < 0) continue;
        if (f.kind === 'weaken') weakenSum += Math.max(0, f.strength);
        else if (f.kind === 'anchor') anchored = true;
        else if (f.kind === 'cloak') cloaked = true;
      }
      let bHp = 0;
      for (const bar of this.barriers.values()) {
        if (!bar.alive || bar.hp <= 0) continue;
        if (bar.ownerId === m.id || this.barrierContains(bar, m.pos, 0.4)) {
          bHp += bar.hp;
        }
      }
      m.anchored = anchored;
      m.cloaked = cloaked;
      m.barrierHp = bHp;
      m.vulnerability = clamp((m.poison + m.acidCoat) * 0.012 + weakenSum * 0.5, 0, 3);
    }
  }

  private pushBrokenBarrier(channelId: number): void {
    if (!this.brokenBarriers.includes(channelId)) {
      this.brokenBarriers.push(channelId);
    }
    this.brokenBarriersTotal++;
  }

  damageBarrier(channelId: number, amount: number): { absorbed: number; broken: boolean } {
    const bar = this.barriers.get(channelId);
    if (!bar || !bar.alive || bar.hp <= 0 || !(amount > 0)) return { absorbed: 0, broken: false };
    const dealt = Math.min(bar.hp, amount);
    bar.hp -= dealt;
    let broken = false;
    if (bar.hp <= 1e-9) {
      bar.hp = 0;
      bar.alive = false;
      this.barriers.delete(channelId);
      this.pushBrokenBarrier(channelId);
      this.logReaction(bar.center, 'DISPEL!', '#22d3ee');
      broken = true;
    }
    this.syncFieldAndBarrierState();
    return { absorbed: dealt, broken };
  }

  interceptBarriers(
    pos: Vec3,
    damage: number,
    measure: string,
    ownerId?: number,
  ): { intercepted: number; remaining: number; broken: number[] } {
    if (!(damage > 0)) return { intercepted: 0, remaining: 0, broken: [] };
    let remaining = damage;
    let intercepted = 0;
    const broken: number[] = [];

    for (const [channelId, bar] of [...this.barriers.entries()]) {
      if (!bar.alive || bar.hp <= 0 || remaining <= 1e-12) continue;
      const isDirectionalCone = bar.locus?.shape?.kind === 'cone';
      const covers =
        (!isDirectionalCone && ownerId !== undefined && bar.ownerId === ownerId) ||
        this.barrierContains(bar, pos, 0.45);
      if (!covers) continue;
      const mult =
        (measure === 'heat' || measure === 'lava') && bar.measure === 'ice'
          ? 1.5
          : measure === 'acid' && (bar.measure === 'solid' || bar.measure === 'metal')
            ? 1.35
            : 1.0;
      const effIncoming = remaining * mult;
      const absorbedHp = Math.min(bar.hp, effIncoming);
      bar.hp -= absorbedHp;
      const spent = absorbedHp / mult;
      intercepted += spent;
      remaining -= spent;
      if (bar.hp <= 1e-9) {
        bar.hp = 0;
        bar.alive = false;
        this.barriers.delete(channelId);
        broken.push(channelId);
        this.pushBrokenBarrier(channelId);
        this.logReaction(bar.center, 'SHATTER!', '#22d3ee');
      }
    }
    if (intercepted > 0) this.syncFieldAndBarrierState();
    return { intercepted, remaining: Math.max(0, remaining), broken };
  }

  private damageMob(m: Mob, raw: number, measure: string, outBroken: number[]): number {
    if (m.hp <= 0 || !(raw > 0)) return 0;
    const inter = this.interceptBarriers(m.pos, raw, measure, m.id);
    for (const id of inter.broken) outBroken.push(id);
    let absorbed = inter.intercepted;
    if (inter.remaining > 0 && m.hp > 0) {
      const mult = 1 + m.vulnerability;
      const dealt = Math.min(m.hp, inter.remaining * mult);
      m.hp -= dealt;
      absorbed += dealt / mult;
      if (m.hp <= 1e-9) m.hp = 0;
    }
    return Math.min(raw, absorbed);
  }

  // ---- Block-level Operations & Reactions ---------------------------------------------

  /** Breakage on a block; returns Joules honestly absorbed. */
  breakBlock(i: number, joules: number): number {
    const c = this.cells[i]!;
    const hard = HARDNESS[c];
    if (hard === undefined || !(joules > 0)) return 0;
    const used = Math.min(joules, Math.max(0, hard - this.damage[i]!));
    this.damage[i]! += used;
    if (this.damage[i]! >= hard - 1e-9) {
      this.cells[i] = AIR;
      this.damage[i] = 0;
      this.heat[i] = 0;
      this.broken++;
    }
    return used;
  }

  /** Heat a block honestly up to MAX_HEAT_J; triggers phase change / combustion. */
  heatBlock(i: number, joules: number): number {
    const c = this.cells[i]!;
    if (c === AIR || !(joules > 0)) return 0;
    const room = Math.max(0, MAX_HEAT_J - this.heat[i]!);
    const used = Math.min(joules, room);
    if (used <= 0) return 0;
    this.heat[i]! += used;

    if (c === ICE && this.heat[i]! >= ICE_MELTS) {
      this.cells[i] = WATER;
      this.heat[i] = 0;
      this.damage[i] = 0;
      this.reactionsCount++;
    } else if (c === WOOD && this.heat[i]! >= WOOD_IGNITES) {
      this.cells[i] = AIR;
      this.damage[i] = 0;
      this.heat[i] = 0;
      this.burned++;
      this.reactionsCount++;
    } else if (c === OIL && this.heat[i]! >= OIL_IGNITES) {
      this.cells[i] = AIR;
      this.damage[i] = 0;
      this.heat[i] = 0;
      this.burned++;
      this.reactionsCount++;
    } else if ((c === WATER || c === BLOOD || c === POISON) && this.heat[i]! >= WATER_BOILS) {
      this.cells[i] = AIR;
      this.damage[i] = 0;
      this.heat[i] = 0;
      this.reactionsCount++;
    }
    return used;
  }

  /** Cool a block down to a floor of MIN_HEAT_J; freezes WATER into ICE. */
  coolBlock(i: number, joules: number): number {
    const c = this.cells[i]!;
    if (c === AIR || !(joules > 0)) return 0;
    const room = Math.max(0, this.heat[i]! - MIN_HEAT_J);
    const used = Math.min(joules, room);
    if (used <= 0) return 0;
    this.heat[i]! -= used;
    if (c === WATER && this.heat[i]! <= WATER_FREEZES) {
      this.cells[i] = ICE;
      this.damage[i] = 0;
      this.reactionsCount++;
    } else if (c === LAVA && this.heat[i]! <= 0) {
      this.cells[i] = STONE;
      this.damage[i] = 0;
      this.reactionsCount++;
    }
    return used;
  }

  private detonateVoxel(cx: number, cy: number, cz: number, reactions: string[], brokenBarriers: number[]): void {
    const ci = this.idx(cx, cy, cz);
    this.cells[ci] = AIR;
    this.damage[ci] = 0;
    this.heat[ci] = 0;
    this.explosions++;
    this.reactionsCount++;
    reactions.push(`gunpowder_crater:${cx},${cy},${cz}`);
    this.logReaction([cx + 0.5, cy + 0.5, cz + 0.5], 'DETONATE!', '#ef4444', 2.0);

    const R = 2;
    const origin: Vec3 = [cx + 0.5, cy + 0.5, cz + 0.5];
    for (let dz = -R; dz <= R; dz++) {
      for (let dy = -R; dy <= R; dy++) {
        for (let dx = -R; dx <= R; dx++) {
          const x = cx + dx;
          const y = cy + dy;
          const z = cz + dz;
          if (!this.inside(x, y, z)) continue;
          const d = Math.hypot(dx, dy, dz);
          if (d > R + 0.4) continue;
          const j = this.idx(x, y, z);
          const c = this.cells[j]!;
          if (c === AIR) continue;
          const w = Math.max(0.2, 1 - d / (R + 0.5));
          this.heat[j] = clamp(this.heat[j]! + 900 * w, MIN_HEAT_J, MAX_HEAT_J);
          if (c !== WATER && c !== LAVA) {
            this.breakBlock(j, 1900 * w);
          }
        }
      }
    }

    for (const m of this.alive()) {
      const d = dist(origin, m.pos);
      if (d > 4.2) continue;
      const w = Math.max(0.15, 1 - d / 4.2);
      this.damageMob(m, 75 * w, 'heat', brokenBarriers);
      m.burn = clamp(m.burn + 25 * w, 0, 100);
      if (!m.anchored) {
        const dir = norm(sub(m.pos, origin), [0, 0, 1]);
        m.vel[0] += dir[0] * 10 * w;
        m.vel[1] += dir[1] * 10 * w;
        m.vel[2] += (Math.abs(dir[2]) + 0.4) * 10 * w;
      }
    }
  }

  private blocksIn(
    center: Vec3,
    radius: number,
    accept: (code: number) => boolean,
    opts?: { locus?: SpatialLocusData; falloff?: number },
  ): Array<{ i: number; x: number; y: number; z: number; w: number }> {
    const out: Array<{ i: number; x: number; y: number; z: number; w: number }> = [];
    const falloff = opts?.falloff ?? 0.5;
    let x0: number;
    let y0: number;
    let z0: number;
    let x1: number;
    let y1: number;
    let z1: number;
    if (opts?.locus) {
      const b = spatialLocusBounds(opts.locus, 3);
      x0 = Math.floor(b.min[0]) - 1;
      y0 = Math.floor(b.min[1]) - 1;
      z0 = Math.floor(b.min[2]) - 1;
      x1 = Math.ceil(b.max[0]) + 1;
      y1 = Math.ceil(b.max[1]) + 1;
      z1 = Math.ceil(b.max[2]) + 1;
    } else {
      const R = Math.ceil(radius) + 1;
      const cx = Math.floor(center[0]);
      const cy = Math.floor(center[1]);
      const cz = Math.floor(center[2]);
      x0 = cx - R;
      y0 = cy - R;
      z0 = cz - R;
      x1 = cx + R;
      y1 = cy + R;
      z1 = cz + R;
    }
    for (let z = z0; z <= z1; z++) {
      for (let y = y0; y <= y1; y++) {
        for (let x = x0; x <= x1; x++) {
          if (!this.inside(x, y, z)) continue;
          const i = this.idx(x, y, z);
          if (!accept(this.cells[i]!)) continue;
          const p: Vec3 = [x + 0.5, y + 0.5, z + 0.5];
          if (opts?.locus) {
            const c = pointInSpatialLocus(p, opts.locus, 3, 0.5);
            if (c.inside) out.push({ i, x, y, z, w: Math.max(c.falloff, 0.05) });
          } else {
            const d = dist(center, p);
            if (d <= radius + 0.5) {
              out.push({
                i,
                x,
                y,
                z,
                w: Math.max(falloffWeight(Math.min(d, Math.max(radius, 1e-6)), Math.max(radius, 1e-6), falloff), 0.05),
              });
            }
          }
        }
      }
    }
    return out;
  }

  private mobsIn(center: Vec3, radius: number, opts?: VoxelApplyOptions): Array<{ m: Mob; w: number }> {
    if (opts?.targetMobId !== undefined) {
      const m = this.mobById(opts.targetMobId);
      return m ? [{ m, w: 1 }] : [];
    }
    const falloff = opts?.falloff ?? 0.5;
    const out: Array<{ m: Mob; w: number }> = [];
    for (const m of this.alive()) {
      if (opts?.locus) {
        const c = pointInSpatialLocus(m.pos, opts.locus, 3, 0.4);
        if (c.inside) out.push({ m, w: Math.max(c.falloff, 0.05) });
      } else {
        const d = dist(center, m.pos);
        if (d <= radius + 0.4) {
          out.push({
            m,
            w: Math.max(falloffWeight(Math.min(d, Math.max(radius, 1e-6)), Math.max(radius, 1e-6), falloff), 0.05),
          });
        }
      }
    }
    return out;
  }

  private placeBlocksWithCredit(
    blockCode: number,
    air: ReadonlyArray<{ x: number; y: number; z: number }>,
    budget: number,
  ): { absorbed: number; placed: number } {
    if (!(budget > 0) || air.length === 0) return { absorbed: 0, placed: 0 };
    const prev = this.placementCredit.get(blockCode) ?? 0;
    const maxTotal = air.length * PLACE_BLOCK_COST;
    const usable = Math.min(budget, Math.max(0, maxTotal - prev));
    if (!(usable > 0)) return { absorbed: 0, placed: 0 };
    const total = prev + usable;
    const n = Math.min(air.length, Math.floor(total / PLACE_BLOCK_COST));
    for (let k = 0; k < n; k++) {
      const b = air[k]!;
      this.setCell(b.x, b.y, b.z, blockCode);
    }
    const remAir = air.length - n;
    if (remAir <= 0) {
      const needed = Math.max(0, n * PLACE_BLOCK_COST - prev);
      this.placementCredit.set(blockCode, 0);
      return { absorbed: clamp(needed, 0, budget), placed: n };
    }
    const leftover = clamp(total - n * PLACE_BLOCK_COST, 0, PLACE_BLOCK_COST - 1e-9);
    this.placementCredit.set(blockCode, leftover);
    return { absorbed: clamp(usable, 0, budget), placed: n };
  }

  private airCellsSortedNear(
    center: Vec3,
    radius: number,
    opts?: VoxelApplyOptions,
  ): Array<{ i: number; x: number; y: number; z: number; w: number }> {
    return this.blocksIn(center, radius, (c) => c === AIR, {
      ...(opts?.locus ? { locus: opts.locus } : {}),
      falloff: 0,
    }).sort((a, b) => {
      const da = Math.hypot(a.x + 0.5 - center[0], a.y + 0.5 - center[1], a.z + 0.5 - center[2]);
      const db = Math.hypot(b.x + 0.5 - center[0], b.y + 0.5 - center[1], b.z + 0.5 - center[2]);
      return da - db;
    });
  }

  /** Imbues a single mob with `measure` and synchronizes its physical coating fields. */
  imbueMob(m: Mob, measure: string, share: number): number {
    if (m.hp <= 0 || !(share > 0)) return 0;
    const base = m.imbued === measure ? m.imbuePower : 0;
    const room = Math.max(0, 100 - base);
    const gain = Math.min(room, share * 2);
    if (gain <= 0) return 0;
    const used = gain / 2;
    m.imbued = measure;
    m.imbuePower = clamp(base + gain, 0, 100);
    const coatGain = clamp(used * 1.15, 0, 55);
    switch (measure) {
      case 'oil':
        m.oiled = clamp(m.oiled + coatGain, 0, 100);
        break;
      case 'water':
      case 'liquid':
        m.wet = clamp(m.wet + coatGain, 0, 100);
        m.burn = Math.max(0, m.burn - coatGain * 0.5);
        break;
      case 'poison':
        m.poison = clamp(m.poison + coatGain, 0, 100);
        break;
      case 'acid':
        m.acidCoat = clamp(m.acidCoat + coatGain, 0, 100);
        break;
      case 'heat':
      case 'lava':
        m.burn = clamp(m.burn + coatGain, 0, 100);
        break;
      case 'frost':
      case 'ice':
        m.frost = clamp(m.frost + coatGain, 0, 100);
        break;
      case 'electricity':
      case 'electric':
        m.charge = clamp(m.charge + coatGain, 0, 100);
        break;
      case 'blood':
        m.blood = clamp(m.blood + coatGain, 0, 100);
        m.burn = Math.max(0, m.burn - coatGain * 0.4);
        break;
      default:
        break;
    }
    this.syncFieldAndBarrierState();
    return used;
  }

  // ---- Honest Measure Application & Domain Operations ---------------------------------

  applyMeasure(
    measure: string,
    amount: number,
    center: Vec3,
    radius = 2.0,
    opts?: VoxelApplyOptions,
  ): VoxelApplyResult {
    const reactions: string[] = [];
    const brokenBarriers: number[] = [];
    const mobHits: Mob[] = [];
    let blocksAffected = 0;
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, mobHits, blocksAffected, reactions, brokenBarriers };
    }
    const sign = opts?.sign !== undefined && opts.sign < 0 ? -1 : 1;

    // 1. Direct voxel placement for non-offensive matter measures with positive sign.
    const placeCode =
      measure === 'solid' ||
      measure === 'stone' ||
      measure === 'dirt' ||
      measure === 'granular' ||
      measure === 'wood' ||
      measure === 'water' ||
      measure === 'liquid' ||
      measure === 'ice' ||
      measure === 'metal' ||
      measure === 'oil' ||
      measure === 'gunpowder' ||
      measure === 'slime' ||
      measure === 'blood'
        ? blockCodeFromName(measure)
        : null;

    if (placeCode !== null && sign > 0 && opts?.targetMobId === undefined) {
      const air = this.airCellsSortedNear(center, radius, opts);
      const isCoatingLiquid =
        measure === 'water' || measure === 'liquid' || measure === 'oil' || measure === 'blood';
      const mobs = isCoatingLiquid ? this.mobsIn(center, radius, opts) : [];
      let abs = 0;

      if (isCoatingLiquid && mobs.length > 0) {
        const coatBudget = air.length > 0 ? amount * 0.35 : amount;
        const shares = distribute(coatBudget, mobs.map((t) => t.w));
        mobs.forEach(({ m }, k) => {
          const s = shares[k]!;
          let used = 0;
          if (measure === 'oil') {
            const room = Math.max(0, 100 - m.oiled);
            const add = Math.min(room, s * 1.5);
            m.oiled += add;
            used = add / 1.5;
          } else if (measure === 'blood') {
            if (m.burn > 0) {
              const q = Math.min(m.burn, s * 2);
              m.burn -= q;
              used += q / 2;
            }
            const remS = Math.max(0, s - used);
            if (remS > 0) {
              const add = Math.min(Math.max(0, 100 - m.blood), remS * 1.5);
              m.blood += add;
              used += add / 1.5;
            }
          } else {
            const room = Math.max(0, 100 - m.wet);
            const add = Math.min(room, s * 1.6);
            m.wet += add;
            m.burn = Math.max(0, m.burn - add * 0.8);
            used = add / 1.6;
          }
          if (used > 0) {
            abs += Math.min(s, used);
            mobHits.push(m);
          }
        });
      }

      const remPlace = Math.max(0, amount - abs);
      if (air.length > 0 && remPlace > 0) {
        const placed = this.placeBlocksWithCredit(placeCode, air, remPlace);
        abs += placed.absorbed;
        blocksAffected += placed.placed;
      }

      return {
        absorbed: clamp(abs, 0, amount),
        mobHits,
        blocksAffected,
        reactions,
        brokenBarriers,
      };
    }

    const mobs = this.mobsIn(center, radius, opts);
    let absorbed = 0;

    // 2. Intercept enclosing barriers BEFORE distributing offensive measures to blocks/mobs behind them.
    const isOffensive =
      measure === 'heat' ||
      measure === 'lava' ||
      measure === 'frost' ||
      measure === 'kinetic' ||
      measure === 'electricity' ||
      measure === 'acid' ||
      measure === 'poison' ||
      measure === 'damage' ||
      measure === 'pierce' ||
      measure === 'slash' ||
      measure === 'blunt' ||
      measure === 'radiance' ||
      (measure === 'cohesion' && sign < 0);

    let remAmount = amount;
    if (isOffensive) {
      const inter = this.interceptBarriers(center, remAmount, measure, opts?.targetMobId);
      if (inter.intercepted > 0) {
        absorbed += inter.intercepted;
        remAmount = inter.remaining;
        for (const id of inter.broken) brokenBarriers.push(id);
      }
      if (remAmount <= 1e-9) {
        this.syncFieldAndBarrierState();
        return {
          absorbed: clamp(absorbed, 0, amount),
          mobHits,
          blocksAffected,
          reactions,
          brokenBarriers,
        };
      }
    }

    switch (measure) {
      case 'heat':
      case 'lava': {
        const blocks = this.blocksIn(center, radius, (c) => c !== AIR, {
          ...(opts?.locus ? { locus: opts.locus } : {}),
          ...(opts?.falloff !== undefined ? { falloff: opts.falloff } : {}),
        });
        let effectBudget = remAmount;
        if (measure === 'lava' && sign > 0 && opts?.targetMobId === undefined) {
          const air = this.airCellsSortedNear(center, radius, opts);
          if (air.length > 0) {
            const placeShare = blocks.length === 0 && mobs.length === 0 ? effectBudget : effectBudget * 0.5;
            const placed = this.placeBlocksWithCredit(LAVA, air, placeShare);
            absorbed += placed.absorbed;
            blocksAffected += placed.placed;
            effectBudget = Math.max(0, effectBudget - placed.absorbed);
          }
        }
        if ((blocks.length === 0 && mobs.length === 0) || effectBudget <= 1e-9) {
          break;
        }
        const weights = [
          ...blocks.map((b) => b.w * heatBlockPriority(this.cells[b.i]!)),
          ...mobs.map((m) => m.w * 8.0),
        ];
        const shares = distribute(effectBudget, weights);
        const mult = measure === 'lava' ? HEAT_J_PER_UNIT * 1.35 : HEAT_J_PER_UNIT;
        blocks.forEach((b, k) => {
          const s = shares[k]!;
          const c = this.cells[b.i]!;
          const usedJ = sign < 0 ? this.coolBlock(b.i, s * mult) : this.heatBlock(b.i, s * mult);
          if (usedJ > 0) {
            absorbed += usedJ / mult;
            blocksAffected++;
          }
          const after = this.cells[b.i]!;
          if (sign > 0 && c === GUNPOWDER && this.heat[b.i]! >= GUNPOWDER_IGNITES) {
            this.detonateVoxel(b.x, b.y, b.z, reactions, brokenBarriers);
          } else if (sign > 0 && c === OIL && after === AIR) {
            reactions.push(`oil_ignite:${b.x},${b.y},${b.z}`);
            this.logReaction([b.x + 0.5, b.y + 0.5, b.z + 0.5], 'IGNITE!', '#f97316');
          } else if (sign > 0 && c === WOOD && after === AIR) {
            reactions.push(`wood_ignite:${b.x},${b.y},${b.z}`);
            this.logReaction([b.x + 0.5, b.y + 0.5, b.z + 0.5], 'IGNITE!', '#f97316');
          } else if (sign > 0 && c === ICE && after === WATER) {
            reactions.push(`ice_melt:${b.x},${b.y},${b.z}`);
            this.logReaction([b.x + 0.5, b.y + 0.5, b.z + 0.5], 'MELT!', '#38bdf8');
          }
        });
        mobs.forEach(({ m }, k) => {
          const s = shares[blocks.length + k]!;
          let used = 0;
          if (m.frost > 0) {
            const fc = Math.min(m.frost, s * 2);
            m.frost -= fc;
            used += fc / 2;
          }
          const rem = Math.max(0, s - used);
          if (rem > 0) {
            used += this.damageMob(m, rem * (measure === 'lava' ? 0.85 : 0.55), measure, brokenBarriers);
            m.burn = clamp(m.burn + rem * 0.6, 0, 100);
            if (m.oiled > 5) {
              m.burn = clamp(m.burn + m.oiled * 0.8, 0, 100);
              m.oiled = 0;
              this.reactionsCount++;
              reactions.push(`mob_oil_ignition:${m.id}`);
              this.logReaction(m.pos, 'IGNITE!', '#f97316');
            }
          }
          if (used > 0) {
            absorbed += Math.min(s, used);
            mobHits.push(m);
          }
        });
        break;
      }

      case 'frost': {
        const blocks = this.blocksIn(center, radius, (c) => c !== AIR, {
          ...(opts?.locus ? { locus: opts.locus } : {}),
          ...(opts?.falloff !== undefined ? { falloff: opts.falloff } : {}),
        });
        if (blocks.length === 0 && mobs.length === 0) {
          break;
        }
        const weights = [
          ...blocks.map((b) => b.w * frostBlockPriority(this.cells[b.i]!)),
          ...mobs.map((m) => m.w * 8.0),
        ];
        const shares = distribute(remAmount, weights);
        blocks.forEach((b, k) => {
          const before = this.cells[b.i]!;
          const usedJ = this.coolBlock(b.i, shares[k]! * HEAT_J_PER_UNIT);
          if (usedJ > 0) {
            absorbed += usedJ / HEAT_J_PER_UNIT;
            blocksAffected++;
          }
          const after = this.cells[b.i]!;
          if (before === WATER && after === ICE) {
            reactions.push(`water_freeze:${b.x},${b.y},${b.z}`);
            this.logReaction([b.x + 0.5, b.y + 0.5, b.z + 0.5], 'FREEZE!', '#67e8f9');
          } else if (before === LAVA && after === STONE) {
            reactions.push(`lava_quench:${b.x},${b.y},${b.z}`);
            this.logReaction([b.x + 0.5, b.y + 0.5, b.z + 0.5], 'STONE!', '#94a3b8');
          }
        });
        mobs.forEach(({ m }, k) => {
          const s = shares[blocks.length + k]!;
          let used = 0;
          if (m.burn > 0) {
            const q = Math.min(m.burn, s * 2.5);
            m.burn -= q;
            used += q / 2.5;
          }
          const rem = Math.max(0, s - used);
          if (rem > 0) {
            const room = Math.max(0, 100 - m.frost);
            const fAdd = Math.min(room, rem * 1.4);
            m.frost += fAdd;
            used += fAdd / 1.4;
          }
          if (used > 0) {
            absorbed += Math.min(s, used);
            mobHits.push(m);
          }
        });
        break;
      }

      case 'kinetic': {
        const blocks = this.blocksIn(center, radius, (c) => HARDNESS[c] !== undefined, {
          ...(opts?.locus ? { locus: opts.locus } : {}),
          ...(opts?.falloff !== undefined ? { falloff: opts.falloff } : {}),
        });
        if (blocks.length === 0 && mobs.length === 0) {
          break;
        }
        const mobPortion = mobs.length > 0 ? remAmount * (blocks.length > 0 ? 0.6 : 1.0) : 0;
        const blockPortion = remAmount - mobPortion;
        if (mobs.length > 0 && mobPortion > 0) {
          const shares = distribute(mobPortion, mobs.map((t) => t.w));
          mobs.forEach(({ m }, k) => {
            const s = shares[k]!;
            const inter = this.interceptBarriers(m.pos, s * 0.5, 'kinetic', m.id);
            for (const id of inter.broken) brokenBarriers.push(id);
            let used = inter.intercepted;
            const rem = Math.max(0, s - used);
            if (!m.anchored && rem > 0) {
              const dir = opts?.dir ? norm(opts.dir) : norm(sub(m.pos, center), [1, 0, 0]);
              const along = dot(m.vel, dir);
              const q = along * Math.abs(along) + (sign * 2 * rem * KINETIC_J_PER_UNIT) / m.mass;
              const targetAlong = clamp(Math.sign(q) * Math.sqrt(Math.abs(q)), -35, 35);
              const dv = targetAlong - along;
              if (Math.abs(dv) > 1e-9) {
                m.vel[0] += dir[0] * dv;
                m.vel[1] += dir[1] * dv;
                m.vel[2] += dir[2] * dv;
                const dE = Math.abs(0.5 * m.mass * (targetAlong * targetAlong - along * along));
                used += Math.min(rem, dE / KINETIC_J_PER_UNIT);
              }
            }
            if (used > 0) {
              absorbed += Math.min(s, used);
              mobHits.push(m);
            }
          });
        }
        if (blocks.length > 0 && blockPortion > 0) {
          const shares = distribute(blockPortion, blocks.map((b) => b.w));
          blocks.forEach((b, k) => {
            const usedJ = this.breakBlock(b.i, shares[k]! * BREAK_J_PER_UNIT * 0.85);
            if (usedJ > 0) {
              absorbed += usedJ / (BREAK_J_PER_UNIT * 0.85);
              blocksAffected++;
            }
          });
        }
        break;
      }

      case 'electricity': {
        const blocks = this.blocksIn(center, radius, (c) => c === METAL || c === WATER || c === GUNPOWDER, {
          ...(opts?.locus ? { locus: opts.locus } : {}),
          ...(opts?.falloff !== undefined ? { falloff: opts.falloff } : {}),
        });
        if (blocks.length === 0 && mobs.length === 0) {
          break;
        }
        const shares = distribute(remAmount, [...mobs.map((m) => m.w), ...blocks.map((b) => b.w * 0.4)]);
        mobs.forEach(({ m }, k) => {
          const s = shares[k]!;
          const cond = 1 + m.wet * 0.02;
          const cRoom = Math.max(0, 100 - m.charge);
          const cAdd = Math.min(cRoom, s * 0.9);
          m.charge += cAdd;
          let used = (cAdd / 0.9) * 0.3;
          const rem = Math.max(0, s - used);
          if (rem > 0) {
            const dealt = this.damageMob(m, rem * cond, 'electricity', brokenBarriers);
            used += Math.min(rem, dealt / cond);
          }
          if (used > 0) {
            absorbed += Math.min(s, used);
            mobHits.push(m);
          }
        });
        blocks.forEach((b, k) => {
          const s = shares[mobs.length + k]!;
          const c = this.cells[b.i]!;
          if (c === GUNPOWDER) {
            this.detonateVoxel(b.x, b.y, b.z, reactions, brokenBarriers);
            absorbed += s;
            blocksAffected++;
          } else {
            const usedJ = this.heatBlock(b.i, s * HEAT_J_PER_UNIT * 0.5);
            if (usedJ > 0) {
              absorbed += usedJ / (HEAT_J_PER_UNIT * 0.5);
              blocksAffected++;
            }
          }
        });
        break;
      }

      case 'acid': {
        const blocks = this.blocksIn(center, radius, (c) => HARDNESS[c] !== undefined, {
          ...(opts?.locus ? { locus: opts.locus } : {}),
          ...(opts?.falloff !== undefined ? { falloff: opts.falloff } : {}),
        });
        let effectBudget = remAmount;
        if (sign > 0 && opts?.targetMobId === undefined) {
          const air = this.airCellsSortedNear(center, radius, opts);
          if (air.length > 0) {
            const placeShare = blocks.length === 0 && mobs.length === 0 ? effectBudget : effectBudget * 0.5;
            const placed = this.placeBlocksWithCredit(ACID, air, placeShare);
            absorbed += placed.absorbed;
            blocksAffected += placed.placed;
            effectBudget = Math.max(0, effectBudget - placed.absorbed);
          }
        }
        if ((blocks.length === 0 && mobs.length === 0) || effectBudget <= 1e-9) {
          break;
        }
        const shares = distribute(effectBudget, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w * 4.0)]);
        blocks.forEach((b, k) => {
          const usedJ = this.breakBlock(b.i, shares[k]! * BREAK_J_PER_UNIT * 1.15);
          if (usedJ > 0) {
            absorbed += usedJ / (BREAK_J_PER_UNIT * 1.15);
            blocksAffected++;
          }
        });
        mobs.forEach(({ m }, k) => {
          const s = shares[blocks.length + k]!;
          const aRoom = Math.max(0, 100 - m.acidCoat);
          const aAdd = Math.min(aRoom, s * 1.1);
          m.acidCoat += aAdd;
          let used = (aAdd / 1.1) * 0.35;
          const rem = Math.max(0, s - used);
          if (rem > 0) {
            used += this.damageMob(m, rem * 0.85, 'acid', brokenBarriers);
          }
          if (used > 0) {
            absorbed += Math.min(s, used);
            mobHits.push(m);
          }
        });
        break;
      }

      case 'poison': {
        let effectBudget = remAmount;
        if (sign > 0 && opts?.targetMobId === undefined) {
          const air = this.airCellsSortedNear(center, radius, opts);
          if (air.length > 0) {
            const placeShare = mobs.length === 0 ? effectBudget : effectBudget * 0.5;
            const placed = this.placeBlocksWithCredit(POISON, air, placeShare);
            absorbed += placed.absorbed;
            blocksAffected += placed.placed;
            effectBudget = Math.max(0, effectBudget - placed.absorbed);
          }
        }
        if (mobs.length === 0 || effectBudget <= 1e-9) {
          break;
        }
        const shares = distribute(effectBudget, mobs.map((m) => m.w));
        mobs.forEach(({ m }, k) => {
          const s = shares[k]!;
          const pRoom = Math.max(0, 100 - m.poison);
          const pAdd = Math.min(pRoom, s * 1.2);
          m.poison += pAdd;
          let used = (pAdd / 1.2) * 0.45;
          const rem = Math.max(0, s - used);
          if (rem > 0) {
            used += this.damageMob(m, rem, 'poison', brokenBarriers);
          }
          if (used > 0) {
            absorbed += Math.min(s, used);
            mobHits.push(m);
          }
        });
        break;
      }

      case 'cohesion':
      case 'healing':
      case 'vitality': {
        if (measure === 'cohesion' && sign < 0) {
          const res = this.excavateVoxels(center, radius, remAmount);
          return {
            absorbed: clamp(absorbed + res.absorbed, 0, amount),
            mobHits,
            blocksAffected: res.brokenCount,
            reactions,
            brokenBarriers: [...brokenBarriers, ...res.brokenBarriers],
          };
        }
        const damagedBlocks = this.blocksIn(center, radius, (c) => HARDNESS[c] !== undefined, {
          ...(opts?.locus ? { locus: opts.locus } : {}),
        }).filter((b) => this.damage[b.i]! > 0);
        const injuredMobs = mobs.filter(({ m }) => m.hp < m.maxHp);
        if (damagedBlocks.length === 0 && injuredMobs.length === 0) {
          return { absorbed: 0, mobHits, blocksAffected, reactions, brokenBarriers };
        }
        const shares = distribute(amount, [...damagedBlocks.map((b) => b.w), ...injuredMobs.map((m) => m.w)]);
        damagedBlocks.forEach((b, k) => {
          const mendJ = Math.min(this.damage[b.i]!, shares[k]! * BREAK_J_PER_UNIT);
          if (mendJ > 0) {
            this.damage[b.i]! -= mendJ;
            absorbed += mendJ / BREAK_J_PER_UNIT;
            blocksAffected++;
          }
        });
        injuredMobs.forEach(({ m }, k) => {
          const heal = Math.min(m.maxHp - m.hp, shares[damagedBlocks.length + k]!);
          if (heal > 0) {
            m.hp += heal;
            absorbed += heal;
            mobHits.push(m);
          }
        });
        break;
      }

      case 'damage':
      case 'pierce':
      case 'slash':
      case 'blunt':
      case 'radiance': {
        const blocks = this.blocksIn(center, radius, (c) => HARDNESS[c] !== undefined, {
          ...(opts?.locus ? { locus: opts.locus } : {}),
        });
        if (blocks.length === 0 && mobs.length === 0) {
          break;
        }
        const shares = distribute(remAmount, [...mobs.map((m) => m.w), ...blocks.map((b) => b.w * 0.5)]);
        mobs.forEach(({ m }, k) => {
          const s = shares[k]!;
          let used = 0;
          if (measure === 'radiance' && m.cloaked) this.manualCloak.delete(m.id);
          const rem = Math.max(0, s - used);
          if (rem > 0) {
            used += this.damageMob(m, rem, measure, brokenBarriers);
          }
          if (used > 0) {
            absorbed += Math.min(s, used);
            mobHits.push(m);
          }
        });
        blocks.forEach((b, k) => {
          const usedJ = this.breakBlock(b.i, shares[mobs.length + k]! * BREAK_J_PER_UNIT);
          if (usedJ > 0) {
            absorbed += usedJ / BREAK_J_PER_UNIT;
            blocksAffected++;
          }
        });
        break;
      }

      default:
        return { absorbed: 0, mobHits, blocksAffected, reactions, brokenBarriers };
    }

    this.syncFieldAndBarrierState();
    return {
      absorbed: clamp(absorbed, 0, amount),
      mobHits,
      blocksAffected,
      reactions,
      brokenBarriers,
    };
  }

  transmuteVoxels(
    center: Vec3,
    radius: number,
    targetBlock: number,
    amount: number,
    fromFilter?: (code: number) => boolean,
    locus?: SpatialLocusData,
  ): { absorbed: number; convertedCount: number; hitPos?: Vec3 } {
    if (!(amount > 0)) return { absorbed: 0, convertedCount: 0 };
    const preferFluids = isFluidBlock(targetBlock);
    const targets = this.blocksIn(
      center,
      radius,
      (c) => {
        if (c === AIR || c === targetBlock) return false;
        return fromFilter ? fromFilter(c) : true;
      },
      locus ? { locus } : undefined,
    ).sort((a, b) => {
      if (preferFluids) {
        const fa = isFluidBlock(this.cells[a.i]!) ? 1 : 0;
        const fb = isFluidBlock(this.cells[b.i]!) ? 1 : 0;
        if (fa !== fb) return fb - fa;
      }
      return b.w - a.w;
    });
    if (targets.length === 0) return { absorbed: 0, convertedCount: 0 };
    const prev = this.transmuteCredit.get(targetBlock) ?? 0;
    const maxTotal = targets.length * PLACE_BLOCK_COST;
    const usable = Math.min(amount, Math.max(0, maxTotal - prev));
    if (!(usable > 0)) return { absorbed: 0, convertedCount: 0 };
    const total = prev + usable;
    const n = Math.min(targets.length, Math.floor(total / PLACE_BLOCK_COST));
    for (let k = 0; k < n; k++) {
      const b = targets[k]!;
      this.setCell(b.x, b.y, b.z, targetBlock);
    }
    const remTargets = targets.length - n;
    let absorbed: number;
    if (remTargets <= 0) {
      absorbed = clamp(Math.max(0, n * PLACE_BLOCK_COST - prev), 0, amount);
      this.transmuteCredit.set(targetBlock, 0);
    } else {
      absorbed = clamp(usable, 0, amount);
      this.transmuteCredit.set(targetBlock, clamp(total - n * PLACE_BLOCK_COST, 0, PLACE_BLOCK_COST - 1e-9));
    }
    const first = targets[0];
    return {
      absorbed,
      convertedCount: n,
      ...(first ? { hitPos: [first.x + 0.5, first.y + 0.5, first.z + 0.5] as Vec3 } : {}),
    };
  }

  excavateVoxels(
    center: Vec3,
    radius: number,
    amount: number,
  ): { absorbed: number; brokenCount: number; brokenBarriers: number[] } {
    if (!(amount > 0)) return { absorbed: 0, brokenCount: 0, brokenBarriers: [] };
    const inter = this.interceptBarriers(center, amount, 'damage');
    let absorbed = inter.intercepted;
    const rem = inter.remaining;
    let brokenCount = 0;
    if (rem > 0) {
      const blocks = this.blocksIn(center, radius, (c) => HARDNESS[c] !== undefined);
      if (blocks.length > 0) {
        const shares = distribute(rem, blocks.map((b) => b.w));
        blocks.forEach((b, k) => {
          const prev = this.cells[b.i]!;
          const usedJ = this.breakBlock(b.i, shares[k]! * BREAK_J_PER_UNIT);
          absorbed += usedJ / BREAK_J_PER_UNIT;
          if (prev !== AIR && this.cells[b.i] === AIR) brokenCount++;
        });
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), brokenCount, brokenBarriers: inter.broken };
  }

  dispel(
    center: Vec3,
    radius: number,
    amount: number,
  ): {
    absorbed: number;
    removedFields: number[];
    removedBarriers: number[];
    removedTethers: number[];
    cleansedMobs: number[];
  } {
    const removedFields: number[] = [];
    const removedBarriers: number[] = [];
    const removedTethers: number[] = [];
    const cleansedMobs: number[] = [];
    if (!(amount > 0)) {
      return { absorbed: 0, removedFields, removedBarriers, removedTethers, cleansedMobs };
    }
    let rem = amount;
    let absorbed = 0;
    for (const [id, f] of [...this.fields.entries()]) {
      if (rem <= 1e-6) break;
      if (f.locus?.tag === 'caster') continue;
      if (dist(center, f.center) <= radius + f.radius) {
        const cost = Math.max(12, Math.abs(f.strength) * 18);
        if (rem >= cost * 0.5) {
          this.fields.delete(id);
          removedFields.push(id);
          const spent = Math.min(rem, cost);
          rem -= spent;
          absorbed += spent;
        }
      }
    }
    for (const [id, bar] of [...this.barriers.entries()]) {
      if (rem <= 1e-6) break;
      if (!bar.alive || bar.hp <= 0) continue;
      if (bar.locus?.tag === 'caster') continue;
      if (dist(center, bar.center) <= radius + bar.radius) {
        const res = this.damageBarrier(id, rem);
        if (res.absorbed > 0) {
          rem -= res.absorbed;
          absorbed += res.absorbed;
          if (res.broken) removedBarriers.push(id);
        }
      }
    }
    for (const [id, t] of [...this.tethers.entries()]) {
      if (rem < 5) break;
      const a = this.mobById(t.aId);
      const hitA = a !== undefined && dist(center, a.pos) <= radius + 0.5;
      const hitAnchor = t.anchor !== undefined && dist(center, t.anchor) <= radius + 0.5;
      if (hitA || hitAnchor) {
        this.tethers.delete(id);
        removedTethers.push(id);
        const spent = Math.min(rem, 12);
        rem -= spent;
        absorbed += spent;
      }
    }
    for (const m of this.alive()) {
      if (rem <= 0) break;
      if (dist(center, m.pos) > radius + 0.5) continue;
      const dirt = m.burn + m.frost + m.oiled + m.charge + m.poison + m.acidCoat + m.blood + m.imbuePower;
      if (dirt <= 0) continue;
      const ratio = clamp((rem * 3) / dirt, 0, 1);
      const cleared = dirt * ratio;
      m.burn *= 1 - ratio;
      m.frost *= 1 - ratio;
      m.oiled *= 1 - ratio;
      m.charge *= 1 - ratio;
      m.poison *= 1 - ratio;
      m.acidCoat *= 1 - ratio;
      m.blood *= 1 - ratio;
      m.imbuePower *= 1 - ratio;
      if (m.imbuePower < 1) m.imbued = null;
      const spent = Math.min(rem, cleared / 3);
      rem -= spent;
      absorbed += spent;
      cleansedMobs.push(m.id);
    }
    this.syncFieldAndBarrierState();
    return { absorbed: clamp(absorbed, 0, amount), removedFields, removedBarriers, removedTethers, cleansedMobs };
  }

  imbue(
    center: Vec3,
    radius: number,
    measure: string,
    amount: number,
  ): { absorbed: number; hits: Mob[] } {
    if (!(amount > 0)) return { absorbed: 0, hits: [] };
    const mobs = this.mobsIn(center, radius);
    if (mobs.length === 0) return { absorbed: 0, hits: [] };
    const share = amount / mobs.length;
    let absorbed = 0;
    const hits: Mob[] = [];
    for (const { m } of mobs) {
      const used = this.imbueMob(m, measure, share);
      if (used <= 0) continue;
      absorbed += used;
      hits.push(m);
    }
    return { absorbed: clamp(absorbed, 0, amount), hits };
  }

  catalyze(
    center: Vec3,
    radius: number,
    amount: number,
    catalystMeasure?: string,
    locus?: SpatialLocusData,
  ): { absorbed: number; reactions: string[]; brokenBarriers: number[] } {
    const reactions: string[] = [];
    const brokenBarriers: number[] = [];
    if (!(amount > 0)) return { absorbed: 0, reactions, brokenBarriers };
    const cat = catalystMeasure === 'electric' ? 'electricity' : catalystMeasure;
    let rem = amount;
    let absorbed = 0;
    const blocks = this.blocksIn(
      center,
      radius,
      (c) => c === GUNPOWDER || c === OIL || c === ICE || c === LAVA || c === ACID,
      locus ? { locus } : undefined,
    );
    for (const b of blocks) {
      if (rem < 5) break;
      const c = this.cells[b.i]!;
      if (c === GUNPOWDER) {
        this.detonateVoxel(b.x, b.y, b.z, reactions, brokenBarriers);
        const spent = Math.min(rem, 15);
        rem -= spent;
        absorbed += spent;
      } else if (c === OIL) {
        this.setCell(b.x, b.y, b.z, AIR);
        this.burned++;
        this.reactionsCount++;
        reactions.push(`oil_ignite:${b.x},${b.y},${b.z}`);
        this.logReaction([b.x + 0.5, b.y + 0.5, b.z + 0.5], 'IGNITE!', '#f97316');
        for (const [dx, dy, dz] of NEIGHBORS_6) {
          if (this.inside(b.x + dx, b.y + dy, b.z + dz)) {
            this.heatBlock(this.idx(b.x + dx, b.y + dy, b.z + dz), 700);
          }
        }
        const spent = Math.min(rem, 10);
        rem -= spent;
        absorbed += spent;
      } else if (c === ICE) {
        this.setCell(b.x, b.y, b.z, WATER);
        this.reactionsCount++;
        reactions.push(`ice_melt:${b.x},${b.y},${b.z}`);
        this.logReaction([b.x + 0.5, b.y + 0.5, b.z + 0.5], 'MELT!', '#38bdf8');
        const spent = Math.min(rem, 10);
        rem -= spent;
        absorbed += spent;
      } else if (c === LAVA) {
        this.setCell(b.x, b.y, b.z, STONE);
        this.reactionsCount++;
        reactions.push(`lava_quench:${b.x},${b.y},${b.z}`);
        this.logReaction([b.x + 0.5, b.y + 0.5, b.z + 0.5], 'STONE!', '#94a3b8');
        const spent = Math.min(rem, 10);
        rem -= spent;
        absorbed += spent;
      } else if (c === ACID) {
        for (const [dx, dy, dz] of NEIGHBORS_6) {
          if (this.inside(b.x + dx, b.y + dy, b.z + dz)) {
            this.breakBlock(this.idx(b.x + dx, b.y + dy, b.z + dz), 1200);
          }
        }
        this.setCell(b.x, b.y, b.z, AIR);
        this.reactionsCount++;
        reactions.push(`acid_surge:${b.x},${b.y},${b.z}`);
        this.logReaction([b.x + 0.5, b.y + 0.5, b.z + 0.5], 'CORRODE!', '#a3e635');
        const spent = Math.min(rem, 12);
        rem -= spent;
        absorbed += spent;
      }
    }

    // Catalyze oiled, wet, coated, or imbued mobs inside the region.
    const isIgniteCat =
      cat === undefined ||
      cat === 'heat' ||
      cat === 'lava' ||
      cat === 'electricity' ||
      cat === 'mana' ||
      cat === 'radiance' ||
      cat === 'oil' ||
      cat === 'damage';
    const mobs = this.mobsIn(center, radius, locus ? { locus } : undefined);
    for (const { m } of mobs) {
      if (rem < 2 || m.hp <= 0) break;
      let reacted = false;
      if (m.oiled > 5 && (isIgniteCat || m.burn > 0 || m.imbued === 'heat' || m.imbued === 'lava')) {
        const burst = Math.min(rem, 16 + m.oiled * 0.45);
        m.burn = clamp(m.burn + 35 + m.oiled * 0.7, 0, 100);
        m.oiled = 0;
        this.damageMob(m, burst, 'heat', brokenBarriers);
        this.reactionsCount++;
        reactions.push(`mob_oil_ignition:${m.id}`);
        this.logReaction(m.pos, 'IGNITE!', '#f97316');
        reacted = true;
      }
      if (m.hp > 0 && m.wet > 5 && (cat === 'electricity' || m.charge > 15 || m.imbued === 'electricity')) {
        const burst = Math.min(rem, 18 + m.wet * 0.4);
        m.charge = clamp(m.charge + 35, 0, 100);
        this.damageMob(m, burst * 1.35, 'electricity', brokenBarriers);
        this.reactionsCount++;
        reactions.push(`mob_wet_shock:${m.id}`);
        this.logReaction(m.pos, 'SHOCK!', '#facc15');
        reacted = true;
      } else if (m.hp > 0 && m.wet > 5 && (cat === 'frost' || cat === 'ice' || m.frost > 15 || m.imbued === 'frost')) {
        m.frost = clamp(m.frost + 35 + m.wet * 0.6, 0, 100);
        m.wet = 0;
        this.damageMob(m, Math.min(rem, 14), 'frost', brokenBarriers);
        this.reactionsCount++;
        reactions.push(`mob_flash_freeze:${m.id}`);
        this.logReaction(m.pos, 'FREEZE!', '#67e8f9');
        reacted = true;
      } else if (m.hp > 0 && m.wet > 5 && (cat === 'heat' || cat === 'lava' || m.burn > 5)) {
        const burst = Math.min(rem, 12 + m.wet * 0.3);
        m.wet = 0;
        this.damageMob(m, burst, 'heat', brokenBarriers);
        this.reactionsCount++;
        reactions.push(`mob_steam_scald:${m.id}`);
        this.logReaction(m.pos, 'STEAM!', '#cbd5e1');
        reacted = true;
      }
      if (m.hp > 0 && m.acidCoat > 5) {
        const burst = Math.min(rem, 10 + m.acidCoat * 0.5);
        this.damageMob(m, burst, 'acid', brokenBarriers);
        m.acidCoat *= 0.5;
        this.reactionsCount++;
        reactions.push(`mob_acid_surge:${m.id}`);
        this.logReaction(m.pos, 'CORRODE!', '#a3e635');
        reacted = true;
      }
      if (m.hp > 0 && m.poison > 5) {
        const burst = Math.min(rem, 10 + m.poison * 0.45);
        this.damageMob(m, burst, 'poison', brokenBarriers);
        m.poison *= 0.5;
        this.reactionsCount++;
        reactions.push(`mob_toxic_flare:${m.id}`);
        this.logReaction(m.pos, 'TOXIC!', '#22c55e');
        reacted = true;
      }
      if (m.hp > 0 && m.blood > 5) {
        const burst = Math.min(rem, 10 + m.blood * 0.4);
        this.damageMob(m, burst, 'damage', brokenBarriers);
        m.blood *= 0.5;
        this.reactionsCount++;
        reactions.push(`mob_blood_catalysis:${m.id}`);
        this.logReaction(m.pos, 'HEMO!', '#dc2626');
        reacted = true;
      }
      if (m.hp > 0 && !reacted && (m.burn > 8 || m.frost > 15 || m.charge > 15 || m.imbuePower > 10)) {
        const primed = Math.max(m.burn, m.frost, m.charge, m.imbuePower);
        const burst = Math.min(rem, 8 + primed * 0.35);
        this.damageMob(m, burst, cat ?? m.imbued ?? 'damage', brokenBarriers);
        m.imbuePower *= 0.5;
        if (m.imbuePower < 1) m.imbued = null;
        this.reactionsCount++;
        reactions.push(`mob_catalyze_flare:${m.id}`);
        this.logReaction(m.pos, 'CATALYZE!', '#f59e0b');
        reacted = true;
      }
      if (reacted) {
        const spent = Math.min(rem, 20);
        rem -= spent;
        absorbed += spent;
      }
    }
    this.syncFieldAndBarrierState();
    return { absorbed: clamp(absorbed, 0, amount), reactions, brokenBarriers };
  }

  /** Alchemical alloying: refines raw materials (STONE+DIRT/heat->METAL, DIRT+WATER->SLIME, WOOD+OIL->GUNPOWDER). */
  alloyVoxels(
    center: Vec3,
    radius: number,
    amount: number,
  ): { absorbed: number; alloyedCount: number } {
    if (!(amount > 0)) return { absorbed: 0, alloyedCount: 0 };
    const candidates = this.blocksIn(
      center,
      radius,
      (c) => c === STONE || c === DIRT || c === WOOD || c === OIL,
    ).sort((a, b) => b.w - a.w);
    if (candidates.length === 0) return { absorbed: 0, alloyedCount: 0 };
    const costPerAlloy = 16;
    let rem = amount;
    let absorbed = 0;
    let alloyedCount = 0;
    for (const b of candidates) {
      if (rem < costPerAlloy) break;
      const c = this.cells[b.i]!;
      let hasWater = false;
      let hasOil = false;
      let hasLavaOrHeat = this.heat[b.i]! > 200;
      let hasDirtOrStone = false;
      for (const [dx, dy, dz] of NEIGHBORS_6) {
        if (!this.inside(b.x + dx, b.y + dy, b.z + dz)) continue;
        const nc = this.cells[this.idx(b.x + dx, b.y + dy, b.z + dz)]!;
        if (nc === WATER) hasWater = true;
        if (nc === OIL) hasOil = true;
        if (nc === LAVA) hasLavaOrHeat = true;
        if (nc === DIRT || nc === STONE) hasDirtOrStone = true;
      }
      let target: number | null = null;
      if (c === STONE && (hasLavaOrHeat || hasDirtOrStone)) target = METAL;
      else if (c === DIRT && hasWater) target = SLIME;
      else if (c === DIRT) target = STONE;
      else if (c === WOOD && hasOil) target = GUNPOWDER;
      else if (c === OIL && hasDirtOrStone) target = GUNPOWDER;
      if (target !== null && target !== c) {
        this.setCell(b.x, b.y, b.z, target);
        rem -= costPerAlloy;
        absorbed += costPerAlloy;
        alloyedCount++;
        this.reactionsCount++;
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), alloyedCount };
  }

  teleportMob(
    mobIdOrCenter: number | Vec3,
    destination: Vec3,
    radius = 2.0,
  ): { moved: boolean; mob?: Mob; from?: Vec3; to?: Vec3; reason?: string } {
    const m =
      typeof mobIdOrCenter === 'number'
        ? this.mobById(mobIdOrCenter)
        : this.alive()
            .filter((x) => !x.cloaked && dist(mobIdOrCenter, x.pos) <= radius + 0.5)
            .sort((a, b) => dist(mobIdOrCenter, a.pos) - dist(mobIdOrCenter, b.pos))[0];
    if (!m) return { moved: false, reason: 'not_found' };
    if (m.anchored) return { moved: false, mob: m, reason: 'anchored' };
    const dest: [number, number, number] = [
      clamp(destination[0], 0.5, this.nx - 0.5),
      clamp(destination[1], 0.5, this.ny - 0.5),
      clamp(destination[2], 0.5, this.nz - 0.5),
    ];
    if (this.solidAt(dest)) {
      let zClear = Math.floor(dest[2]) + 1;
      while (zClear + 0.35 <= this.nz - 0.5 && this.solidAt([dest[0], dest[1], zClear + 0.35])) {
        zClear++;
      }
      if (zClear + 0.35 > this.nz - 0.5 || this.solidAt([dest[0], dest[1], zClear + 0.35])) {
        return { moved: false, mob: m, reason: 'blocked' };
      }
      dest[2] = zClear + 0.35;
    }
    const from: Vec3 = [m.pos[0], m.pos[1], m.pos[2]];
    m.pos[0] = dest[0];
    m.pos[1] = dest[1];
    m.pos[2] = dest[2];
    this.syncFieldAndBarrierState();
    return { moved: true, mob: m, from, to: dest };
  }

  swapMobs(idA: number, idB: number): { swapped: boolean; a?: Mob; b?: Mob; reason?: string } {
    const a = this.mobById(idA);
    const b = this.mobById(idB);
    if (!a || !b || a.id === b.id) return { swapped: false, reason: 'not_found' };
    if (a.anchored || b.anchored) return { swapped: false, a, b, reason: 'anchored' };
    const ax = a.pos[0];
    const ay = a.pos[1];
    const az = a.pos[2];
    a.pos[0] = b.pos[0];
    a.pos[1] = b.pos[1];
    a.pos[2] = b.pos[2];
    b.pos[0] = ax;
    b.pos[1] = ay;
    b.pos[2] = az;
    this.syncFieldAndBarrierState();
    return { swapped: true, a, b };
  }

  raycast(
    origin: Vec3,
    dirIn: Vec3,
    maxDist: number,
    opts?: { ignoreMobIds?: readonly number[]; includeCloaked?: boolean },
  ): VoxelRaycastHit | null {
    if (!(maxDist > 0)) return null;
    const dir = norm(dirIn);

    // Analytic intersection against all shaped 3D barriers first (clamps voxel/mob march).
    let barrierHit: VoxelRaycastHit | null = null;
    for (const bar of this.barriers.values()) {
      if (!bar.alive || bar.hp <= 0) continue;
      const limit = barrierHit ? barrierHit.t : maxDist;
      const hit = raycast3DBarrier(origin, dir, limit, bar);
      if (hit && (!barrierHit || hit.t < barrierHit.t)) {
        barrierHit = { kind: 'barrier', t: hit.t, point: hit.point, normal: hit.normal, id: bar.channelId };
      }
    }

    const marchDist = barrierHit ? barrierHit.t : maxDist;
    const steps = Math.max(1, Math.ceil(marchDist / 0.15));
    const ignore = opts?.ignoreMobIds ?? [];
    let prev: Vec3 = [origin[0], origin[1], origin[2]];

    for (let k = 1; k <= steps; k++) {
      const t = (k / steps) * marchDist;
      const p: Vec3 = [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t];

      for (const m of this.alive()) {
        if (ignore.includes(m.id)) continue;
        if (m.cloaked && !opts?.includeCloaked) continue;
        if (dist(p, m.pos) <= 0.45) {
          return { kind: 'mob', t, point: p, normal: norm(sub(p, m.pos), [0, 0, 1]), id: m.id };
        }
      }

      if (this.solidAt(p)) {
        const vx = Math.floor(p[0]);
        const vy = Math.floor(p[1]);
        const vz = Math.floor(p[2]);
        const normal: [number, number, number] = [0, 0, 0];
        if (Math.floor(prev[0]) !== vx) normal[0] = prev[0] > p[0] ? 1 : -1;
        else if (Math.floor(prev[1]) !== vy) normal[1] = prev[1] > p[1] ? 1 : -1;
        else if (Math.floor(prev[2]) !== vz) normal[2] = prev[2] > p[2] ? 1 : -1;
        else normal[2] = 1;
        return {
          kind: 'voxel',
          t,
          point: prev,
          normal,
          voxel: [vx, vy, vz],
          block: this.at(vx, vy, vz),
        };
      }
      prev = p;
    }
    return barrierHit;
  }

  querySubstance(center: Vec3, radius: number, substance: string): VoxelSubstanceQuery {
    const code = blockCodeFromName(substance);
    let blockCount = 0;
    let intensity = 0;
    if (code !== null && code !== AIR) {
      const blocks = this.blocksIn(center, radius, (c) => c === code);
      blockCount = blocks.length;
      intensity += blockCount * 10;
    } else if (substance === 'heat' || substance === 'fire') {
      for (const b of this.blocksIn(center, radius, (c) => c !== AIR)) {
        if (this.heat[b.i]! > 50) {
          blockCount++;
          intensity += this.heat[b.i]! * 0.05;
        }
      }
    } else if (substance === 'frost') {
      for (const b of this.blocksIn(center, radius, (c) => c !== AIR)) {
        if (this.heat[b.i]! < -50 || this.cells[b.i] === ICE) {
          blockCount++;
          intensity += Math.max(10, -this.heat[b.i]! * 0.05);
        }
      }
    }

    const mobs: Mob[] = [];
    for (const m of this.alive()) {
      if (m.cloaked) continue;
      if (dist(center, m.pos) > radius + 0.5) continue;
      let val = 0;
      if (substance === 'heat' || substance === 'fire') val = m.burn;
      else if (substance === 'frost') val = m.frost;
      else if (substance === 'water' || substance === 'liquid' || substance === 'wet') val = m.wet;
      else if (substance === 'blood') val = m.blood;
      else if (substance === 'oil' || substance === 'oiled') val = m.oiled;
      else if (substance === 'electricity' || substance === 'charge') val = m.charge;
      else if (substance === 'acid') val = m.acidCoat;
      else if (substance === 'poison') val = m.poison;
      else if (substance === 'mob') val = m.hp;
      else if (m.imbued === substance) val = m.imbuePower;
      if (val > 0) {
        intensity += val;
        mobs.push(m);
      }
    }
    return { blockCount, mobCount: mobs.length, intensity, mobs };
  }

  // ---- Simulation Step ----------------------------------------------------------------

  step(dt: number): void {
    if (!(dt > 0)) return;
    this.stepTick++;
    this.syncFieldAndBarrierState();
    const stepReactions: string[] = [];
    const stepBroken: number[] = [];

    // 1. Block cellular reactions (water+lava->stone, frost/heat phase changes, fire/gunpowder, acid erosion).
    const toDetonate: Array<[number, number, number]> = [];
    for (let z = 0; z < this.nz; z++) {
      for (let y = 0; y < this.ny; y++) {
        for (let x = 0; x < this.nx; x++) {
          const i = this.idx(x, y, z);
          const c = this.cells[i]!;
          if (c === AIR) continue;

          if (c === LAVA) {
            this.heat[i] = Math.max(this.heat[i]!, 2200);
            let quenched = false;
            for (const [dx, dy, dz] of NEIGHBORS_6) {
              const nx = x + dx;
              const ny = y + dy;
              const nz = z + dz;
              if (!this.inside(nx, ny, nz)) continue;
              const ni = this.idx(nx, ny, nz);
              const nc = this.cells[ni]!;
              if (nc === WATER || nc === BLOOD) {
                this.setCell(x, y, z, STONE);
                this.setCell(nx, ny, nz, AIR);
                this.reactionsCount++;
                this.logReaction([x + 0.5, y + 0.5, z + 0.5], 'STONE!', '#94a3b8');
                quenched = true;
                break;
              } else if (nc === ICE) {
                this.setCell(nx, ny, nz, WATER);
                this.reactionsCount++;
                this.logReaction([nx + 0.5, ny + 0.5, nz + 0.5], 'MELT!', '#38bdf8');
              } else if (nc === WOOD) {
                // Damp sluice timber stays warm near lava without self-igniting until heated further.
                this.heat[ni]! += 110 * dt;
              } else if (nc === OIL || nc === GUNPOWDER) {
                this.heat[ni]! += 1200 * dt;
              }
            }
            if (quenched) continue;
          } else if (c === WATER) {
            if (this.heat[i]! <= WATER_FREEZES) {
              this.setCell(x, y, z, ICE);
              this.reactionsCount++;
              this.logReaction([x + 0.5, y + 0.5, z + 0.5], 'FREEZE!', '#67e8f9');
              continue;
            }
          } else if (c === ICE) {
            if (this.heat[i]! >= ICE_MELTS) {
              this.setCell(x, y, z, WATER);
              this.reactionsCount++;
              this.logReaction([x + 0.5, y + 0.5, z + 0.5], 'MELT!', '#38bdf8');
              continue;
            }
          } else if (c === GUNPOWDER) {
            if (this.heat[i]! >= GUNPOWDER_IGNITES) {
              toDetonate.push([x, y, z]);
              continue;
            }
          } else if (c === OIL) {
            if (this.heat[i]! >= OIL_IGNITES) {
              this.setCell(x, y, z, AIR);
              this.burned++;
              this.reactionsCount++;
              this.logReaction([x + 0.5, y + 0.5, z + 0.5], 'IGNITE!', '#f97316');
              for (const [dx, dy, dz] of NEIGHBORS_6) {
                if (this.inside(x + dx, y + dy, z + dz)) {
                  this.heat[this.idx(x + dx, y + dy, z + dz)]! += 650;
                }
              }
              continue;
            }
          } else if (c === WOOD) {
            if (this.heat[i]! >= WOOD_IGNITES) {
              this.setCell(x, y, z, AIR);
              this.burned++;
              this.reactionsCount++;
              this.logReaction([x + 0.5, y + 0.5, z + 0.5], 'IGNITE!', '#f97316');
              for (const [dx, dy, dz] of NEIGHBORS_6) {
                if (this.inside(x + dx, y + dy, z + dz)) {
                  this.heat[this.idx(x + dx, y + dy, z + dz)]! += 450;
                }
              }
              continue;
            }
          } else if (c === ACID) {
            // Acid erodes adjacent solid blocks and spends its own potency honestly.
            let eroded = 0;
            for (const [dx, dy, dz] of NEIGHBORS_6) {
              const nx = x + dx;
              const ny = y + dy;
              const nz = z + dz;
              if (!this.inside(nx, ny, nz)) continue;
              const ni = this.idx(nx, ny, nz);
              if (HARDNESS[this.cells[ni]!] !== undefined) {
                eroded += this.breakBlock(ni, 1400 * dt);
              }
            }
            if (eroded > 0) {
              this.damage[i]! += eroded;
              this.reactionsCount++;
              if (this.damage[i]! >= ACID_MAX_POTENCY) {
                this.setCell(x, y, z, AIR);
                continue;
              }
            }
          }

          // Slow ambient thermal relaxation.
          if (c !== LAVA && c !== ICE) {
            this.heat[i]! *= Math.exp(-0.08 * dt);
          }
        }
      }
    }

    for (const [x, y, z] of toDetonate) {
      if (this.cells[this.idx(x, y, z)] === GUNPOWDER) {
        this.detonateVoxel(x, y, z, stepReactions, stepBroken);
      }
    }

    // 2. Fluid flow (WATER, OIL every step; ACID every 2nd sideways; LAVA every 3rd step).
    const moved = new Uint8Array(this.cells.length);
    for (let z = 1; z < this.nz; z++) {
      for (let y = 0; y < this.ny; y++) {
        for (let x = 0; x < this.nx; x++) {
          const i = this.idx(x, y, z);
          if (moved[i]) continue;
          const c = this.cells[i]!;
          if (!isFluidBlock(c)) continue;
          if (c === LAVA && this.stepTick % 3 !== 0) continue;
          const below = this.idx(x, y, z - 1);
          if (this.cells[below] === AIR) {
            this.cells[below] = c;
            this.heat[below] = this.heat[i]!;
            this.damage[below] = this.damage[i]!;
            this.cells[i] = AIR;
            this.heat[i] = 0;
            this.damage[i] = 0;
            moved[below] = 1;
            continue;
          }
          if (c === ACID && this.stepTick % 2 !== 0) continue;
          for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
            if (!this.inside(x + dx, y + dy, z)) continue;
            const j = this.idx(x + dx, y + dy, z);
            if (this.cells[j] === AIR && this.cells[this.idx(x + dx, y + dy, z - 1)] !== AIR) {
              this.cells[j] = c;
              this.heat[j] = this.heat[i]!;
              this.damage[j] = this.damage[i]!;
              this.cells[i] = AIR;
              this.heat[i] = 0;
              this.damage[i] = 0;
              moved[j] = 1;
              break;
            }
          }
        }
      }
    }

    // 3. Apply 3D damped Hooke spring tethers on mobs.
    for (const tether of this.tethers.values()) {
      const a = this.mobById(tether.aId);
      if (!a) continue;
      const b = tether.bId !== undefined ? this.mobById(tether.bId) : undefined;
      const posB: Vec3 | undefined = b ? b.pos : tether.anchor;
      if (!posB) continue;
      const velB: Vec3 = b ? b.vel : [0, 0, 0];
      const delta = sub(posB, a.pos);
      const d = len(delta);
      if (d < 1e-6) continue;
      const u = norm(delta);
      const fMag = clamp(
        tether.stiffness * (d - tether.restLength) + tether.damping * dot(sub(velB, a.vel), u),
        -tether.maxForce,
        tether.maxForce,
      );
      if (!a.anchored) {
        const accA = fMag / a.mass;
        a.vel[0] += u[0] * accA * dt;
        a.vel[1] += u[1] * accA * dt;
        a.vel[2] += u[2] * accA * dt;
      }
      if (b && !b.anchored) {
        const accB = -fMag / b.mass;
        b.vel[0] += u[0] * accB * dt;
        b.vel[1] += u[1] * accB * dt;
        b.vel[2] += u[2] * accB * dt;
      }
    }

    // 4. Step mobs with fields, fluid hazards, status effects, and voxel collisions.
    for (const m of this.alive()) {
      if (m.anchored) {
        m.vel[0] = 0;
        m.vel[1] = 0;
        m.vel[2] = 0;
      } else {
        let gravScale = 1 + m.lift;
        let dampRate = 0;
        for (const f of this.fields.values()) {
          const d = this.fieldContains(f, m.pos, 0.4);
          if (d < 0) continue;
          const falloff = Math.max(0.15, 1 - d / Math.max(f.radius + 0.4, 1e-6));
          switch (f.kind) {
            case 'levitate':
              gravScale -= f.strength;
              break;
            case 'attract': {
              const u = norm(sub(f.center, m.pos), [0, 0, 0]);
              const acc = f.strength * 14 * falloff;
              m.vel[0] += u[0] * acc * dt;
              m.vel[1] += u[1] * acc * dt;
              m.vel[2] += u[2] * acc * dt;
              break;
            }
            case 'repel': {
              const u = norm(sub(m.pos, f.center), [0, 0, 1]);
              const acc = f.strength * 14 * falloff;
              m.vel[0] += u[0] * acc * dt;
              m.vel[1] += u[1] * acc * dt;
              m.vel[2] += u[2] * acc * dt;
              break;
            }
            case 'vortex': {
              const axis = norm(f.axis ?? [0, 0, 1], [0, 0, 1]);
              const radial = sub(m.pos, f.center);
              const tang = norm(
                [
                  axis[1] * radial[2] - axis[2] * radial[1],
                  axis[2] * radial[0] - axis[0] * radial[2],
                  axis[0] * radial[1] - axis[1] * radial[0],
                ],
                [0, 1, 0],
              );
              const inward = norm(sub(f.center, m.pos), [0, 0, 0]);
              const acc = f.strength * 12 * falloff;
              m.vel[0] += (tang[0] + inward[0] * 0.3) * acc * dt;
              m.vel[1] += (tang[1] + inward[1] * 0.3) * acc * dt;
              m.vel[2] += (tang[2] + inward[2] * 0.3) * acc * dt;
              break;
            }
            case 'accelerate': {
              const dir = f.forward ? norm(f.forward) : norm(m.vel, [1, 0, 0]);
              const acc = f.strength * 10 * falloff;
              m.vel[0] += dir[0] * acc * dt;
              m.vel[1] += dir[1] * acc * dt;
              m.vel[2] += dir[2] * acc * dt;
              break;
            }
            case 'damp':
              dampRate += Math.max(0, f.strength) * 2.5;
              break;
            default:
              break;
          }
        }
        m.vel[2] -= this.g * gravScale * dt;
        // Gentle grounded patrol along each sentry's beat when not disturbed by strong velocities.
        if (m.patrolAnchor && m.patrolAxis && Math.hypot(m.vel[0], m.vel[1]) < 1.2) {
          const targetOffset = Math.sin(this.t * 1.1 + (m.patrolPhase ?? 0)) * 1.6;
          if (m.patrolAxis === 'x') {
            const desiredX = m.patrolAnchor[0] + targetOffset;
            m.vel[0] += clamp((desiredX - m.pos[0]) * 2.2, -1.8, 1.8) * dt * 6;
          } else {
            const desiredY = m.patrolAnchor[1] + targetOffset;
            m.vel[1] += clamp((desiredY - m.pos[1]) * 2.2, -1.8, 1.8) * dt * 6;
          }
        }
        if (dampRate > 0) {
          const factor = Math.exp(-dampRate * dt);
          m.vel[0] *= factor;
          m.vel[1] *= factor;
          m.vel[2] *= factor;
        }
        for (let k = 0; k < 3; k++) {
          const next = [...m.pos] as [number, number, number];
          next[k]! += m.vel[k]! * dt;
          if (this.solidAt(next)) {
            const hitBlock = this.at(Math.floor(next[0]), Math.floor(next[1]), Math.floor(next[2]));
            if (k === 2 && hitBlock === SLIME && m.vel[2] < -1.5) {
              m.vel[2] = -m.vel[2] * 0.75;
            } else {
              m.vel[k] = k === 2 ? 0 : -m.vel[k]! * 0.3;
            }
          } else {
            m.pos[k] = next[k]!;
          }
        }
        m.vel[0] *= 0.9;
        m.vel[1] *= 0.9;
      }

      // Environmental fluid immersion.
      const cellHere = this.at(Math.floor(m.pos[0]), Math.floor(m.pos[1]), Math.floor(m.pos[2]));
      if (cellHere === WATER) {
        m.wet = clamp(m.wet + 30 * dt, 0, 100);
        m.burn = Math.max(0, m.burn - 40 * dt);
      } else if (cellHere === BLOOD) {
        m.blood = clamp(m.blood + 25 * dt, 0, 100);
        m.burn = Math.max(0, m.burn - 35 * dt);
      } else if (cellHere === LAVA) {
        m.burn = clamp(m.burn + 45 * dt, 0, 100);
        this.damageMob(m, 35 * dt, 'lava', stepBroken);
      } else if (cellHere === OIL) {
        m.oiled = clamp(m.oiled + 25 * dt, 0, 100);
      } else if (cellHere === ACID) {
        m.acidCoat = clamp(m.acidCoat + 25 * dt, 0, 100);
        this.damageMob(m, 22 * dt, 'acid', stepBroken);
      } else if (cellHere === POISON) {
        m.poison = clamp(m.poison + 25 * dt, 0, 100);
        this.damageMob(m, 14 * dt, 'poison', stepBroken);
      }

      // Status ticks.
      if (m.hp > 0 && m.burn > 0) {
        this.damageMob(m, m.burn * 0.4 * dt, 'heat', stepBroken);
        m.burn *= Math.exp(-0.25 * dt);
      }
      if (m.hp > 0 && m.acidCoat > 0) {
        this.damageMob(m, m.acidCoat * 0.32 * dt, 'acid', stepBroken);
        m.acidCoat *= Math.exp(-0.18 * dt);
      }
      if (m.hp > 0 && m.poison > 0) {
        this.damageMob(m, m.poison * 0.28 * dt, 'poison', stepBroken);
        m.poison *= Math.exp(-0.18 * dt);
      }
      m.frost *= Math.exp(-0.15 * dt);
      m.wet *= Math.exp(-0.08 * dt);
      m.blood *= Math.exp(-0.08 * dt);
      m.charge *= Math.exp(-0.35 * dt);
    }

    for (let i = this.reactionLog.length - 1; i >= 0; i--) {
      this.reactionLog[i]!.ttl -= dt;
      if (this.reactionLog[i]!.ttl <= 0) {
        this.reactionLog.splice(i, 1);
      }
    }

    this.syncFieldAndBarrierState();
    this.t += dt;
  }

  countBlocks(code: number): number {
    let n = 0;
    for (let i = 0; i < this.cells.length; i++) {
      if (this.cells[i] === code) n++;
    }
    return n;
  }

  metrics(): Record<string, number> {
    const aliveMobs = this.alive();
    return {
      mobHp: this.mobs.reduce((s, m) => s + m.hp, 0),
      mobsAlive: aliveMobs.length,
      blocksBroken: this.broken,
      blocksBurned: this.burned,
      explosions: this.explosions,
      reactions: this.reactionsCount,
      stoneBlocks: this.countBlocks(STONE),
      waterBlocks: this.countBlocks(WATER),
      iceBlocks: this.countBlocks(ICE),
      lavaBlocks: this.countBlocks(LAVA),
      metalBlocks: this.countBlocks(METAL),
      acidBlocks: this.countBlocks(ACID),
      gunpowderBlocks: this.countBlocks(GUNPOWDER),
      bloodBlocks: this.countBlocks(BLOOD),
      poisonBlocks: this.countBlocks(POISON),
      activeFields: this.fields.size,
      activeBarriers: this.barriers.size,
      activeTethers: this.tethers.size,
      brokenBarriersTotal: this.brokenBarriersTotal,
    };
  }
}
