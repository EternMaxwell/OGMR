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
import { distribute, falloffWeight } from '../../kits/spatial.ts';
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
  return code === WATER || code === LAVA || code === OIL || code === ACID;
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
    default:
      return null;
  }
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
  alive: boolean;
}

export interface VoxelBarrierSpec {
  center: Vec3;
  radius: number;
  hp: number;
  measure?: string;
  ownerId?: number;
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

  private syncFieldAndBarrierState(): void {
    for (const bar of this.barriers.values()) {
      if (bar.ownerId !== undefined) {
        const owner = this.mobById(bar.ownerId);
        if (owner) bar.center = [owner.pos[0], owner.pos[1], owner.pos[2]];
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
        if (bar.ownerId === m.id || dist(bar.center, m.pos) <= bar.radius + 0.4) {
          bHp += bar.hp;
        }
      }
      m.anchored = anchored;
      m.cloaked = cloaked;
      m.barrierHp = bHp;
      m.vulnerability = clamp(m.poison * 0.012 + weakenSum * 0.5, 0, 3);
    }
  }

  private pushBrokenBarrier(channelId: number): void {
    if (!this.brokenBarriers.includes(channelId)) {
      this.brokenBarriers.push(channelId);
    }
    this.brokenBarriersTotal++;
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
      const covers = (ownerId !== undefined && bar.ownerId === ownerId) || dist(bar.center, pos) <= bar.radius + 0.45;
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
    } else if (c === WATER && this.heat[i]! >= WATER_BOILS) {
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

    // 1. Direct voxel placement for matter measures with positive sign.
    const placeCode =
      measure === 'solid' ||
      measure === 'stone' ||
      measure === 'dirt' ||
      measure === 'granular' ||
      measure === 'wood' ||
      measure === 'water' ||
      measure === 'liquid' ||
      measure === 'ice' ||
      measure === 'lava' ||
      measure === 'metal' ||
      measure === 'oil' ||
      measure === 'acid' ||
      measure === 'gunpowder' ||
      measure === 'slime'
        ? blockCodeFromName(measure)
        : null;

    if (placeCode !== null && sign > 0 && opts?.targetMobId === undefined && measure !== 'acid' && measure !== 'lava') {
      const air = this.blocksIn(center, radius, (c) => c === AIR, { ...(opts?.locus ? { locus: opts.locus } : {}), falloff: 0 }).sort(
        (a, b) => b.w - a.w,
      );
      if (air.length === 0) {
        // Fallback: water/oil can still coat mobs honestly!
        if (measure === 'water' || measure === 'liquid' || measure === 'oil') {
          const mobs = this.mobsIn(center, radius, opts);
          if (mobs.length === 0) return { absorbed: 0, mobHits, blocksAffected, reactions, brokenBarriers };
          const shares = distribute(amount, mobs.map((t) => t.w));
          let abs = 0;
          mobs.forEach(({ m }, k) => {
            const s = shares[k]!;
            if (measure === 'oil') {
              const room = Math.max(0, 100 - m.oiled);
              const add = Math.min(room, s * 1.5);
              m.oiled += add;
              if (add > 0) {
                abs += add / 1.5;
                mobHits.push(m);
              }
            } else {
              const room = Math.max(0, 100 - m.wet);
              const add = Math.min(room, s * 1.6);
              m.wet += add;
              m.burn = Math.max(0, m.burn - add * 0.8);
              if (add > 0) {
                abs += add / 1.6;
                mobHits.push(m);
              }
            }
          });
          return { absorbed: clamp(abs, 0, amount), mobHits, blocksAffected, reactions, brokenBarriers };
        }
        return { absorbed: 0, mobHits, blocksAffected, reactions, brokenBarriers };
      }
      const n = Math.min(air.length, Math.floor(amount / PLACE_BLOCK_COST));
      if (n <= 0) return { absorbed: 0, mobHits, blocksAffected, reactions, brokenBarriers };
      for (let k = 0; k < n; k++) {
        const b = air[k]!;
        this.setCell(b.x, b.y, b.z, placeCode);
        blocksAffected++;
      }
      return {
        absorbed: clamp(n * PLACE_BLOCK_COST, 0, amount),
        mobHits,
        blocksAffected,
        reactions,
        brokenBarriers,
      };
    }

    const mobs = this.mobsIn(center, radius, opts);
    let absorbed = 0;

    switch (measure) {
      case 'heat':
      case 'lava': {
        const blocks = this.blocksIn(center, radius, (c) => c !== AIR, {
          ...(opts?.locus ? { locus: opts.locus } : {}),
          ...(opts?.falloff !== undefined ? { falloff: opts.falloff } : {}),
        });
        if (blocks.length === 0 && mobs.length === 0) {
          if (measure === 'lava') {
            const air = this.blocksIn(center, radius, (c) => c === AIR, { ...(opts?.locus ? { locus: opts.locus } : {}), falloff: 0 });
            const n = Math.min(air.length, Math.floor(amount / PLACE_BLOCK_COST));
            for (let k = 0; k < n; k++) {
              this.setCell(air[k]!.x, air[k]!.y, air[k]!.z, LAVA);
              blocksAffected++;
            }
            return { absorbed: clamp(n * PLACE_BLOCK_COST, 0, amount), mobHits, blocksAffected, reactions, brokenBarriers };
          }
          const inter = this.interceptBarriers(center, amount, measure);
          return { absorbed: inter.intercepted, mobHits, blocksAffected, reactions, brokenBarriers: inter.broken };
        }
        const shares = distribute(amount, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w)]);
        const mult = measure === 'lava' ? HEAT_J_PER_UNIT * 1.35 : HEAT_J_PER_UNIT;
        blocks.forEach((b, k) => {
          const s = shares[k]!;
          const c = this.cells[b.i]!;
          const usedJ = sign < 0 ? this.coolBlock(b.i, s * mult) : this.heatBlock(b.i, s * mult);
          if (usedJ > 0) {
            absorbed += usedJ / mult;
            blocksAffected++;
          }
          if (sign > 0 && c === GUNPOWDER && this.heat[b.i]! >= GUNPOWDER_IGNITES) {
            this.detonateVoxel(b.x, b.y, b.z, reactions, brokenBarriers);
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
          return { absorbed: 0, mobHits, blocksAffected, reactions, brokenBarriers };
        }
        const shares = distribute(amount, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w)]);
        blocks.forEach((b, k) => {
          const usedJ = this.coolBlock(b.i, shares[k]! * HEAT_J_PER_UNIT);
          if (usedJ > 0) {
            absorbed += usedJ / HEAT_J_PER_UNIT;
            blocksAffected++;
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
          const inter = this.interceptBarriers(center, amount, 'kinetic');
          return { absorbed: inter.intercepted, mobHits, blocksAffected, reactions, brokenBarriers: inter.broken };
        }
        const mobPortion = mobs.length > 0 ? amount * (blocks.length > 0 ? 0.6 : 1.0) : 0;
        const blockPortion = amount - mobPortion;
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
          const inter = this.interceptBarriers(center, amount, 'electricity');
          return { absorbed: inter.intercepted, mobHits, blocksAffected, reactions, brokenBarriers: inter.broken };
        }
        const shares = distribute(amount, [...mobs.map((m) => m.w), ...blocks.map((b) => b.w * 0.4)]);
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
        if (blocks.length === 0 && mobs.length === 0) {
          const air = this.blocksIn(center, radius, (c) => c === AIR, { ...(opts?.locus ? { locus: opts.locus } : {}), falloff: 0 });
          const n = Math.min(air.length, Math.floor(amount / PLACE_BLOCK_COST));
          for (let k = 0; k < n; k++) {
            this.setCell(air[k]!.x, air[k]!.y, air[k]!.z, ACID);
            blocksAffected++;
          }
          return { absorbed: clamp(n * PLACE_BLOCK_COST, 0, amount), mobHits, blocksAffected, reactions, brokenBarriers };
        }
        const shares = distribute(amount, [...blocks.map((b) => b.w), ...mobs.map((m) => m.w)]);
        blocks.forEach((b, k) => {
          const usedJ = this.breakBlock(b.i, shares[k]! * BREAK_J_PER_UNIT * 1.15);
          if (usedJ > 0) {
            absorbed += usedJ / (BREAK_J_PER_UNIT * 1.15);
            blocksAffected++;
          }
        });
        mobs.forEach(({ m }, k) => {
          const s = shares[blocks.length + k]!;
          const pRoom = Math.max(0, 100 - m.poison);
          const pAdd = Math.min(pRoom, s * 1.1);
          m.poison += pAdd;
          let used = (pAdd / 1.1) * 0.35;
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

      case 'cohesion':
      case 'healing':
      case 'vitality': {
        if (measure === 'cohesion' && sign < 0) {
          const res = this.excavateVoxels(center, radius, amount);
          return {
            absorbed: res.absorbed,
            mobHits,
            blocksAffected: res.brokenCount,
            reactions,
            brokenBarriers: res.brokenBarriers,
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
      case 'poison':
      case 'radiance': {
        const blocks =
          measure === 'poison'
            ? []
            : this.blocksIn(center, radius, (c) => HARDNESS[c] !== undefined, {
                ...(opts?.locus ? { locus: opts.locus } : {}),
              });
        if (blocks.length === 0 && mobs.length === 0) {
          const inter = this.interceptBarriers(center, amount, measure);
          return { absorbed: inter.intercepted, mobHits, blocksAffected, reactions, brokenBarriers: inter.broken };
        }
        const shares = distribute(amount, [...mobs.map((m) => m.w), ...blocks.map((b) => b.w * 0.5)]);
        mobs.forEach(({ m }, k) => {
          const s = shares[k]!;
          let used = 0;
          if (measure === 'poison') {
            const pRoom = Math.max(0, 100 - m.poison);
            const pAdd = Math.min(pRoom, s * 1.2);
            m.poison += pAdd;
            used += (pAdd / 1.2) * 0.45;
          }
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
  ): { absorbed: number; convertedCount: number } {
    if (!(amount > 0)) return { absorbed: 0, convertedCount: 0 };
    const targets = this.blocksIn(center, radius, (c) => {
      if (c === AIR || c === targetBlock) return false;
      return fromFilter ? fromFilter(c) : true;
    }).sort((a, b) => b.w - a.w);
    if (targets.length === 0) return { absorbed: 0, convertedCount: 0 };
    const n = Math.min(targets.length, Math.floor(amount / PLACE_BLOCK_COST));
    if (n <= 0) return { absorbed: 0, convertedCount: 0 };
    for (let k = 0; k < n; k++) {
      const b = targets[k]!;
      this.setCell(b.x, b.y, b.z, targetBlock);
    }
    return { absorbed: clamp(n * PLACE_BLOCK_COST, 0, amount), convertedCount: n };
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
      if (rem < 5) break;
      if (dist(center, f.center) <= radius + f.radius) {
        this.fields.delete(id);
        removedFields.push(id);
        const spent = Math.min(rem, 15);
        rem -= spent;
        absorbed += spent;
      }
    }
    for (const [id, bar] of [...this.barriers.entries()]) {
      if (rem < 5) break;
      if (dist(center, bar.center) <= radius + bar.radius) {
        this.barriers.delete(id);
        removedBarriers.push(id);
        const spent = Math.min(rem, 15);
        rem -= spent;
        absorbed += spent;
      }
    }
    for (const [id, t] of [...this.tethers.entries()]) {
      if (rem < 5) break;
      const a = this.mobById(t.aId);
      if (a && dist(center, a.pos) <= radius + 0.5) {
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
      const dirt = m.burn + m.frost + m.oiled + m.charge + m.poison + m.imbuePower;
      if (dirt <= 0) continue;
      const ratio = clamp((rem * 3) / dirt, 0, 1);
      const cleared = dirt * ratio;
      m.burn *= 1 - ratio;
      m.frost *= 1 - ratio;
      m.oiled *= 1 - ratio;
      m.charge *= 1 - ratio;
      m.poison *= 1 - ratio;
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
      const base = m.imbued === measure ? m.imbuePower : 0;
      const room = Math.max(0, 100 - base);
      const gain = Math.min(room, share * 2);
      if (gain <= 0) continue;
      m.imbued = measure;
      m.imbuePower = clamp(base + gain, 0, 100);
      absorbed += gain / 2;
      hits.push(m);
    }
    return { absorbed: clamp(absorbed, 0, amount), hits };
  }

  catalyze(
    center: Vec3,
    radius: number,
    amount: number,
  ): { absorbed: number; reactions: string[]; brokenBarriers: number[] } {
    const reactions: string[] = [];
    const brokenBarriers: number[] = [];
    if (!(amount > 0)) return { absorbed: 0, reactions, brokenBarriers };
    let rem = amount;
    let absorbed = 0;
    const blocks = this.blocksIn(
      center,
      radius,
      (c) => c === GUNPOWDER || c === OIL || c === ICE || c === LAVA || c === ACID,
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
        const spent = Math.min(rem, 10);
        rem -= spent;
        absorbed += spent;
      } else if (c === LAVA) {
        this.setCell(b.x, b.y, b.z, STONE);
        this.reactionsCount++;
        reactions.push(`lava_quench:${b.x},${b.y},${b.z}`);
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
        const spent = Math.min(rem, 12);
        rem -= spent;
        absorbed += spent;
      }
    }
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
    const dest: Vec3 = [
      clamp(destination[0], 0.5, this.nx - 0.5),
      clamp(destination[1], 0.5, this.ny - 0.5),
      clamp(destination[2], 0.5, this.nz - 0.5),
    ];
    if (this.solidAt(dest)) return { moved: false, mob: m, reason: 'blocked' };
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
    const steps = Math.max(1, Math.ceil(maxDist / 0.15));
    const ignore = opts?.ignoreMobIds ?? [];
    let prev: Vec3 = [origin[0], origin[1], origin[2]];

    for (let k = 1; k <= steps; k++) {
      const t = (k / steps) * maxDist;
      const p: Vec3 = [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t];

      for (const bar of this.barriers.values()) {
        if (!bar.alive || bar.hp <= 0) continue;
        if (dist(p, bar.center) <= bar.radius) {
          return { kind: 'barrier', t, point: p, normal: norm(sub(p, bar.center), [0, 0, 1]), id: bar.channelId };
        }
      }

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
    return null;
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
      else if (substance === 'oil' || substance === 'oiled') val = m.oiled;
      else if (substance === 'electricity' || substance === 'charge') val = m.charge;
      else if (substance === 'acid' || substance === 'poison') val = m.poison;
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
              if (nc === WATER) {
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
      } else if (cellHere === LAVA) {
        m.burn = clamp(m.burn + 45 * dt, 0, 100);
        this.damageMob(m, 35 * dt, 'lava', stepBroken);
      } else if (cellHere === OIL) {
        m.oiled = clamp(m.oiled + 25 * dt, 0, 100);
      } else if (cellHere === ACID) {
        m.poison = clamp(m.poison + 25 * dt, 0, 100);
        this.damageMob(m, 22 * dt, 'acid', stepBroken);
      }

      // Status ticks.
      if (m.hp > 0 && m.burn > 0) {
        this.damageMob(m, m.burn * 0.4 * dt, 'heat', stepBroken);
        m.burn *= Math.exp(-0.25 * dt);
      }
      if (m.hp > 0 && m.poison > 0) {
        this.damageMob(m, m.poison * 0.28 * dt, 'poison', stepBroken);
        m.poison *= Math.exp(-0.18 * dt);
      }
      m.frost *= Math.exp(-0.15 * dt);
      m.wet *= Math.exp(-0.08 * dt);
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
      activeFields: this.fields.size,
      activeBarriers: this.barriers.size,
      activeTethers: this.tethers.size,
      brokenBarriersTotal: this.brokenBarriersTotal,
    };
  }
}
