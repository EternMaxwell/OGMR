/**
 * 3D Rapier WASM Rigid-Body Arena World (`worlds/rapier/world.ts`).
 *
 * Built on `@dimforge/rapier3d-compat` rigid bodies, collision events, and CCD shape sweeps.
 * Upgraded with per-body materials, thermodynamics, elemental coats, real 3D force/status
 * fields applying genuine Rapier forces & damping, intercepting 3D barriers (with broken
 * barrier reporting), 3D damped Hooke spring tethers, explosive detonations, ice melting,
 * metal electric conduction, and honest measure absorption.
 * z is up.
 */
import RAPIER from '@dimforge/rapier3d-compat';
import { locusEffectiveRadius, type SpatialLocusData } from '../../kits/locus.ts';
import { pointInSpatialLocus } from '../../kits/physical-shapes.ts';
import { distribute, falloffWeight, type Hit } from '../../kits/spatial.ts';
import { clamp } from '../../kits/util.ts';
import { dist, dot, len, norm, sub, type Vec3 } from '../../kits/vec.ts';

await RAPIER.init();

/** Base structural integrity in J per m^3 of wood crate volume. */
export const INTEGRITY_PER_M3 = 2e4;
/** Crates smaller than this (half-extent, m) crumble instead of shattering. */
const MIN_HALF = 0.06;

/** Collision groups (membership << 16 | filter): projectiles meet only the ground physically. */
const GROUND_GROUPS = (0x0001 << 16) | 0xffff;
const BODY_GROUPS = (0x0002 << 16) | 0xffff;
const PROJECTILE_GROUPS = (0x0004 << 16) | 0x0001;
const IDENTITY = { x: 0, y: 0, z: 0, w: 1 };

const AMBIENT_TEMP = 20;
const MIN_TEMP = -120;
const MAX_TEMP = 1200;
const MAX_LIVE_BODIES = 120;
const MAX_REACTION_LOG = 48;
const KINETIC_J_PER_UNIT = 48;
const DAMAGE_J_PER_UNIT = 40;
const SPAWN_COST = 18;

export type RapierMaterial = 'wood' | 'stone' | 'metal' | 'ice' | 'explosive';

export type RapierFieldKind =
  | 'attract'
  | 'repel'
  | 'vortex'
  | 'levitate'
  | 'accelerate'
  | 'damp'
  | 'weaken'
  | 'anchor'
  | 'cloak';

const MAT_DENSITY: Record<RapierMaterial, number> = {
  wood: 600,
  stone: 1800,
  metal: 2600,
  ice: 900,
  explosive: 550,
};

const MAT_INTEGRITY_MULT: Record<RapierMaterial, number> = {
  wood: 1.0,
  stone: 2.0,
  metal: 2.6,
  ice: 0.7,
  explosive: 0.55,
};

export interface Projectile {
  id: number;
  rb: RAPIER.RigidBody;
  collider: RAPIER.Collider;
  radius: number;
  /** Gravity scale requested for the projectile (zones/fields multiply it). */
  baseGravity: number;
  prev: Vec3;
  /** Contacts since the adapter last read them. */
  contacts: Hit[];
  /** Bodies already struck (each is reported once). */
  struck: Set<number>;
}

export interface Body {
  id: number;
  rb: RAPIER.RigidBody;
  colliderHandle: number;
  shape: 'box' | 'ball';
  /** Half-extent (box) or radius (ball), m. */
  size: number;
  mat: RapierMaterial;
  integrity: number;
  maxIntegrity: number;
  alive: boolean;
  lastPos: Vec3;
  lastVel: Vec3;
  /** Temperature in degrees Celsius. */
  temp: number;
  frost: number;
  wet: number;
  oiled: number;
  charge: number;
  acidCoat: number;
  burning: number;
  vulnerability: number;
  barrierHp: number;
  anchored: boolean;
  cloaked: boolean;
  imbued: string | null;
  imbuePower: number;
}

export interface RapierZone {
  id: number;
  center: Vec3;
  radius: number;
  locus?: SpatialLocusData;
  factor: number;
}

export interface RapierField {
  channelId: number;
  kind: RapierFieldKind;
  center: [number, number, number];
  radius: number;
  strength: number;
  forward?: [number, number, number];
  axis?: [number, number, number];
  locus?: SpatialLocusData;
}

export interface RapierFieldSpec {
  kind: RapierFieldKind;
  center: Vec3;
  radius: number;
  strength?: number;
  forward?: Vec3;
  axis?: Vec3;
  locus?: SpatialLocusData;
}

export interface RapierBarrier {
  channelId: number;
  center: [number, number, number];
  radius: number;
  hp: number;
  maxHp: number;
  measure: string;
  ownerId?: number;
  alive: boolean;
}

export interface RapierBarrierSpec {
  center: Vec3;
  radius: number;
  hp: number;
  measure?: string;
  ownerId?: number;
}

export interface RapierTether {
  channelId: number;
  aId: number;
  bId?: number;
  anchor?: [number, number, number];
  restLength: number;
  stiffness: number;
  damping: number;
  maxForce: number;
}

export interface RapierTetherSpec {
  aId: number;
  bId?: number;
  anchor?: Vec3;
  restLength?: number;
  stiffness?: number;
  damping?: number;
  maxForce?: number;
}

export interface RapierApplyOptions {
  dir?: Vec3;
  locus?: SpatialLocusData;
  falloff?: number;
  targetId?: number;
  sign?: number;
}

export interface RapierApplyResult {
  absorbed: number;
  hits: Body[];
  reactions: string[];
  brokenBarriers: number[];
  destroyedIds: number[];
}

export interface RapierRaycastHit {
  kind: 'body' | 'barrier' | 'ground';
  t: number;
  point: Vec3;
  normal: Vec3;
  id?: number;
}

export interface RapierSubstanceQuery {
  count: number;
  intensity: number;
  hits: Body[];
}

export interface RapierReactionLogEntry {
  pos: Vec3;
  text: string;
  color: string;
  ttl: number;
}

function matFromMeasure(measure: string): RapierMaterial | null {
  switch (measure) {
    case 'wood':
      return 'wood';
    case 'stone':
    case 'solid':
    case 'granular':
      return 'stone';
    case 'metal':
      return 'metal';
    case 'ice':
      return 'ice';
    case 'explosive':
    case 'gunpowder':
      return 'explosive';
    default:
      return null;
  }
}

export class RapierWorld {
  readonly g = 9.81;
  readonly engine: RAPIER.World;
  readonly bodies: Body[] = [];
  zones: RapierZone[] = [];
  readonly fields = new Map<number, RapierField>();
  readonly barriers = new Map<number, RapierBarrier>();
  readonly tethers = new Map<number, RapierTether>();
  readonly brokenBarriers: number[] = [];
  readonly reactionLog: RapierReactionLogEntry[] = [];

  shattered = 0;
  crumbled = 0;
  detonations = 0;
  reactionsCount = 0;
  brokenBarriersTotal = 0;
  t = 0;

  private nextId = 1;
  private stale = true;
  private disposed = false;
  readonly projectiles = new Map<number, Projectile>();
  private readonly byCollider = new Map<number, Projectile>();
  private readonly bodyByCollider = new Map<number, Body>();
  private readonly events = new RAPIER.EventQueue(true);
  private readonly anchorPins = new Map<number, Vec3>();
  private readonly manualAnchor = new Set<number>();
  private readonly manualCloak = new Set<number>();

  /** Length of the last step, for velocity changes the adapter applies between steps. */
  lastDt = 1 / 30;

  constructor(stage = true) {
    this.engine = new RAPIER.World({ x: 0, y: 0, z: -this.g });
    this.engine.createCollider(
      RAPIER.ColliderDesc.cuboid(60, 60, 0.5)
        .setTranslation(0, 0, -0.5)
        .setFriction(0.8)
        .setCollisionGroups(GROUND_GROUPS),
    );
    if (stage) {
      this.stageDemolitionTower();
    }
  }

  /**
   * Stages a stable 3-story 3D demolition tower centered around (11, 0, 0):
   * stone base blocks, wood mid/upper crates, ice corner columns, an explosive
   * level-2 core crate, and 2 heavy metal wrecking spheres on the ground slab.
   */
  stageDemolitionTower(): void {
    const h = 0.28;
    const xTower = 11.15;
    const z1 = h;
    const z2 = h * 3 + 0.005;
    const z3 = h * 5 + 0.01;
    const innerCols = [-0.62, 0, 0.62] as const;
    const cornerCols = [-1.24, 1.24] as const;

    // Level 1: solid stone base blocks + ice corner column bases
    for (const y of innerCols) {
      this.addBox([xTower, y, z1], h, MAT_DENSITY.stone, [0, 0, 0], 'stone');
    }
    for (const y of cornerCols) {
      this.addBox([xTower, y, z1], h, MAT_DENSITY.ice, [0, 0, 0], 'ice');
    }

    // Level 2: wood mid-tier crates flanking 1 central explosive core + ice corner mid-columns
    for (const y of innerCols) {
      const mat: RapierMaterial = y === 0 ? 'explosive' : 'wood';
      this.addBox([xTower, y, z2], h, MAT_DENSITY[mat], [0, 0, 0], mat);
    }
    for (const y of cornerCols) {
      this.addBox([xTower, y, z2], h, MAT_DENSITY.ice, [0, 0, 0], 'ice');
    }

    // Level 3: wood upper-tier crates + ice corner column caps
    for (const y of innerCols) {
      this.addBox([xTower, y, z3], h, MAT_DENSITY.wood, [0, 0, 0], 'wood');
    }
    for (const y of cornerCols) {
      this.addBox([xTower, y, z3], h, MAT_DENSITY.ice, [0, 0, 0], 'ice');
    }

    // 2 heavy metal wrecking spheres poised nearby on the ground slab
    this.addBall([8.4, -1.4, 0.42], 0.42, MAT_DENSITY.metal, 'metal');
    this.addBall([8.4, 1.4, 0.42], 0.42, MAT_DENSITY.metal, 'metal');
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

  addBox(
    pos: Vec3,
    half: number,
    density = 600,
    vel: Vec3 = [0, 0, 0],
    mat: RapierMaterial = 'wood',
  ): Body {
    const rb = this.engine.createRigidBody(
      RAPIER.RigidBodyDesc.dynamic()
        .setTranslation(pos[0], pos[1], pos[2])
        .setLinvel(vel[0], vel[1], vel[2])
        .setCcdEnabled(true),
    );
    const collider = this.engine.createCollider(
      RAPIER.ColliderDesc.cuboid(half, half, half)
        .setDensity(density)
        .setFriction(mat === 'ice' ? 0.12 : 0.7)
        .setCollisionGroups(BODY_GROUPS),
      rb,
    );
    const maxIntegrity = INTEGRITY_PER_M3 * (2 * half) ** 3 * MAT_INTEGRITY_MULT[mat];
    return this.track(rb, collider.handle, 'box', half, mat, maxIntegrity, pos, vel);
  }

  addBall(
    pos: Vec3,
    radius: number,
    density = 900,
    mat: RapierMaterial = 'metal',
  ): Body {
    const rb = this.engine.createRigidBody(
      RAPIER.RigidBodyDesc.dynamic()
        .setTranslation(pos[0], pos[1], pos[2])
        .setCcdEnabled(true),
    );
    const collider = this.engine.createCollider(
      RAPIER.ColliderDesc.ball(radius)
        .setDensity(density)
        .setFriction(mat === 'ice' ? 0.1 : 0.5)
        .setRestitution(0.3)
        .setCollisionGroups(BODY_GROUPS),
      rb,
    );
    const vol = (4 / 3) * Math.PI * radius ** 3;
    const maxIntegrity = INTEGRITY_PER_M3 * vol * MAT_INTEGRITY_MULT[mat] * 2;
    return this.track(rb, collider.handle, 'ball', radius, mat, maxIntegrity, pos, [0, 0, 0]);
  }

  private track(
    rb: RAPIER.RigidBody,
    colliderHandle: number,
    shape: Body['shape'],
    size: number,
    mat: RapierMaterial,
    maxIntegrity: number,
    pos: Vec3,
    vel: Vec3,
  ): Body {
    const b: Body = {
      id: this.nextId++,
      rb,
      colliderHandle,
      shape,
      size,
      mat,
      integrity: maxIntegrity,
      maxIntegrity,
      alive: true,
      lastPos: [pos[0], pos[1], pos[2]],
      lastVel: [vel[0], vel[1], vel[2]],
      temp: mat === 'ice' ? -15 : AMBIENT_TEMP,
      frost: mat === 'ice' ? 40 : 0,
      wet: 0,
      oiled: 0,
      charge: 0,
      acidCoat: 0,
      burning: 0,
      vulnerability: 0,
      barrierHp: 0,
      anchored: false,
      cloaked: false,
      imbued: null,
      imbuePower: 0,
    };
    rb.userData = b.id;
    this.bodyByCollider.set(colliderHandle, b);
    this.stale = true;
    this.bodies.push(b);
    this.syncFieldAndBarrierState();
    return b;
  }

  live(): Body[] {
    return this.bodies.filter((b) => b.alive);
  }

  bodyById(id: number): Body | undefined {
    const b = this.bodies.find((x) => x.id === id);
    return b && b.alive ? b : undefined;
  }

  pos(b: Body): Vec3 {
    if (!b.alive || this.disposed) return [b.lastPos[0], b.lastPos[1], b.lastPos[2]];
    const t = b.rb.translation();
    b.lastPos = [t.x, t.y, t.z];
    return [t.x, t.y, t.z];
  }

  vel(b: Body): Vec3 {
    if (!b.alive || this.disposed) return [b.lastVel[0], b.lastVel[1], b.lastVel[2]];
    const v = b.rb.linvel();
    b.lastVel = [v.x, v.y, v.z];
    return [v.x, v.y, v.z];
  }

  isProjectile(collider: RAPIER.Collider): boolean {
    return this.byCollider.has(collider.handle);
  }

  bodyOf(collider: RAPIER.Collider): Body | undefined {
    const b = this.bodyByCollider.get(collider.handle);
    return b && b.alive ? b : undefined;
  }

  // ---- Reversible Fields, Barriers, Tethers -------------------------------------------

  setField(channelId: number, spec: RapierFieldSpec): RapierField {
    const f: RapierField = {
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

  setBarrier(channelId: number, spec: RapierBarrierSpec): RapierBarrier {
    const maxHp = Math.max(1, spec.hp);
    const bar: RapierBarrier = {
      channelId,
      center: [spec.center[0], spec.center[1], spec.center[2]],
      radius: Math.max(0.2, spec.radius),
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

  setTether(channelId: number, spec: RapierTetherSpec): RapierTether | null {
    const a = this.bodyById(spec.aId);
    if (!a) return null;
    const b = spec.bId !== undefined ? this.bodyById(spec.bId) : undefined;
    const posA = this.pos(a);
    const posB: Vec3 | undefined = b ? this.pos(b) : spec.anchor;
    if (!posB) return null;
    const tether: RapierTether = {
      channelId,
      aId: spec.aId,
      ...(spec.bId !== undefined ? { bId: spec.bId } : {}),
      ...(spec.anchor ? { anchor: [spec.anchor[0], spec.anchor[1], spec.anchor[2]] as [number, number, number] } : {}),
      restLength: Math.max(0.05, spec.restLength ?? dist(posA, posB)),
      stiffness: Math.max(0.1, spec.stiffness ?? 120),
      damping: Math.max(0, spec.damping ?? 18),
      maxForce: Math.max(20, spec.maxForce ?? 4000),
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

  private fieldContains(f: RapierField, p: Vec3, pad: number): number {
    if (f.locus) {
      const c = pointInSpatialLocus(p, f.locus, 3, pad);
      return c.inside ? c.dist : -1;
    }
    const d = dist(f.center, p);
    return d <= f.radius + pad ? d : -1;
  }

  private syncFieldAndBarrierState(): void {
    if (this.disposed) return;
    for (const bar of this.barriers.values()) {
      if (bar.ownerId !== undefined) {
        const owner = this.bodyById(bar.ownerId);
        if (owner) {
          const op = this.pos(owner);
          bar.center = [op[0], op[1], op[2]];
        }
      }
    }
    for (const b of this.live()) {
      const p = this.pos(b);
      let weakenSum = 0;
      let anchored = this.manualAnchor.has(b.id);
      let cloaked = this.manualCloak.has(b.id);
      for (const f of this.fields.values()) {
        if (this.fieldContains(f, p, b.size) < 0) continue;
        if (f.kind === 'weaken') weakenSum += Math.max(0, f.strength);
        else if (f.kind === 'anchor') anchored = true;
        else if (f.kind === 'cloak') cloaked = true;
      }
      if (anchored && !this.anchorPins.has(b.id)) {
        this.anchorPins.set(b.id, [...p]);
      } else if (!anchored) {
        this.anchorPins.delete(b.id);
      }
      let bHp = 0;
      for (const bar of this.barriers.values()) {
        if (!bar.alive || bar.hp <= 0) continue;
        if (bar.ownerId === b.id || dist(bar.center, p) <= bar.radius + b.size) {
          bHp += bar.hp;
        }
      }
      b.anchored = anchored;
      b.cloaked = cloaked;
      b.barrierHp = bHp;
      b.vulnerability = clamp(b.acidCoat * 0.015 + weakenSum * 0.5, 0, 3);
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
      const covers = (ownerId !== undefined && bar.ownerId === ownerId) || dist(bar.center, pos) <= bar.radius + 0.35;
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

  /** Reduce integrity honestly; returns Joules actually absorbed (including barrier interception). */
  damage(b: Body, joules: number, measure = 'damage'): number {
    if (!b.alive || this.disposed || !(joules > 0)) return 0;
    const p = this.pos(b);
    const inter = this.interceptBarriers(p, joules / DAMAGE_J_PER_UNIT, measure, b.id);
    let absorbedJ = inter.intercepted * DAMAGE_J_PER_UNIT;
    const remJ = inter.remaining * DAMAGE_J_PER_UNIT;

    if (remJ > 0 && b.alive) {
      const mult = 1 + b.vulnerability;
      const applied = Math.min(b.integrity, remJ * mult);
      b.integrity -= applied;
      absorbedJ += applied / mult;

      if (b.integrity <= 1e-9) {
        const v = this.vel(b);
        const wasExplosive = b.mat === 'explosive';
        const mat = b.mat;
        const shape = b.shape;
        const size = b.size;
        this.remove(b);
        if (wasExplosive) {
          this.detonateAt(p, size);
        } else if (shape === 'box') {
          const h = size / 2;
          if (h < MIN_HALF || mat === 'ice') {
            this.crumbled++;
            this.logReaction(p, mat === 'ice' ? 'MELT!' : 'CRUMBLE!', mat === 'ice' ? '#38bdf8' : '#94a3b8');
          } else {
            this.shattered++;
            this.logReaction(p, 'SHATTER!', '#f59e0b');
            if (this.live().length + 8 <= MAX_LIVE_BODIES) {
              for (const sx of [-1, 1]) {
                for (const sy of [-1, 1]) {
                  for (const sz of [-1, 1]) {
                    this.addBox(
                      [p[0] + sx * h, p[1] + sy * h, Math.max(h, p[2] + sz * h)],
                      h * 0.98,
                      MAT_DENSITY[mat],
                      [v[0] + sx, v[1] + sy, v[2] + sz],
                      mat,
                    );
                  }
                }
              }
            }
          }
        } else {
          this.crumbled++;
        }
      }
    }
    return Math.min(joules, absorbedJ);
  }

  private detonateAt(origin: Vec3, size: number): void {
    this.detonations++;
    this.reactionsCount++;
    this.logReaction(origin, 'DETONATE!', '#ef4444', 2.0);
    const blastRadius = Math.max(3.5, size * 14);
    for (const other of this.live()) {
      const op = this.pos(other);
      const d = dist(origin, op);
      if (d > blastRadius + other.size) continue;
      const w = Math.max(0.15, 1 - d / (blastRadius + other.size));
      other.temp = clamp(other.temp + 180 * w, MIN_TEMP, MAX_TEMP);
      if (!other.anchored) {
        const dir = norm(sub(op, origin), [0, 0, 1]);
        const j = other.rb.mass() * 11 * w;
        other.rb.applyImpulse({ x: dir[0] * j, y: dir[1] * j, z: (Math.abs(dir[2]) + 0.35) * j }, true);
      }
      this.damage(other, 2600 * w, 'heat');
    }
  }

  private conductElectricity(source: Body, power: number, reactions: string[]): void {
    const srcPos = this.pos(source);
    const arcRadius = 4.0;
    for (const other of this.live()) {
      if (other.id === source.id) continue;
      const op = this.pos(other);
      const d = dist(srcPos, op);
      if (d > arcRadius + other.size) continue;
      if (other.mat !== 'metal' && other.wet <= 5 && other.charge <= 20) continue;
      const w = Math.max(0.25, 1 - d / arcRadius);
      other.charge = clamp(other.charge + power * 0.5 * w, 0, 100);
      this.damage(other, power * DAMAGE_J_PER_UNIT * 0.45 * w, 'electricity');
      this.reactionsCount++;
      reactions.push(`electric_arc:${source.id}->${other.id}`);
      this.logReaction(op, 'ARC!', '#facc15', 1.2);
    }
  }

  private remove(b: Body): void {
    if (!b.alive) return;
    if (!this.disposed) {
      const t = b.rb.translation();
      const v = b.rb.linvel();
      b.lastPos = [t.x, t.y, t.z];
      b.lastVel = [v.x, v.y, v.z];
    }
    b.alive = false;
    this.anchorPins.delete(b.id);
    this.bodyByCollider.delete(b.colliderHandle);
    const idx = this.bodies.indexOf(b);
    if (idx >= 0) this.bodies.splice(idx, 1);
    if (!this.disposed) {
      this.engine.removeRigidBody(b.rb);
      this.stale = true;
    }
  }

  // ---- Honest Measure Application & Domain Operations ---------------------------------

  private targetsIn(center: Vec3, radius: number, opts?: RapierApplyOptions): Array<{ b: Body; p: Vec3; w: number }> {
    const falloff = opts?.falloff ?? 0.5;
    if (opts?.targetId !== undefined) {
      const b = this.bodyById(opts.targetId);
      return b ? [{ b, p: this.pos(b), w: 1 }] : [];
    }
    const out: Array<{ b: Body; p: Vec3; w: number }> = [];
    for (const b of this.live()) {
      const p = this.pos(b);
      if (opts?.locus) {
        const c = pointInSpatialLocus(p, opts.locus, 3, b.size);
        if (!c.inside) continue;
        out.push({ b, p, w: Math.max(c.falloff, 0.05) });
      } else {
        const d = dist(center, p);
        if (d > radius + b.size) continue;
        out.push({ b, p, w: Math.max(falloffWeight(Math.min(d, radius), Math.max(radius, 1e-6), falloff), 0.05) });
      }
    }
    return out;
  }

  applyMeasure(
    measure: string,
    amount: number,
    center: Vec3,
    radius = 2.0,
    opts?: RapierApplyOptions,
  ): RapierApplyResult {
    const reactions: string[] = [];
    const brokenBarriers: number[] = [];
    const destroyedIds: number[] = [];
    if (this.disposed || !(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, hits: [], reactions, brokenBarriers, destroyedIds };
    }
    const sign = opts?.sign !== undefined && opts.sign < 0 ? -1 : 1;

    // 1. Spawn a real Rapier body for material measures.
    const spawnMat = matFromMeasure(measure);
    if (spawnMat && sign > 0 && opts?.targetId === undefined) {
      if (amount < SPAWN_COST || this.live().length >= MAX_LIVE_BODIES) {
        return { absorbed: 0, hits: [], reactions, brokenBarriers, destroyedIds };
      }
      const spent = Math.min(amount, 60);
      const half = clamp(0.18 + spent * 0.002, 0.2, 0.35);
      const spawned = this.addBox(
        [center[0], center[1], Math.max(half + 0.05, center[2])],
        half,
        MAT_DENSITY[spawnMat],
        [0, 0, 0],
        spawnMat,
      );
      return { absorbed: spent, hits: [spawned], reactions, brokenBarriers, destroyedIds };
    }

    const targets = this.targetsIn(center, radius, opts);
    if (targets.length === 0) {
      if (
        measure === 'damage' ||
        measure === 'kinetic' ||
        measure === 'heat' ||
        measure === 'lava' ||
        measure === 'electricity' ||
        measure === 'acid' ||
        (measure === 'cohesion' && sign < 0)
      ) {
        const inter = this.interceptBarriers(center, amount, measure);
        return { absorbed: inter.intercepted, hits: [], reactions, brokenBarriers: inter.broken, destroyedIds };
      }
      return { absorbed: 0, hits: [], reactions, brokenBarriers, destroyedIds };
    }

    const shares = distribute(amount, targets.map((t) => t.w));
    const hits: Body[] = [];
    let absorbed = 0;

    switch (measure) {
      case 'kinetic': {
        targets.forEach(({ b, p }, i) => {
          const share = shares[i]!;
          if (!b.alive || share <= 0) return;
          const inter = this.interceptBarriers(p, share * 0.5, 'kinetic', b.id);
          for (const id of inter.broken) brokenBarriers.push(id);
          let used = inter.intercepted;
          const rem = Math.max(0, share - used);
          if (!b.anchored && rem > 0) {
            const dir = opts?.dir ? norm(opts.dir) : norm(sub(p, center), [1, 0, 0]);
            const m = Math.max(0.1, b.rb.mass());
            const v = this.vel(b);
            const along = dot(v, dir);
            const q = along * Math.abs(along) + (sign * 2 * rem * KINETIC_J_PER_UNIT) / m;
            const targetAlong = clamp(Math.sign(q) * Math.sqrt(Math.abs(q)), -45, 45);
            const dv = targetAlong - along;
            if (Math.abs(dv) > 1e-9) {
              const j = m * dv;
              b.rb.applyImpulse({ x: dir[0] * j, y: dir[1] * j, z: dir[2] * j }, true);
              const dE = Math.abs(0.5 * m * (targetAlong * targetAlong - along * along));
              used += Math.min(rem, dE / KINETIC_J_PER_UNIT);
            }
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(b);
          }
        });
        break;
      }

      case 'heat':
      case 'lava': {
        const tempRate = measure === 'lava' ? 4.2 : 3.2;
        targets.forEach(({ b }, i) => {
          const share = shares[i]!;
          if (!b.alive || share <= 0) return;
          let used = 0;
          if (b.frost > 0) {
            const fc = Math.min(b.frost, share * 2);
            b.frost -= fc;
            used += fc / 2;
          }
          let rem = share - used;
          if (rem > 0 && b.wet > 0) {
            const ev = Math.min(b.wet, rem * 1.5);
            b.wet -= ev;
            used += ev / 1.5;
            rem = share - used;
          }
          if (rem > 0) {
            const room = Math.max(0, MAX_TEMP - b.temp);
            const dt = Math.min(room, rem * tempRate);
            b.temp += dt;
            used += dt / tempRate;
            rem = share - used;
          }
          if (rem > 0 && b.alive) {
            const jSpent = this.damage(b, rem * DAMAGE_J_PER_UNIT * (measure === 'lava' ? 1.1 : 0.65), measure);
            used += jSpent / DAMAGE_J_PER_UNIT;
            if (!b.alive) destroyedIds.push(b.id);
          }
          if (b.alive && b.oiled > 5 && b.temp >= 65) {
            b.burning = clamp(b.burning + 30 + b.oiled * 0.6, 0, 100);
            b.temp = clamp(b.temp + 100, MIN_TEMP, MAX_TEMP);
            b.oiled = 0;
            this.reactionsCount++;
            reactions.push(`oil_ignition:${b.id}`);
            this.logReaction(this.pos(b), 'IGNITE!', '#f97316');
          }
          if (b.alive && b.mat === 'ice' && b.temp > 2) {
            const meltPos = this.pos(b);
            const meltJ = (b.temp - 2) * 35;
            this.damage(b, meltJ, 'heat');
            b.wet = clamp(b.wet + 35, 0, 100);
            this.reactionsCount++;
            reactions.push(`ice_melt:${b.id}`);
            this.logReaction(meltPos, 'MELT!', '#38bdf8');
            if (!b.alive) destroyedIds.push(b.id);
          }
          if (b.alive && b.mat === 'explosive' && b.temp >= 140) {
            const posNow = this.pos(b);
            const sz = b.size;
            this.remove(b);
            this.detonateAt(posNow, sz);
            destroyedIds.push(b.id);
            reactions.push(`explosive_detonation:${b.id}`);
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(b);
          }
        });
        break;
      }

      case 'frost': {
        const coolRate = 2.6;
        targets.forEach(({ b }, i) => {
          const share = shares[i]!;
          if (!b.alive || share <= 0) return;
          let used = 0;
          if (b.burning > 0) {
            const q = Math.min(b.burning, share * 2.5);
            b.burning -= q;
            used += q / 2.5;
          }
          let rem = share - used;
          if (rem > 0) {
            const room = Math.max(0, b.temp - MIN_TEMP);
            const cooled = Math.min(room, rem * coolRate);
            b.temp -= cooled;
            used += cooled / coolRate;
            rem = share - used;
          }
          if (rem > 0) {
            const fRoom = Math.max(0, 100 - b.frost);
            const fAdd = Math.min(fRoom, rem * 1.4);
            b.frost += fAdd;
            used += fAdd / 1.4;
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(b);
          }
        });
        break;
      }

      case 'electricity': {
        targets.forEach(({ b }, i) => {
          const share = shares[i]!;
          if (!b.alive || share <= 0) return;
          const cond = 1 + b.wet * 0.015 + (b.mat === 'metal' ? 0.6 : 0);
          let used = 0;
          const cRoom = Math.max(0, 100 - b.charge);
          const cAdd = Math.min(cRoom, share * 0.9);
          b.charge += cAdd;
          used += (cAdd / 0.9) * 0.35;
          const rem = Math.max(0, share - used);
          if (rem > 0 && b.alive) {
            const jSpent = this.damage(b, rem * DAMAGE_J_PER_UNIT * cond, 'electricity');
            used += Math.min(rem, jSpent / (DAMAGE_J_PER_UNIT * cond));
            if (!b.alive) destroyedIds.push(b.id);
          }
          if (b.alive && (b.mat === 'metal' || b.wet > 10 || b.charge >= 45)) {
            this.conductElectricity(b, share * 0.6, reactions);
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(b);
          }
        });
        break;
      }

      case 'acid': {
        targets.forEach(({ b }, i) => {
          const share = shares[i]!;
          if (!b.alive || share <= 0) return;
          let used = 0;
          const room = Math.max(0, 100 - b.acidCoat);
          const coat = Math.min(room, share * 1.1);
          b.acidCoat += coat;
          used += (coat / 1.1) * 0.35;
          this.syncFieldAndBarrierState();
          const rem = Math.max(0, share - used);
          const matMult = b.mat === 'metal' || b.mat === 'stone' ? 1.3 : 1.0;
          if (rem > 0 && b.alive) {
            const jSpent = this.damage(b, rem * DAMAGE_J_PER_UNIT * matMult, 'acid');
            used += Math.min(rem, jSpent / (DAMAGE_J_PER_UNIT * matMult));
            if (!b.alive) destroyedIds.push(b.id);
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(b);
          }
        });
        break;
      }

      case 'oil': {
        targets.forEach(({ b }, i) => {
          const share = shares[i]!;
          if (!b.alive || share <= 0) return;
          const room = Math.max(0, 100 - b.oiled);
          const add = Math.min(room, share * 1.5);
          b.oiled += add;
          const used = add / 1.5;
          if (b.oiled > 5 && (b.temp >= 95 || b.burning > 5)) {
            b.burning = clamp(b.burning + 30 + b.oiled * 0.5, 0, 100);
            b.oiled = 0;
            this.reactionsCount++;
            reactions.push(`oil_ignition:${b.id}`);
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(b);
          }
        });
        break;
      }

      case 'water':
      case 'liquid': {
        targets.forEach(({ b }, i) => {
          const share = shares[i]!;
          if (!b.alive || share <= 0) return;
          let used = 0;
          if (b.burning > 0) {
            const q = Math.min(b.burning, share * 2.5);
            b.burning -= q;
            used += q / 2.5;
          }
          let rem = share - used;
          if (rem > 0 && b.temp > AMBIENT_TEMP) {
            const cool = Math.min(b.temp - AMBIENT_TEMP, rem * 3);
            b.temp -= cool;
            used += cool / 3;
            rem = share - used;
          }
          if (rem > 0) {
            const room = Math.max(0, 100 - b.wet);
            const add = Math.min(room, rem * 1.6);
            b.wet += add;
            used += add / 1.6;
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(b);
          }
        });
        break;
      }

      case 'cohesion':
      case 'healing':
      case 'vitality': {
        if (measure === 'cohesion' && sign < 0) {
          targets.forEach(({ b }, i) => {
            const share = shares[i]!;
            const jSpent = this.damage(b, share * DAMAGE_J_PER_UNIT, 'cohesion');
            if (jSpent > 0) {
              absorbed += jSpent / DAMAGE_J_PER_UNIT;
              hits.push(b);
              if (!b.alive) destroyedIds.push(b.id);
            }
          });
        } else {
          // Honest repair strictly bounded by missing integrity.
          targets.forEach(({ b }, i) => {
            const share = shares[i]!;
            if (!b.alive || share <= 0) return;
            const roomJ = Math.max(0, b.maxIntegrity - b.integrity);
            const mendJ = Math.min(roomJ, share * DAMAGE_J_PER_UNIT);
            b.integrity += mendJ;
            if (mendJ > 0) {
              absorbed += mendJ / DAMAGE_J_PER_UNIT;
              hits.push(b);
            }
          });
        }
        break;
      }

      case 'damage':
      case 'pierce':
      case 'slash':
      case 'blunt':
      case 'radiance':
      case 'poison': {
        targets.forEach(({ b }, i) => {
          const share = shares[i]!;
          if (!b.alive || share <= 0) return;
          if (measure === 'radiance' && b.cloaked) this.manualCloak.delete(b.id);
          const jSpent = this.damage(b, share * DAMAGE_J_PER_UNIT, measure);
          if (jSpent > 0) {
            absorbed += jSpent / DAMAGE_J_PER_UNIT;
            hits.push(b);
            if (!b.alive) destroyedIds.push(b.id);
          }
        });
        break;
      }

      default:
        return { absorbed: 0, hits: [], reactions, brokenBarriers, destroyedIds };
    }

    this.syncFieldAndBarrierState();
    return {
      absorbed: clamp(absorbed, 0, amount),
      hits,
      reactions,
      brokenBarriers,
      destroyedIds,
    };
  }

  transmute(
    center: Vec3,
    radius: number,
    targetMat: RapierMaterial,
    amount: number,
  ): { absorbed: number; hits: Body[] } {
    if (this.disposed || !(amount > 0)) return { absorbed: 0, hits: [] };
    const candidates = this.live().filter(
      (b) => b.mat !== targetMat && dist(center, this.pos(b)) <= radius + b.size,
    );
    if (candidates.length === 0) return { absorbed: 0, hits: [] };
    const cost = 18;
    const n = Math.min(candidates.length, Math.max(1, Math.floor(amount / cost)));
    let absorbed = 0;
    const hits: Body[] = [];
    for (let i = 0; i < n; i++) {
      const b = candidates[i]!;
      const ratio = clamp(b.integrity / Math.max(1, b.maxIntegrity), 0.1, 1);
      b.mat = targetMat;
      const vol = b.shape === 'box' ? (2 * b.size) ** 3 : (4 / 3) * Math.PI * b.size ** 3 * 2;
      b.maxIntegrity = INTEGRITY_PER_M3 * vol * MAT_INTEGRITY_MULT[targetMat];
      b.integrity = b.maxIntegrity * ratio;
      if (targetMat === 'ice') {
        b.temp = Math.min(b.temp, -15);
        b.frost = Math.max(b.frost, 40);
      }
      absorbed += Math.min(cost, amount - absorbed);
      hits.push(b);
    }
    return { absorbed: clamp(absorbed, 0, amount), hits };
  }

  excavate(
    center: Vec3,
    radius: number,
    amount: number,
  ): { absorbed: number; destroyedIds: number[]; brokenBarriers: number[] } {
    const res = this.applyMeasure('damage', amount, center, radius);
    return { absorbed: res.absorbed, destroyedIds: res.destroyedIds, brokenBarriers: res.brokenBarriers };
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
    cleansedIds: number[];
  } {
    const removedFields: number[] = [];
    const removedBarriers: number[] = [];
    const removedTethers: number[] = [];
    const cleansedIds: number[] = [];
    if (this.disposed || !(amount > 0)) {
      return { absorbed: 0, removedFields, removedBarriers, removedTethers, cleansedIds };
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
      const a = this.bodyById(t.aId);
      if (a && dist(center, this.pos(a)) <= radius + a.size) {
        this.tethers.delete(id);
        removedTethers.push(id);
        const spent = Math.min(rem, 12);
        rem -= spent;
        absorbed += spent;
      }
    }
    for (const b of this.live()) {
      if (rem <= 0) break;
      if (dist(center, this.pos(b)) > radius + b.size) continue;
      const dirt = b.burning + b.frost + b.oiled + b.charge + b.acidCoat + b.imbuePower;
      if (dirt <= 0) continue;
      const ratio = clamp((rem * 3) / dirt, 0, 1);
      const cleared = dirt * ratio;
      b.burning *= 1 - ratio;
      b.frost *= 1 - ratio;
      b.oiled *= 1 - ratio;
      b.charge *= 1 - ratio;
      b.acidCoat *= 1 - ratio;
      b.imbuePower *= 1 - ratio;
      if (b.imbuePower < 1) b.imbued = null;
      const spent = Math.min(rem, cleared / 3);
      rem -= spent;
      absorbed += spent;
      cleansedIds.push(b.id);
    }
    this.syncFieldAndBarrierState();
    return { absorbed: clamp(absorbed, 0, amount), removedFields, removedBarriers, removedTethers, cleansedIds };
  }

  imbue(
    center: Vec3,
    radius: number,
    measure: string,
    amount: number,
  ): { absorbed: number; hits: Body[] } {
    if (this.disposed || !(amount > 0)) return { absorbed: 0, hits: [] };
    const targets = this.live().filter((b) => dist(center, this.pos(b)) <= radius + b.size);
    if (targets.length === 0) return { absorbed: 0, hits: [] };
    const share = amount / targets.length;
    let absorbed = 0;
    const hits: Body[] = [];
    for (const b of targets) {
      const base = b.imbued === measure ? b.imbuePower : 0;
      const room = Math.max(0, 100 - base);
      const gain = Math.min(room, share * 2);
      if (gain <= 0) continue;
      b.imbued = measure;
      b.imbuePower = clamp(base + gain, 0, 100);
      absorbed += gain / 2;
      hits.push(b);
    }
    return { absorbed: clamp(absorbed, 0, amount), hits };
  }

  catalyze(
    center: Vec3,
    radius: number,
    amount: number,
  ): { absorbed: number; reactions: string[]; hits: Body[]; destroyedIds: number[] } {
    const reactions: string[] = [];
    const hits: Body[] = [];
    const destroyedIds: number[] = [];
    if (this.disposed || !(amount > 0)) return { absorbed: 0, reactions, hits, destroyedIds };
    let rem = amount;
    let absorbed = 0;
    for (const b of [...this.live()]) {
      if (rem <= 0 || !b.alive) break;
      const p = this.pos(b);
      if (dist(center, p) > radius + b.size) continue;
      let reacted = false;
      if (b.oiled > 5 && (b.temp > 30 || b.burning > 0 || b.imbued === 'heat')) {
        b.burning = clamp(b.burning + 35 + b.oiled * 0.6, 0, 100);
        b.temp = clamp(b.temp + 120, MIN_TEMP, MAX_TEMP);
        b.oiled = 0;
        this.reactionsCount++;
        reactions.push(`oil_ignition:${b.id}`);
        reacted = true;
      }
      if (b.alive && b.mat === 'explosive' && (b.temp > 50 || b.charge > 20 || b.burning > 0)) {
        const sz = b.size;
        this.remove(b);
        this.detonateAt(p, sz);
        destroyedIds.push(b.id);
        reactions.push(`explosive_detonation:${b.id}`);
        reacted = true;
      }
      if (b.alive && (b.charge > 15 || b.imbued === 'electricity') && (b.mat === 'metal' || b.wet > 5)) {
        this.conductElectricity(b, Math.min(rem, 25), reactions);
        reacted = true;
      }
      if (b.alive && b.mat === 'ice' && b.temp > -5) {
        b.temp += 30;
        this.damage(b, 900, 'heat');
        this.reactionsCount++;
        reactions.push(`ice_melt:${b.id}`);
        if (!b.alive) destroyedIds.push(b.id);
        reacted = true;
      }
      if (reacted) {
        const spent = Math.min(rem, 20);
        rem -= spent;
        absorbed += spent;
        hits.push(b);
      }
    }
    return { absorbed: clamp(absorbed, 0, amount), reactions, hits, destroyedIds };
  }

  teleportBody(
    bodyIdOrCenter: number | Vec3,
    destination: Vec3,
    radius = 2.0,
  ): { moved: boolean; body?: Body; from?: Vec3; to?: Vec3; reason?: string } {
    if (this.disposed) return { moved: false, reason: 'disposed' };
    const b =
      typeof bodyIdOrCenter === 'number'
        ? this.bodyById(bodyIdOrCenter)
        : this.live()
            .filter((x) => !x.cloaked && dist(bodyIdOrCenter, this.pos(x)) <= radius + x.size)
            .sort((a, c) => dist(bodyIdOrCenter, this.pos(a)) - dist(bodyIdOrCenter, this.pos(c)))[0];
    if (!b) return { moved: false, reason: 'not_found' };
    if (b.anchored) return { moved: false, body: b, reason: 'anchored' };
    const from = this.pos(b);
    const to: Vec3 = [destination[0], destination[1], Math.max(b.size + 0.05, destination[2])];
    b.rb.setTranslation({ x: to[0], y: to[1], z: to[2] }, true);
    b.lastPos = [...to];
    this.stale = true;
    this.syncFieldAndBarrierState();
    return { moved: true, body: b, from, to };
  }

  swapBodies(idA: number, idB: number): { swapped: boolean; a?: Body; b?: Body; reason?: string } {
    if (this.disposed) return { swapped: false, reason: 'disposed' };
    const a = this.bodyById(idA);
    const b = this.bodyById(idB);
    if (!a || !b || a.id === b.id) return { swapped: false, reason: 'not_found' };
    if (a.anchored || b.anchored) return { swapped: false, a, b, reason: 'anchored' };
    const pa = this.pos(a);
    const pb = this.pos(b);
    const newA: Vec3 = [pb[0], pb[1], Math.max(a.size + 0.05, pb[2])];
    const newB: Vec3 = [pa[0], pa[1], Math.max(b.size + 0.05, pa[2])];
    a.rb.setTranslation({ x: newA[0], y: newA[1], z: newA[2] }, true);
    b.rb.setTranslation({ x: newB[0], y: newB[1], z: newB[2] }, true);
    a.lastPos = [...newA];
    b.lastPos = [...newB];
    this.stale = true;
    this.syncFieldAndBarrierState();
    return { swapped: true, a, b };
  }

  raycast(
    origin: Vec3,
    dirIn: Vec3,
    maxDist: number,
    opts?: { ignoreIds?: readonly number[]; includeCloaked?: boolean },
  ): RapierRaycastHit | null {
    if (this.disposed || !(maxDist > 0)) return null;
    const dir = norm(dirIn);
    let best: RapierRaycastHit | null = null;

    // Test active 3D barriers first.
    for (const bar of this.barriers.values()) {
      if (!bar.alive || bar.hp <= 0) continue;
      const oc = sub(origin, bar.center);
      const b = dot(oc, dir);
      const c = dot(oc, oc) - bar.radius * bar.radius;
      const disc = b * b - c;
      if (disc < 0) continue;
      const t = -b - Math.sqrt(disc);
      if (t >= 0 && t <= maxDist && (!best || t < best.t)) {
        const pt: Vec3 = [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t];
        best = { kind: 'barrier', t, point: pt, normal: norm(sub(pt, bar.center), [0, 0, 1]), id: bar.channelId };
      }
    }

    // Use Rapier's own raycast for rigid bodies and ground plane.
    this.syncQueries();
    const ignore = opts?.ignoreIds ?? [];
    const ray = new RAPIER.Ray(
      { x: origin[0], y: origin[1], z: origin[2] },
      { x: dir[0], y: dir[1], z: dir[2] },
    );
    const hit = this.engine.castRayAndGetNormal(
      ray,
      maxDist,
      true,
      undefined,
      undefined,
      undefined,
      undefined,
      (collider) => {
        if (this.isProjectile(collider)) return false;
        const body = this.bodyOf(collider);
        if (!body) return true; // ground
        if (ignore.includes(body.id)) return false;
        if (body.cloaked && !opts?.includeCloaked) return false;
        return true;
      },
    );
    if (hit && (!best || hit.timeOfImpact < best.t)) {
      const t = hit.timeOfImpact;
      const body = this.bodyOf(hit.collider);
      best = {
        kind: body ? 'body' : 'ground',
        t,
        point: [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t],
        normal: [hit.normal.x, hit.normal.y, hit.normal.z],
        ...(body ? { id: body.id } : {}),
      };
    }
    return best;
  }

  querySubstance(center: Vec3, radius: number, substance: string): RapierSubstanceQuery {
    const hits: Body[] = [];
    let intensity = 0;
    for (const b of this.live()) {
      if (b.cloaked) continue;
      if (dist(center, this.pos(b)) > radius + b.size) continue;
      let val = 0;
      switch (substance) {
        case 'wood':
        case 'stone':
        case 'metal':
        case 'ice':
        case 'explosive':
          val = b.mat === substance ? b.rb.mass() : 0;
          break;
        case 'heat':
        case 'fire':
          val = Math.max(0, b.temp - AMBIENT_TEMP) + b.burning;
          break;
        case 'frost':
          val = b.frost + Math.max(0, -b.temp);
          break;
        case 'water':
        case 'liquid':
        case 'wet':
          val = b.wet;
          break;
        case 'oil':
        case 'oiled':
          val = b.oiled;
          break;
        case 'electricity':
        case 'charge':
          val = b.charge;
          break;
        case 'acid':
          val = b.acidCoat;
          break;
        case 'kinetic': {
          const v = this.vel(b);
          val = 0.5 * b.rb.mass() * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2);
          break;
        }
        case 'damaged':
          val = Math.max(0, b.maxIntegrity - b.integrity);
          break;
        default:
          val = b.imbued === substance ? b.imbuePower : 1;
          break;
      }
      if (val > 0) {
        intensity += val;
        hits.push(b);
      }
    }
    return { count: hits.length, intensity, hits };
  }

  // ---- Projectiles (native Rapier carriers) -------------------------------------------

  launch(
    pos: Vec3,
    vel: Vec3,
    radius: number,
    gravityScale: number,
    restitution: number,
    damping: number,
  ): Projectile {
    const rb = this.engine.createRigidBody(
      RAPIER.RigidBodyDesc.dynamic()
        .setTranslation(pos[0], pos[1], pos[2])
        .setLinvel(vel[0], vel[1], vel[2])
        .setCcdEnabled(true)
        .setLinearDamping(damping)
        .setGravityScale(gravityScale),
    );
    const collider = this.engine.createCollider(
      RAPIER.ColliderDesc.ball(radius)
        .setDensity(200)
        .setFriction(0)
        .setRestitution(restitution)
        .setRestitutionCombineRule(RAPIER.CoefficientCombineRule.Max)
        .setCollisionGroups(PROJECTILE_GROUPS)
        .setActiveEvents(RAPIER.ActiveEvents.COLLISION_EVENTS),
      rb,
    );
    const p: Projectile = {
      id: this.nextId++,
      rb,
      collider,
      radius,
      baseGravity: gravityScale,
      prev: [...pos],
      contacts: [],
      struck: new Set(),
    };
    this.projectiles.set(p.id, p);
    this.byCollider.set(collider.handle, p);
    return p;
  }

  release(id: number): void {
    const p = this.projectiles.get(id);
    if (!p) return;
    this.byCollider.delete(p.collider.handle);
    this.projectiles.delete(id);
    if (!this.disposed) {
      this.engine.removeRigidBody(p.rb);
    }
  }

  // ---- Simulation Step ----------------------------------------------------------------

  step(dt: number): void {
    if (!(dt > 0) || this.disposed) return;
    this.syncFieldAndBarrierState();

    const zoneContains = (z: RapierZone, at: Vec3, pad: number): boolean =>
      z.locus ? pointInSpatialLocus(at, z.locus, 3, pad).inside : dist(z.center, at) <= z.radius + pad;

    const scaleAt = (at: Vec3, pad = 0): number => {
      let f = this.zones.reduce((acc, z) => (zoneContains(z, at, pad) ? acc * z.factor : acc), 1);
      for (const fld of this.fields.values()) {
        if (fld.kind === 'levitate' && this.fieldContains(fld, at, pad) >= 0) {
          f -= fld.strength;
        }
      }
      return f;
    };

    // 1. Apply 3D damped Hooke spring tethers via Rapier impulses.
    for (const tether of this.tethers.values()) {
      const a = this.bodyById(tether.aId);
      if (!a) continue;
      const b = tether.bId !== undefined ? this.bodyById(tether.bId) : undefined;
      const posA = this.pos(a);
      const posB: Vec3 | undefined = b ? this.pos(b) : tether.anchor;
      if (!posB) continue;
      const velA = this.vel(a);
      const velB: Vec3 = b ? this.vel(b) : [0, 0, 0];
      const delta = sub(posB, posA);
      const d = len(delta);
      if (d < 1e-6) continue;
      const u = norm(delta);
      const stretch = d - tether.restLength;
      const relVel = dot(sub(velB, velA), u);
      const fMag = clamp(tether.stiffness * stretch + tether.damping * relVel, -tether.maxForce, tether.maxForce);
      const impulse = fMag * dt;
      if (!a.anchored) {
        a.rb.applyImpulse({ x: u[0] * impulse, y: u[1] * impulse, z: u[2] * impulse }, true);
      }
      if (b && !b.anchored) {
        b.rb.applyImpulse({ x: -u[0] * impulse, y: -u[1] * impulse, z: -u[2] * impulse }, true);
      }
    }

    // 2. Apply 3D fields & gravity scales to rigid bodies.
    for (const b of this.live()) {
      const p = this.pos(b);
      if (b.anchored) {
        if (b.rb.gravityScale() !== 0) b.rb.setGravityScale(0, true);
        b.rb.setLinvel({ x: 0, y: 0, z: 0 }, true);
        b.rb.setAngvel({ x: 0, y: 0, z: 0 }, true);
        const pin = this.anchorPins.get(b.id);
        if (pin) b.rb.setTranslation({ x: pin[0], y: pin[1], z: pin[2] }, true);
        continue;
      }

      const gs = scaleAt(p, b.size);
      if (b.rb.gravityScale() !== gs) b.rb.setGravityScale(gs, true);

      const mass = Math.max(0.1, b.rb.mass());
      let dampRate = 0;
      for (const fld of this.fields.values()) {
        const d = this.fieldContains(fld, p, b.size);
        if (d < 0) continue;
        const falloff = Math.max(0.15, 1 - d / Math.max(fld.radius + b.size, 1e-6));
        switch (fld.kind) {
          case 'attract': {
            const u = norm(sub(fld.center, p), [0, 0, 0]);
            const imp = mass * fld.strength * 14 * falloff * dt;
            b.rb.applyImpulse({ x: u[0] * imp, y: u[1] * imp, z: u[2] * imp }, true);
            break;
          }
          case 'repel': {
            const u = norm(sub(p, fld.center), [0, 0, 1]);
            const imp = mass * fld.strength * 14 * falloff * dt;
            b.rb.applyImpulse({ x: u[0] * imp, y: u[1] * imp, z: u[2] * imp }, true);
            break;
          }
          case 'vortex': {
            const axis = norm(fld.axis ?? [0, 0, 1], [0, 0, 1]);
            const radial = sub(p, fld.center);
            const tang = norm(
              [
                axis[1] * radial[2] - axis[2] * radial[1],
                axis[2] * radial[0] - axis[0] * radial[2],
                axis[0] * radial[1] - axis[1] * radial[0],
              ],
              [0, 1, 0],
            );
            const inward = norm(sub(fld.center, p), [0, 0, 0]);
            const imp = mass * fld.strength * 12 * falloff * dt;
            b.rb.applyImpulse(
              {
                x: (tang[0] + inward[0] * 0.3) * imp,
                y: (tang[1] + inward[1] * 0.3) * imp,
                z: (tang[2] + inward[2] * 0.3) * imp,
              },
              true,
            );
            break;
          }
          case 'accelerate': {
            const v = this.vel(b);
            const dir = fld.forward ? norm(fld.forward) : norm(v, [1, 0, 0]);
            const imp = mass * fld.strength * 10 * falloff * dt;
            b.rb.applyImpulse({ x: dir[0] * imp, y: dir[1] * imp, z: dir[2] * imp }, true);
            break;
          }
          case 'damp':
            dampRate += Math.max(0, fld.strength) * 2.5;
            break;
          default:
            break;
        }
      }
      if (dampRate > 0) {
        const v = b.rb.linvel();
        const factor = Math.exp(-dampRate * dt);
        b.rb.setLinvel({ x: v.x * factor, y: v.y * factor, z: v.z * factor }, true);
      }
    }

    for (const p of this.projectiles.values()) {
      const t = p.rb.translation();
      p.prev = [t.x, t.y, t.z];
      const f = p.baseGravity * scaleAt(p.prev, p.radius);
      if (p.rb.gravityScale() !== f) p.rb.setGravityScale(f, true);
    }

    this.lastDt = dt;
    this.engine.timestep = dt;
    this.engine.step(this.events);
    this.stale = false;

    // Ground contacts from Rapier collision events.
    this.events.drainCollisionEvents((h1, h2, started) => {
      if (!started) return;
      const p = this.byCollider.get(h1) ?? this.byCollider.get(h2);
      if (!p) return;
      const t = p.rb.translation();
      p.contacts.push({
        point: [t.x, t.y, t.z - p.radius],
        normal: [0, 0, 1],
        t: 1,
        kind: 'surface',
      });
    });

    // Sweep projectile motion against active 3D barriers and rigid bodies.
    this.syncQueries();
    for (const p of this.projectiles.values()) {
      const t = p.rb.translation();
      const to: Vec3 = [t.x, t.y, t.z];

      // Barrier interception for projectiles.
      let blockedByBarrier = false;
      for (const bar of [...this.barriers.values()]) {
        if (!bar.alive || bar.hp <= 0) continue;
        if (dist(to, bar.center) <= bar.radius + p.radius) {
          const lv = p.rb.linvel();
          const speed = Math.hypot(lv.x, lv.y, lv.z);
          const impactDmg = Math.max(5, 0.5 * p.rb.mass() * speed * speed / DAMAGE_J_PER_UNIT);
          this.interceptBarriers(to, impactDmg, 'kinetic');
          const normal = norm(sub(to, bar.center), [0, 0, 1]);
          p.contacts.push({ point: [...to], normal, t: 1, kind: 'surface' });
          blockedByBarrier = true;
          break;
        }
      }
      if (blockedByBarrier) continue;

      const d = { x: to[0] - p.prev[0], y: to[1] - p.prev[1], z: to[2] - p.prev[2] };
      if (Math.hypot(d.x, d.y, d.z) > 1e-9) {
        const hit = this.engine.castShape(
          { x: p.prev[0], y: p.prev[1], z: p.prev[2] },
          IDENTITY,
          d,
          new RAPIER.Ball(p.radius),
          0,
          1,
          true,
          undefined,
          undefined,
          undefined,
          p.rb,
          (c) => {
            const b = this.bodyOf(c);
            return b !== undefined && !p.struck.has(b.id);
          },
        );
        const b = hit ? this.bodyOf(hit.collider) : undefined;
        if (hit && b) {
          p.struck.add(b.id);
          p.contacts.push({
            point: [hit.witness1.x, hit.witness1.y, hit.witness1.z],
            normal: [hit.normal1.x, hit.normal1.y, hit.normal1.z],
            t: hit.time_of_impact,
            kind: 'body',
            id: b.id,
          });
        }
      }
    }

    // 3. Thermodynamics & ongoing elemental reactions on bodies.
    for (const b of [...this.live()]) {
      if (!b.alive) continue;
      if (b.burning > 0) {
        this.damage(b, b.burning * 14 * dt, 'heat');
        if (!b.alive) continue;
        b.temp = clamp(b.temp + b.burning * 0.9 * dt, MIN_TEMP, MAX_TEMP);
        b.burning *= Math.exp(-(b.wet > 5 ? 1.5 : 0.25) * dt);
        if (b.burning < 0.2) b.burning = 0;
      }
      if (b.acidCoat > 0) {
        this.damage(b, b.acidCoat * 9 * dt, 'acid');
        if (!b.alive) continue;
        b.acidCoat *= Math.exp(-0.18 * dt);
        if (b.acidCoat < 0.2) b.acidCoat = 0;
      }
      if (b.mat === 'ice' && b.temp > 2) {
        this.damage(b, (b.temp - 2) * 18 * dt, 'heat');
        if (!b.alive) continue;
        b.wet = clamp(b.wet + (b.temp - 2) * 0.3 * dt, 0, 100);
      }
      if (b.mat === 'explosive' && b.temp >= 140) {
        const bp = this.pos(b);
        const sz = b.size;
        this.remove(b);
        this.detonateAt(bp, sz);
        continue;
      }
      const targetTemp = b.mat === 'ice' && b.temp <= 0 ? -15 : AMBIENT_TEMP;
      b.temp += (targetTemp - b.temp) * (1 - Math.exp(-0.08 * dt));
      b.frost *= Math.exp(-0.12 * dt);
      b.wet *= Math.exp(-0.08 * dt);
      b.charge *= Math.exp(-0.35 * dt);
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

  /** Rapier scene queries see new or removed colliders only after a step. */
  syncQueries(): void {
    if (!this.stale || this.disposed) return;
    this.engine.timestep = 0;
    this.engine.step();
    this.stale = false;
  }

  addZone(regionOrLocus: SpatialLocusData | { center: Vec3; radius: number }, factor: number): number {
    const id = this.nextId++;
    if ('kind' in regionOrLocus) {
      this.zones.push({
        id,
        center: [...regionOrLocus.pos],
        radius: locusEffectiveRadius(regionOrLocus),
        locus: regionOrLocus,
        factor,
      });
    } else {
      this.zones.push({
        id,
        center: [...regionOrLocus.center],
        radius: Math.max(0.1, regionOrLocus.radius),
        factor,
      });
    }
    return id;
  }

  moveZone(id: number, center: Vec3): void {
    const z = this.zones.find((x) => x.id === id);
    if (!z) return;
    z.center = [...center];
    if (z.locus) z.locus = { ...z.locus, pos: [...center] };
  }

  removeZone(id: number): void {
    this.zones = this.zones.filter((z) => z.id !== id);
  }

  metrics(): Record<string, number> {
    const live = this.live();
    return {
      liveBodies: live.length,
      shattered: this.shattered,
      crumbled: this.crumbled,
      detonations: this.detonations,
      reactions: this.reactionsCount,
      totalIntegrity: live.reduce((s, b) => s + b.integrity, 0),
      meanTemp: live.length > 0 ? live.reduce((s, b) => s + b.temp, 0) / live.length : AMBIENT_TEMP,
      totalKinetic: live.reduce((s, b) => {
        const v = this.vel(b);
        return s + 0.5 * b.rb.mass() * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2);
      }, 0),
      activeFields: this.fields.size,
      activeBarriers: this.barriers.size,
      activeTethers: this.tethers.size,
      brokenBarriersTotal: this.brokenBarriersTotal,
    };
  }

  /** Release the engine's WASM memory (idempotent). */
  dispose(): void {
    if (this.disposed) return;
    this.disposed = true;
    for (const b of this.bodies) {
      b.alive = false;
    }
    this.bodies.length = 0;
    this.bodyByCollider.clear();
    this.byCollider.clear();
    this.projectiles.clear();
    this.fields.clear();
    this.barriers.clear();
    this.tethers.clear();
    this.anchorPins.clear();
    this.reactionLog.length = 0;
    this.events.free();
    this.engine.free();
  }
}
