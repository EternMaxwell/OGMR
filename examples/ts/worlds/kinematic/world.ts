/**
 * 3D Kinematic Micro-G Orbital & Vector-Field Laboratory (`worlds/kinematic/world.ts`).
 *
 * Models 3D suspended point masses in a micro-gravity containment shell with material
 * identity, honest thermodynamics, elemental coats, real 3D force/status fields,
 * intercepting 3D barriers (with broken-barrier reporting), 3D damped Hooke spring
 * tethers, reaction popup logs, and honest measure absorption (no fake kinetic pushes
 * for heat, frost, acid, oil, or water).
 * z is up; canonical coordinates are SI metres.
 */
import type { SpatialLocusData } from '../../kits/locus.ts';
import { pointInSpatialLocus } from '../../kits/physical-shapes.ts';
import { distribute, falloffWeight, makeSpatialFrame } from '../../kits/spatial.ts';
import { clamp } from '../../kits/util.ts';
import { dist, dot, len, norm, sub, type Vec3 } from '../../kits/vec.ts';

export type KinMaterial = 'stone' | 'metal' | 'ice' | 'wood' | 'explosive';

export type KinFieldKind =
  | 'attract'
  | 'repel'
  | 'vortex'
  | 'levitate'
  | 'accelerate'
  | 'damp'
  | 'weaken'
  | 'anchor'
  | 'cloak';

export interface KinPoint {
  id: number;
  name: string;
  pos: [number, number, number];
  vel: [number, number, number];
  mass: number;
  /** Backwards-compatible alias synchronized with `mass`. */
  m: number;
  r: number;
  mat: KinMaterial;
  hp: number;
  maxHp: number;
  alive: boolean;
  /** Temperature in degrees Celsius (ambient = 20, ice starts at -15). */
  temp: number;
  frost: number;
  wet: number;
  oiled: number;
  charge: number;
  acidCoat: number;
  poison: number;
  blood: number;
  burning: number;
  /** Effective damage amplification from acidCoat and active `weaken` fields. */
  vulnerability: number;
  anchored: boolean;
  cloaked: boolean;
  /** Aggregate active barrier HP currently shielding this point. */
  barrierHp: number;
  imbued: string | null;
  imbuePower: number;
}

/** Backwards-compatible alias for `KinPoint`. */
export type Point = KinPoint;

export interface KinPointOptions {
  name?: string;
  mass?: number;
  r?: number;
  mat?: KinMaterial;
  hp?: number;
  temp?: number;
  vel?: Vec3;
}

export interface KinReactionLogEntry {
  pos: Vec3;
  text: string;
  color: string;
  ttl: number;
}

export interface KinField {
  channelId: number;
  kind: KinFieldKind;
  center: [number, number, number];
  radius: number;
  strength: number;
  forward?: [number, number, number];
  axis?: [number, number, number];
  locus?: SpatialLocusData;
}

export interface KinFieldSpec {
  kind: KinFieldKind;
  center: Vec3;
  radius: number;
  strength?: number;
  forward?: Vec3;
  axis?: Vec3;
  locus?: SpatialLocusData;
}

export interface KinBarrier {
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

export interface KinBarrierSpec {
  center: Vec3;
  radius: number;
  hp: number;
  measure?: string;
  ownerId?: number;
  locus?: SpatialLocusData;
}

export interface KinTether {
  channelId: number;
  aId: number;
  bId?: number;
  anchor?: [number, number, number];
  restLength: number;
  stiffness: number;
  damping: number;
  maxForce: number;
}

export interface KinTetherSpec {
  aId: number;
  bId?: number;
  anchor?: Vec3;
  restLength?: number;
  stiffness?: number;
  damping?: number;
  maxForce?: number;
}

export interface KinApplyOptions {
  dir?: Vec3;
  locus?: SpatialLocusData;
  falloff?: number;
  targetId?: number;
  sign?: number;
}

export interface KinApplyResult {
  absorbed: number;
  hits: KinPoint[];
  reactions: string[];
  brokenBarriers: number[];
  destroyedIds: number[];
}

export interface KinRaycastHit {
  kind: 'point' | 'barrier' | 'ground';
  t: number;
  point: Vec3;
  normal: Vec3;
  id?: number;
}

export interface KinSubstanceQuery {
  count: number;
  intensity: number;
  hits: KinPoint[];
}

const AMBIENT_TEMP = 20;
const MIN_TEMP = -120;
const MAX_TEMP = 1200;
const MAX_SPEED = 45;
const MAX_POINTS = 96;
const MAX_REACTION_LOG = 48;
const KINETIC_J_PER_UNIT = 32;
const SPAWN_COST = 8;
const ORBITAL_G = 0.048;
const ORBITAL_CORE_MASS_THRESHOLD = 180;
const SHELL_MIN_X = -2;
const SHELL_MAX_X = 22;
const SHELL_MIN_Y = -6;
const SHELL_MAX_Y = 6;
const SHELL_MIN_Z = 0.5;
const SHELL_MAX_Z = 8.5;
const SHELL_SOFT_MARGIN = 0.75;

const MAT_BASE_HP: Record<KinMaterial, number> = {
  stone: 160,
  metal: 220,
  ice: 85,
  wood: 110,
  explosive: 70,
};

const MAT_DEFAULT_MASS: Record<KinMaterial, number> = {
  stone: 55,
  metal: 80,
  ice: 35,
  wood: 28,
  explosive: 32,
};

const MAT_DEFAULT_TEMP: Record<KinMaterial, number> = {
  stone: AMBIENT_TEMP,
  metal: AMBIENT_TEMP,
  ice: -15,
  wood: AMBIENT_TEMP,
  explosive: AMBIENT_TEMP,
};

function matFromMeasure(measure: string): KinMaterial | null {
  switch (measure) {
    case 'stone':
    case 'solid':
    case 'granular':
      return 'stone';
    case 'metal':
      return 'metal';
    case 'ice':
      return 'ice';
    case 'wood':
      return 'wood';
    case 'explosive':
    case 'gunpowder':
      return 'explosive';
    default:
      return null;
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

export class KinematicWorld {
  readonly g = 0.4;
  readonly points: KinPoint[] = [];
  readonly fields = new Map<number, KinField>();
  readonly barriers = new Map<number, KinBarrier>();
  readonly tethers = new Map<number, KinTether>();
  readonly brokenBarriers: number[] = [];
  readonly reactionLog: KinReactionLogEntry[] = [];
  t = 0;
  reactionsCount = 0;
  detonations = 0;
  brokenBarriersTotal = 0;

  /** Gravity scale hook (combined with active `levitate` fields). */
  gravityAt: (p: KinPoint) => number = (p) => (p.name === 'orbital_core' ? 0 : 0.25);

  private nextId = 1;
  private readonly manualAnchor = new Set<number>();
  private readonly manualCloak = new Set<number>();

  constructor(stage = true) {
    if (stage) {
      this.stageOrbitalLab();
    }
  }

  /** Stages a 3D suspended orbital array with a heavy metal core and 9 tilted multi-material satellites. */
  stageOrbitalLab(): void {
    this.points.length = 0;
    this.fields.clear();
    this.barriers.clear();
    this.tethers.clear();
    this.brokenBarriers.length = 0;
    this.reactionLog.length = 0;
    this.manualAnchor.clear();
    this.manualCloak.clear();
    this.nextId = 1;

    const corePos: Vec3 = [11, 0, 4.0];
    const coreMass = 220;
    this.add(corePos, {
      name: 'orbital_core',
      mass: coreMass,
      r: 0.56,
      mat: 'metal',
      hp: 360,
    });

    const gm = ORBITAL_G * coreMass;

    // Helper to place a satellite on a 3D tilted circular orbital ring around corePos.
    const addOrbiter = (
      name: string,
      mat: KinMaterial,
      radius: number,
      theta: number,
      tiltX: number,
      tiltY: number,
      r = 0.34,
      sense = 1,
    ): void => {
      const lx = Math.cos(theta) * radius;
      const ly = Math.sin(theta) * radius;
      const speed = Math.sqrt(gm / Math.max(0.8, radius)) * sense;
      const lvx = -Math.sin(theta) * speed;
      const lvy = Math.cos(theta) * speed;

      const rot = (x: number, y: number, z: number): Vec3 => {
        // Rotate around X by tiltX, then around Y by tiltY.
        const cy = Math.cos(tiltX);
        const sy = Math.sin(tiltX);
        const y1 = y * cy - z * sy;
        const z1 = y * sy + z * cy;
        const cx = Math.cos(tiltY);
        const sx = Math.sin(tiltY);
        const x2 = x * cx + z1 * sx;
        const z2 = -x * sx + z1 * cx;
        return [x2, y1, z2];
      };

      const off = rot(lx, ly, 0);
      const vel = rot(lvx, lvy, 0);
      this.add(
        [
          clamp(corePos[0] + off[0], SHELL_MIN_X + r, SHELL_MAX_X - r),
          clamp(corePos[1] + off[1], SHELL_MIN_Y + r, SHELL_MAX_Y - r),
          clamp(corePos[2] + off[2], SHELL_MIN_Z + r, SHELL_MAX_Z - r),
        ],
        { name, mat, r, vel },
      );
    };

    // Inner tilted ring (4 satellites, r = 2.6..2.8, tilted +36 deg in x-z)
    const innerTiltY = 0.62;
    const innerSpecs: ReadonlyArray<{ name: string; mat: KinMaterial; radius: number; theta: number; r: number }> = [
      { name: 'sat_metal_in', mat: 'metal', radius: 2.7, theta: 0.15, r: 0.36 },
      { name: 'sat_ice_in', mat: 'ice', radius: 2.75, theta: 0.15 + Math.PI * 0.5, r: 0.34 },
      { name: 'sat_explosive_in', mat: 'explosive', radius: 2.6, theta: 0.15 + Math.PI, r: 0.35 },
      { name: 'sat_wood_in', mat: 'wood', radius: 2.8, theta: 0.15 + Math.PI * 1.5, r: 0.33 },
    ];
    for (const s of innerSpecs) {
      addOrbiter(s.name, s.mat, s.radius, s.theta, 0.12, innerTiltY, s.r, 1);
    }

    // Outer counter-tilted ring (5 satellites, r = 3.7..4.3, tilted -40 deg in y-z)
    const outerTiltX = -0.7;
    const outerSpecs: ReadonlyArray<{ name: string; mat: KinMaterial; radius: number; theta: number; r: number }> = [
      { name: 'sat_stone_out', mat: 'stone', radius: 3.9, theta: 0.25, r: 0.38 },
      { name: 'sat_metal_out', mat: 'metal', radius: 4.15, theta: 0.25 + (Math.PI * 2) / 5, r: 0.37 },
      { name: 'sat_ice_out', mat: 'ice', radius: 3.85, theta: 0.25 + (Math.PI * 4) / 5, r: 0.34 },
      { name: 'sat_wood_out', mat: 'wood', radius: 4.25, theta: 0.25 + (Math.PI * 6) / 5, r: 0.34 },
      { name: 'sat_explosive_out', mat: 'explosive', radius: 3.75, theta: 0.25 + (Math.PI * 8) / 5, r: 0.35 },
    ];
    for (const s of outerSpecs) {
      addOrbiter(s.name, s.mat, s.radius, s.theta, outerTiltX, -0.22, s.r, -1);
    }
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

  add(pos: Vec3, massOrOpts: number | KinPointOptions = 50, r = 0.3, mat?: KinMaterial): KinPoint {
    const opts: KinPointOptions =
      typeof massOrOpts === 'object' && massOrOpts !== null
        ? massOrOpts
        : { mass: massOrOpts, r, ...(mat ? { mat } : {}) };
    const id = this.nextId++;
    const resolvedMat: KinMaterial = opts.mat ?? 'stone';
    const resolvedMass = Math.max(1, opts.mass ?? MAT_DEFAULT_MASS[resolvedMat]);
    const resolvedR = Math.max(0.08, opts.r ?? r ?? 0.3);
    const maxHp = Math.max(1, opts.hp ?? MAT_BASE_HP[resolvedMat]);
    const initTemp = opts.temp ?? MAT_DEFAULT_TEMP[resolvedMat];
    const initVel: [number, number, number] = opts.vel
      ? [opts.vel[0], opts.vel[1], opts.vel[2]]
      : [0, 0, 0];

    let massVal = resolvedMass;
    const p: KinPoint = {
      id,
      name: opts.name ?? `${resolvedMat}_${id}`,
      pos: [pos[0], pos[1], Math.max(resolvedR, pos[2])],
      vel: initVel,
      get mass(): number {
        return massVal;
      },
      set mass(v: number) {
        massVal = Math.max(0.5, v);
      },
      get m(): number {
        return massVal;
      },
      set m(v: number) {
        massVal = Math.max(0.5, v);
      },
      r: resolvedR,
      mat: resolvedMat,
      hp: maxHp,
      maxHp,
      alive: true,
      temp: initTemp,
      frost: resolvedMat === 'ice' ? 40 : 0,
      wet: 0,
      oiled: 0,
      charge: 0,
      acidCoat: 0,
      poison: 0,
      blood: 0,
      burning: 0,
      vulnerability: 0,
      anchored: false,
      cloaked: false,
      barrierHp: 0,
      imbued: null,
      imbuePower: 0,
    };
    this.points.push(p);
    this.syncFieldAndBarrierState();
    return p;
  }

  alive(): KinPoint[] {
    return this.points.filter((p) => p.alive && p.hp > 0);
  }

  pointById(id: number): KinPoint | undefined {
    const p = this.points.find((x) => x.id === id);
    return p && p.alive && p.hp > 0 ? p : undefined;
  }

  // ---- Reversible Fields, Barriers, Tethers -------------------------------------------

  setField(channelId: number, spec: KinFieldSpec): KinField {
    const f: KinField = {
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

  setBarrier(channelId: number, spec: KinBarrierSpec): KinBarrier {
    const maxHp = Math.max(1, spec.hp);
    const b: KinBarrier = {
      channelId,
      center: [spec.center[0], spec.center[1], spec.center[2]],
      radius: Math.max(0.2, spec.radius),
      hp: maxHp,
      maxHp,
      measure: spec.measure ?? 'solid',
      ...(spec.ownerId !== undefined ? { ownerId: spec.ownerId } : {}),
      ...(spec.locus ? { locus: { ...spec.locus, pos: [spec.center[0], spec.center[1], spec.center[2]] } } : {}),
      alive: true,
    };
    this.barriers.set(channelId, b);
    this.syncFieldAndBarrierState();
    return b;
  }

  moveBarrier(channelId: number, center: Vec3): void {
    const b = this.barriers.get(channelId);
    if (!b) return;
    b.center = [center[0], center[1], center[2]];
    if (b.locus) b.locus = { ...b.locus, pos: [center[0], center[1], center[2]] };
    this.syncFieldAndBarrierState();
  }

  removeBarrier(channelId: number): boolean {
    const removed = this.barriers.delete(channelId);
    if (removed) this.syncFieldAndBarrierState();
    return removed;
  }

  setTether(channelId: number, spec: KinTetherSpec): KinTether | null {
    const a = this.pointById(spec.aId);
    if (!a) return null;
    const b = spec.bId !== undefined ? this.pointById(spec.bId) : undefined;
    const targetPos: Vec3 | undefined = b ? b.pos : spec.anchor;
    if (!targetPos) return null;
    const restLength = Math.max(0.05, spec.restLength ?? dist(a.pos, targetPos));
    const tether: KinTether = {
      channelId,
      aId: spec.aId,
      ...(spec.bId !== undefined ? { bId: spec.bId } : {}),
      ...(spec.anchor ? { anchor: [spec.anchor[0], spec.anchor[1], spec.anchor[2]] as [number, number, number] } : {}),
      restLength,
      stiffness: Math.max(0.1, spec.stiffness ?? 80),
      damping: Math.max(0, spec.damping ?? 12),
      maxForce: Math.max(10, spec.maxForce ?? 2500),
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

  private fieldContains(f: KinField, pos: Vec3, pad: number): number {
    if (f.locus) {
      const c = pointInSpatialLocus(pos, f.locus, 3, pad);
      return c.inside ? c.dist : -1;
    }
    const d = dist(f.center, pos);
    return d <= f.radius + pad ? d : -1;
  }

  private barrierContains(b: KinBarrier, pos: Vec3, pad: number): boolean {
    if (b.locus && b.locus.shape && b.locus.shape.kind !== 'point') {
      return pointInSpatialLocus(pos, b.locus, 3, pad).inside;
    }
    return dist(b.center, pos) <= b.radius + pad;
  }

  private syncFieldAndBarrierState(): void {
    // Keep owner-bound barriers centered on their owners.
    for (const b of this.barriers.values()) {
      if (b.ownerId !== undefined) {
        const owner = this.pointById(b.ownerId);
        if (owner) {
          b.center = [owner.pos[0], owner.pos[1], owner.pos[2]];
          if (b.locus) b.locus = { ...b.locus, pos: [owner.pos[0], owner.pos[1], owner.pos[2]] };
        }
      }
    }
    for (const p of this.points) {
      if (!p.alive) {
        p.anchored = false;
        p.cloaked = false;
        p.barrierHp = 0;
        p.vulnerability = 0;
        continue;
      }
      let weakenSum = 0;
      let anchored = this.manualAnchor.has(p.id);
      let cloaked = this.manualCloak.has(p.id);
      for (const f of this.fields.values()) {
        if (this.fieldContains(f, p.pos, p.r) < 0) continue;
        if (f.kind === 'weaken') weakenSum += Math.max(0, f.strength);
        else if (f.kind === 'anchor') anchored = true;
        else if (f.kind === 'cloak') cloaked = true;
      }
      let bHp = 0;
      for (const b of this.barriers.values()) {
        if (!b.alive || b.hp <= 0) continue;
        if (b.ownerId === p.id || this.barrierContains(b, p.pos, p.r)) {
          bHp += b.hp;
        }
      }
      p.anchored = anchored;
      p.cloaked = cloaked;
      p.barrierHp = bHp;
      p.vulnerability = clamp((p.acidCoat + p.poison) * 0.015 + weakenSum * 0.5, 0, 3);
    }
  }

  private pushBrokenBarrier(channelId: number): void {
    if (!this.brokenBarriers.includes(channelId)) {
      this.brokenBarriers.push(channelId);
    }
    this.brokenBarriersTotal++;
  }

  damageBarrier(channelId: number, amount: number): { absorbed: number; broken: boolean } {
    const b = this.barriers.get(channelId);
    if (!b || !b.alive || b.hp <= 0 || !(amount > 0)) return { absorbed: 0, broken: false };
    const dealt = Math.min(b.hp, amount);
    b.hp -= dealt;
    let broken = false;
    if (b.hp <= 1e-9) {
      b.hp = 0;
      b.alive = false;
      this.barriers.delete(channelId);
      this.pushBrokenBarrier(channelId);
      this.logReaction(b.center, 'DISPEL!', '#22d3ee');
      broken = true;
    }
    this.syncFieldAndBarrierState();
    return { absorbed: dealt, broken };
  }

  /** Intercepts incoming damage with active barriers enclosing `pos` or owning `ownerId`. */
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

    for (const [channelId, b] of [...this.barriers.entries()]) {
      if (!b.alive || b.hp <= 0 || remaining <= 1e-12) continue;
      const isDirectionalCone = b.locus?.shape?.kind === 'cone';
      const covers =
        (!isDirectionalCone && ownerId !== undefined && b.ownerId === ownerId) ||
        this.barrierContains(b, pos, 0.35);
      if (!covers) continue;
      // Elemental affinity: heat melts ice barriers faster; acid corrodes solid barriers faster.
      const mult =
        (measure === 'heat' || measure === 'lava') && b.measure === 'ice'
          ? 1.5
          : measure === 'acid' && (b.measure === 'solid' || b.measure === 'metal')
            ? 1.35
            : 1.0;
      const effectiveIncoming = remaining * mult;
      const absorbedHp = Math.min(b.hp, effectiveIncoming);
      b.hp -= absorbedHp;
      const spent = absorbedHp / mult;
      intercepted += spent;
      remaining -= spent;
      if (b.hp <= 1e-9) {
        b.hp = 0;
        b.alive = false;
        this.barriers.delete(channelId);
        broken.push(channelId);
        this.pushBrokenBarrier(channelId);
        this.logReaction(b.center, 'SHATTER!', '#22d3ee');
      }
    }
    if (intercepted > 0) this.syncFieldAndBarrierState();
    return { intercepted, remaining: Math.max(0, remaining), broken };
  }

  private damagePoint(
    p: KinPoint,
    rawAmount: number,
    measure: string,
    outBroken: number[],
    outDestroyed: number[],
  ): number {
    if (!p.alive || p.hp <= 0 || !(rawAmount > 0)) return 0;
    const inter = this.interceptBarriers(p.pos, rawAmount, measure, p.id);
    for (const id of inter.broken) outBroken.push(id);
    let absorbed = inter.intercepted;
    if (inter.remaining > 0 && p.alive && p.hp > 0) {
      const mult = 1 + p.vulnerability;
      const dealt = Math.min(p.hp, inter.remaining * mult);
      p.hp -= dealt;
      absorbed += dealt / mult;
      if (p.hp <= 1e-9) {
        p.hp = 0;
        p.alive = false;
        outDestroyed.push(p.id);
      }
    }
    return Math.min(rawAmount, absorbed);
  }

  private triggerDetonation(source: KinPoint, reactions: string[], broken: number[], destroyed: number[]): void {
    if (!source.alive && source.mat !== 'explosive') return;
    source.alive = false;
    source.hp = 0;
    if (!destroyed.includes(source.id)) destroyed.push(source.id);
    this.detonations++;
    this.reactionsCount++;
    reactions.push(`explosive_detonation:${source.id}`);
    this.logReaction(source.pos, 'DETONATE!', '#ef4444', 2.0);

    const blastRadius = 4.5;
    for (const other of this.alive()) {
      if (other.id === source.id) continue;
      const d = dist(source.pos, other.pos);
      if (d > blastRadius + other.r) continue;
      const w = Math.max(0.15, 1 - d / (blastRadius + other.r));
      const blastDmg = 85 * w;
      this.damagePoint(other, blastDmg, 'damage', broken, destroyed);
      other.temp = clamp(other.temp + 160 * w, MIN_TEMP, MAX_TEMP);
      if (!other.anchored && other.alive) {
        const dir = norm(sub(other.pos, source.pos), [0, 0, 1]);
        const dv = (12 * w) / Math.max(1, Math.sqrt(other.mass / 30));
        other.vel[0] += dir[0] * dv;
        other.vel[1] += dir[1] * dv;
        other.vel[2] += (Math.abs(dir[2]) + 0.35) * dv;
      }
    }
  }

  private triggerElectricArc(source: KinPoint, power: number, reactions: string[], broken: number[], destroyed: number[]): void {
    const arcRadius = 3.6;
    for (const other of this.alive()) {
      if (other.id === source.id) continue;
      const d = dist(source.pos, other.pos);
      if (d > arcRadius + other.r) continue;
      if (other.wet <= 5 && other.mat !== 'metal' && other.charge <= 20) continue;
      const arcDmg = power * (other.mat === 'metal' ? 0.55 : 0.4) * Math.max(0.25, 1 - d / arcRadius);
      other.charge = clamp(other.charge + power * 0.45, 0, 100);
      this.damagePoint(other, arcDmg, 'electricity', broken, destroyed);
      this.reactionsCount++;
      reactions.push(`electric_arc:${source.id}->${other.id}`);
      this.logReaction(other.pos, 'ARC!', '#facc15', 1.2);
    }
  }

  private targetsIn(center: Vec3, radius: number, opts?: KinApplyOptions): Array<{ p: KinPoint; w: number }> {
    const falloff = opts?.falloff ?? 0.5;
    if (opts?.targetId !== undefined) {
      const p = this.pointById(opts.targetId);
      return p ? [{ p, w: 1 }] : [];
    }
    const out: Array<{ p: KinPoint; w: number }> = [];
    for (const p of this.alive()) {
      if (opts?.locus) {
        const c = pointInSpatialLocus(p.pos, opts.locus, 3, p.r);
        if (!c.inside) continue;
        out.push({ p, w: Math.max(c.falloff, 0.05) });
      } else {
        const d = dist(center, p.pos);
        if (d > radius + p.r) continue;
        out.push({ p, w: Math.max(falloffWeight(Math.min(d, radius), Math.max(radius, 1e-6), falloff), 0.05) });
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
    opts?: KinApplyOptions,
  ): KinApplyResult {
    const reactions: string[] = [];
    const brokenBarriers: number[] = [];
    const destroyedIds: number[] = [];
    if (!(amount > 0) || !Number.isFinite(amount)) {
      return { absorbed: 0, hits: [], reactions, brokenBarriers, destroyedIds };
    }

    const sign = opts?.sign !== undefined && opts.sign < 0 ? -1 : 1;

    // 1. Spawn solid point mass when material measure is applied with positive sign.
    const spawnMat = matFromMeasure(measure);
    if (spawnMat && sign > 0 && opts?.targetId === undefined) {
      if (amount < SPAWN_COST || this.alive().length >= MAX_POINTS) {
        return { absorbed: 0, hits: [], reactions, brokenBarriers, destroyedIds };
      }
      const spent = Math.min(amount, 80);
      const mass = clamp(spent * 0.9, 10, 90);
      const r = clamp(0.2 + mass * 0.0025, 0.2, 0.5);
      const pt = this.add([center[0], center[1], Math.max(r, center[2])], { mass, r, mat: spawnMat });
      return { absorbed: spent, hits: [pt], reactions, brokenBarriers, destroyedIds };
    }

    const isOffensive =
      measure === 'damage' ||
      measure === 'pierce' ||
      measure === 'slash' ||
      measure === 'blunt' ||
      measure === 'poison' ||
      measure === 'radiance' ||
      measure === 'kinetic' ||
      measure === 'heat' ||
      measure === 'lava' ||
      measure === 'electricity' ||
      measure === 'acid' ||
      measure === 'frost' ||
      (measure === 'cohesion' && sign < 0);

    let absorbed = 0;
    let remAmount = amount;
    if (isOffensive) {
      const inter = this.interceptBarriers(center, remAmount, measure, opts?.targetId);
      if (inter.intercepted > 0) {
        absorbed += inter.intercepted;
        remAmount = inter.remaining;
        for (const id of inter.broken) brokenBarriers.push(id);
      }
      if (remAmount <= 1e-9) {
        this.syncFieldAndBarrierState();
        return { absorbed: clamp(absorbed, 0, amount), hits: [], reactions, brokenBarriers, destroyedIds };
      }
    }

    const targets = this.targetsIn(center, radius, opts);
    if (targets.length === 0) {
      return { absorbed: clamp(absorbed, 0, amount), hits: [], reactions, brokenBarriers, destroyedIds };
    }

    const shares = distribute(remAmount, targets.map((t) => t.w));
    const hits: KinPoint[] = [];

    switch (measure) {
      case 'heat':
      case 'lava': {
        // Strictly thermal (NO fake kinetic velocity push!).
        const tempRate = measure === 'lava' ? 4.2 : 3.2;
        targets.forEach(({ p }, i) => {
          const share = shares[i]!;
          if (!p.alive || share <= 0) return;
          let used = 0;
          // Quench frost first.
          if (p.frost > 0) {
            const frostCleared = Math.min(p.frost, share * 2.0);
            p.frost -= frostCleared;
            used += frostCleared / 2.0;
          }
          // Evaporate surface water (latent heat).
          let rem = share - used;
          if (rem > 0 && p.wet > 0) {
            const evap = Math.min(p.wet, rem * 1.5);
            p.wet -= evap;
            used += evap / 1.5;
            rem = share - used;
          }
          // Raise temperature honestly up to MAX_TEMP.
          if (rem > 0) {
            const room = Math.max(0, MAX_TEMP - p.temp);
            const dt = Math.min(room, rem * tempRate);
            p.temp += dt;
            used += dt / tempRate;
            rem = share - used;
          }
          // Lava also inflicts direct thermal melt damage honestly up to remaining hp.
          if (measure === 'lava' && rem > 0) {
            used += this.damagePoint(p, rem * 0.8, 'lava', brokenBarriers, destroyedIds);
          }
          // Reactions: oil ignition, wood ignition, ice melt, explosive detonation.
          if (p.alive && p.oiled > 5 && p.temp >= 65) {
            p.burning = clamp(p.burning + 25 + p.oiled * 0.6, 0, 100);
            p.temp = clamp(p.temp + 90 + p.oiled * 0.8, MIN_TEMP, MAX_TEMP);
            p.oiled = 0;
            this.reactionsCount++;
            reactions.push(`oil_ignition:${p.id}`);
            this.logReaction(p.pos, 'IGNITE!', '#f97316');
          }
          if (p.alive && p.mat === 'wood' && p.temp >= 180) {
            p.burning = clamp(p.burning + 30, 0, 100);
            this.reactionsCount++;
            reactions.push(`wood_ignition:${p.id}`);
            this.logReaction(p.pos, 'IGNITE!', '#f97316');
          }
          if (p.alive && p.mat === 'ice' && p.temp > 2) {
            const meltDmg = Math.min(p.hp, (p.temp - 2) * 0.7);
            p.hp -= meltDmg;
            p.wet = clamp(p.wet + meltDmg * 0.8, 0, 100);
            this.reactionsCount++;
            reactions.push(`ice_melt:${p.id}`);
            this.logReaction(p.pos, 'MELT!', '#38bdf8');
            if (p.hp <= 1e-9) {
              p.hp = 0;
              p.alive = false;
              destroyedIds.push(p.id);
            }
          }
          if (p.alive && p.mat === 'explosive' && p.temp >= 140) {
            this.triggerDetonation(p, reactions, brokenBarriers, destroyedIds);
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(p);
          }
        });
        break;
      }

      case 'frost': {
        // Strictly cryogenic cooling & frost coat (NO fake kinetic push!).
        const coolRate = 2.6;
        targets.forEach(({ p }, i) => {
          const share = shares[i]!;
          if (!p.alive || share <= 0) return;
          let used = 0;
          if (p.burning > 0) {
            const quench = Math.min(p.burning, share * 2.5);
            p.burning -= quench;
            used += quench / 2.5;
          }
          let rem = share - used;
          if (rem > 0) {
            const coolRoom = Math.max(0, p.temp - MIN_TEMP);
            const cooled = Math.min(coolRoom, rem * coolRate);
            p.temp -= cooled;
            const coolUsed = cooled / coolRate;
            used += coolUsed;
            rem = share - used;
          }
          if (rem > 0) {
            const frostRoom = Math.max(0, 100 - p.frost);
            const addedFrost = Math.min(frostRoom, rem * 1.4);
            p.frost += addedFrost;
            used += addedFrost / 1.4;
          }
          if (p.wet > 15 && p.frost >= 35) {
            p.frost = clamp(p.frost + p.wet * 0.5, 0, 100);
            p.wet = 0;
            this.reactionsCount++;
            reactions.push(`flash_freeze:${p.id}`);
            this.logReaction(p.pos, 'FREEZE!', '#67e8f9');
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(p);
          }
        });
        break;
      }

      case 'kinetic': {
        targets.forEach(({ p }, i) => {
          const share = shares[i]!;
          if (!p.alive || share <= 0) return;
          // Barriers can intercept kinetic force first.
          const inter = this.interceptBarriers(p.pos, share * 0.5, 'kinetic', p.id);
          for (const id of inter.broken) brokenBarriers.push(id);
          const remShare = Math.max(0, share - inter.intercepted);
          let used = inter.intercepted;
          if (!p.anchored && remShare > 0) {
            const dir = opts?.dir ? norm(opts.dir) : norm(sub(p.pos, center), [1, 0, 0]);
            const along = dot(p.vel, dir);
            const energy = remShare * KINETIC_J_PER_UNIT;
            const q = along * Math.abs(along) + (sign * 2 * energy) / p.mass;
            const targetAlong = clamp(Math.sign(q) * Math.sqrt(Math.abs(q)), -MAX_SPEED, MAX_SPEED);
            const actualDv = targetAlong - along;
            if (Math.abs(actualDv) > 1e-9) {
              p.vel[0] += dir[0] * actualDv;
              p.vel[1] += dir[1] * actualDv;
              p.vel[2] += dir[2] * actualDv;
              const actualDeltaE = Math.abs(0.5 * p.mass * (targetAlong * targetAlong - along * along));
              used += Math.min(remShare, actualDeltaE / KINETIC_J_PER_UNIT);
            }
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(p);
          }
        });
        break;
      }

      case 'electricity': {
        targets.forEach(({ p }, i) => {
          const share = shares[i]!;
          if (!p.alive || share <= 0) return;
          const condMult = 1 + p.wet * 0.015 + (p.mat === 'metal' ? 0.5 : 0);
          let used = 0;
          const chargeRoom = Math.max(0, 100 - p.charge);
          const chargeAdd = Math.min(chargeRoom, share * 0.9);
          p.charge += chargeAdd;
          used += chargeAdd / 0.9 * 0.35;
          const shockBudget = Math.max(0, share - used);
          if (shockBudget > 0) {
            const dmgDealt = this.damagePoint(p, shockBudget * condMult, 'electricity', brokenBarriers, destroyedIds);
            used += Math.min(shockBudget, dmgDealt / condMult);
          }
          if (p.wet > 10 || p.mat === 'metal' || p.charge >= 45) {
            this.triggerElectricArc(p, share * 0.65, reactions, brokenBarriers, destroyedIds);
          }
          if (p.alive && p.mat === 'explosive' && p.charge >= 75) {
            this.triggerDetonation(p, reactions, brokenBarriers, destroyedIds);
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(p);
          }
        });
        break;
      }

      case 'acid': {
        // Strictly corrosive coating + armor shred + barrier/HP corrosion (NO fake kinetic push!).
        targets.forEach(({ p }, i) => {
          const share = shares[i]!;
          if (!p.alive || share <= 0) return;
          let used = 0;
          const coatRoom = Math.max(0, 100 - p.acidCoat);
          const coatAdded = Math.min(coatRoom, share * 1.1);
          p.acidCoat += coatAdded;
          used += (coatAdded / 1.1) * 0.4;
          this.syncFieldAndBarrierState();
          const corrodeBudget = Math.max(0, share - used);
          const matMult = p.mat === 'metal' || p.mat === 'stone' ? 1.3 : 1.0;
          if (corrodeBudget > 0) {
            const dmgUsed = this.damagePoint(p, corrodeBudget * matMult, 'acid', brokenBarriers, destroyedIds);
            used += Math.min(corrodeBudget, dmgUsed / matMult);
            if (coatAdded > 0) {
              this.reactionsCount++;
              reactions.push(`acid_shred:${p.id}`);
              this.logReaction(p.pos, 'CORRODE!', '#a3e635');
            }
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(p);
          }
        });
        break;
      }

      case 'oil': {
        // Strictly flammable oil coating (NO fake kinetic push!).
        targets.forEach(({ p }, i) => {
          const share = shares[i]!;
          if (!p.alive || share <= 0) return;
          const room = Math.max(0, 100 - p.oiled);
          const coat = Math.min(room, share * 1.5);
          p.oiled += coat;
          const used = coat / 1.5;
          if (p.oiled > 5 && (p.temp >= 95 || p.burning > 5)) {
            p.burning = clamp(p.burning + 30 + p.oiled * 0.5, 0, 100);
            p.temp = clamp(p.temp + 100, MIN_TEMP, MAX_TEMP);
            p.oiled = 0;
            this.reactionsCount++;
            reactions.push(`oil_ignition:${p.id}`);
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(p);
          }
        });
        break;
      }

      case 'water':
      case 'liquid': {
        // Strictly wetting & quenching (NO fake kinetic push!).
        targets.forEach(({ p }, i) => {
          const share = shares[i]!;
          if (!p.alive || share <= 0) return;
          let used = 0;
          if (p.burning > 0) {
            const q = Math.min(p.burning, share * 2.5);
            p.burning -= q;
            used += q / 2.5;
          }
          let rem = share - used;
          if (rem > 0 && p.temp > AMBIENT_TEMP) {
            const cool = Math.min(p.temp - AMBIENT_TEMP, rem * 3.0);
            p.temp -= cool;
            used += cool / 3.0;
            rem = share - used;
          }
          if (rem > 0 && p.acidCoat > 0) {
            const rinse = Math.min(p.acidCoat, rem * 1.5);
            p.acidCoat -= rinse;
            used += rinse / 1.5;
            rem = share - used;
          }
          if (rem > 0) {
            const wetRoom = Math.max(0, 100 - p.wet);
            const added = Math.min(wetRoom, rem * 1.6);
            p.wet += added;
            used += added / 1.6;
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(p);
          }
        });
        break;
      }

      case 'cohesion':
      case 'healing':
      case 'vitality': {
        if (measure === 'cohesion' && sign < 0) {
          targets.forEach(({ p }, i) => {
            const share = shares[i]!;
            const used = this.damagePoint(p, share, 'cohesion', brokenBarriers, destroyedIds);
            if (used > 0) {
              absorbed += used;
              hits.push(p);
            }
          });
        } else {
          // Honest repair/healing strictly capped by missing HP (excess returned unabsorbed!).
          targets.forEach(({ p }, i) => {
            const share = shares[i]!;
            if (!p.alive || share <= 0) return;
            const room = Math.max(0, p.maxHp - p.hp);
            const healed = Math.min(room, share);
            p.hp += healed;
            if (healed > 0) {
              absorbed += healed;
              hits.push(p);
            }
          });
        }
        break;
      }

      case 'damage':
      case 'pierce':
      case 'slash':
      case 'blunt':
      case 'poison':
      case 'radiance': {
        targets.forEach(({ p }, i) => {
          const share = shares[i]!;
          if (!p.alive || share <= 0) return;
          let used = 0;
          if (measure === 'poison') {
            const room = Math.max(0, 100 - p.poison);
            const added = Math.min(room, share * 1.15);
            p.poison += added;
            used += (added / 1.15) * 0.4;
          }
          if (measure === 'radiance' && p.cloaked) {
            this.manualCloak.delete(p.id);
          }
          const rem = Math.max(0, share - used);
          if (rem > 0) {
            used += this.damagePoint(p, rem, measure, brokenBarriers, destroyedIds);
          }
          if (used > 0) {
            absorbed += Math.min(share, used);
            hits.push(p);
          }
        });
        break;
      }

      default:
        // Unsupported / cross-domain measure: honestly absorb 0.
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
    targetMat: KinMaterial | 'acid' | 'oil' | 'water' | 'lava' | 'poison' | 'blood' | 'slime',
    amount: number,
  ): { absorbed: number; hits: KinPoint[] } {
    if (!(amount > 0)) return { absorbed: 0, hits: [] };
    if (
      targetMat === 'oil' ||
      targetMat === 'acid' ||
      targetMat === 'water' ||
      targetMat === 'lava' ||
      targetMat === 'poison' ||
      targetMat === 'blood' ||
      targetMat === 'slime'
    ) {
      const candidates = this.alive().filter((p) => {
        if (dist(center, p.pos) > radius + p.r) return false;
        switch (targetMat) {
          case 'oil':
            return p.oiled < 95;
          case 'acid':
            return p.acidCoat < 95;
          case 'water':
            return p.wet < 95 || p.burning > 2;
          case 'lava':
            return p.burning < 95 || p.temp < MAX_TEMP - 20;
          case 'poison':
            return p.poison < 95;
          case 'blood':
            return p.blood < 95;
          case 'slime':
            return p.imbued !== 'slime' || p.imbuePower < 95;
        }
      });
      if (candidates.length === 0) return { absorbed: 0, hits: [] };
      const costPerPoint = 18;
      const maxCount = Math.min(candidates.length, Math.max(1, Math.floor(amount / costPerPoint)));
      let absorbed = 0;
      const hits: KinPoint[] = [];
      const reactions: string[] = [];
      const brokenBarriers: number[] = [];
      const destroyedIds: number[] = [];
      for (let i = 0; i < maxCount; i++) {
        const p = candidates[i]!;
        if (!p.alive) continue;
        const spent = Math.min(costPerPoint, amount - absorbed);
        if (spent <= 0) break;
        if (targetMat === 'oil') {
          p.oiled = clamp(p.oiled + 70, 0, 100);
          p.wet = Math.max(0, p.wet - 50);
          p.frost = Math.max(0, p.frost - 40);
          if (p.temp >= 95 || p.burning > 5) {
            p.burning = clamp(p.burning + 30 + p.oiled * 0.5, 0, 100);
            p.temp = clamp(p.temp + 100, MIN_TEMP, MAX_TEMP);
            p.oiled = 0;
            this.reactionsCount++;
            this.logReaction(p.pos, 'IGNITE!', '#f97316');
          }
        } else if (targetMat === 'acid') {
          p.acidCoat = clamp(p.acidCoat + 70, 0, 100);
          p.wet = Math.max(0, p.wet - 40);
          this.syncFieldAndBarrierState();
          this.damagePoint(p, spent * 1.4, 'acid', brokenBarriers, destroyedIds);
          this.reactionsCount++;
          this.logReaction(p.pos, 'CORRODE!', '#a3e635');
        } else if (targetMat === 'water') {
          p.wet = clamp(p.wet + 70, 0, 100);
          p.burning = Math.max(0, p.burning - 60);
          p.temp = Math.min(p.temp, Math.max(AMBIENT_TEMP, p.temp - 80));
        } else if (targetMat === 'lava') {
          p.frost = 0;
          p.wet = 0;
          p.temp = clamp(p.temp + 220, MIN_TEMP, MAX_TEMP);
          p.burning = clamp(p.burning + 60, 0, 100);
          if (p.oiled > 5) {
            p.burning = 100;
            p.oiled = 0;
            this.reactionsCount++;
            this.logReaction(p.pos, 'IGNITE!', '#f97316');
          }
          if (p.mat === 'explosive' && p.temp >= 140) {
            this.triggerDetonation(p, reactions, brokenBarriers, destroyedIds);
          } else {
            this.damagePoint(p, spent * 0.9, 'lava', brokenBarriers, destroyedIds);
          }
        } else if (targetMat === 'poison') {
          p.poison = clamp(p.poison + 70, 0, 100);
          this.logReaction(p.pos, 'TOXIC!', '#22c55e');
        } else if (targetMat === 'blood') {
          p.blood = clamp(p.blood + 70, 0, 100);
          p.burning = Math.max(0, p.burning - 40);
          this.logReaction(p.pos, 'BLOOD!', '#dc2626');
        } else {
          p.imbued = 'slime';
          p.imbuePower = clamp(p.imbuePower + 70, 0, 100);
          if (!p.anchored) {
            p.vel[0] *= 0.5;
            p.vel[1] *= 0.5;
            p.vel[2] *= 0.5;
          }
        }
        absorbed += spent;
        hits.push(p);
      }
      this.syncFieldAndBarrierState();
      return { absorbed: clamp(absorbed, 0, amount), hits };
    }
    const candidates = this.alive().filter(
      (p) => p.mat !== targetMat && dist(center, p.pos) <= radius + p.r,
    );
    if (candidates.length === 0) return { absorbed: 0, hits: [] };
    const costPerPoint = 18;
    const maxCount = Math.min(candidates.length, Math.max(1, Math.floor(amount / costPerPoint)));
    let absorbed = 0;
    const hits: KinPoint[] = [];
    for (let i = 0; i < maxCount; i++) {
      const p = candidates[i]!;
      const ratio = clamp(p.hp / Math.max(1, p.maxHp), 0.1, 1);
      p.mat = targetMat;
      p.mass = MAT_DEFAULT_MASS[targetMat];
      p.maxHp = MAT_BASE_HP[targetMat];
      p.hp = p.maxHp * ratio;
      if (targetMat === 'ice') {
        p.temp = Math.min(p.temp, -15);
        p.frost = Math.max(p.frost, 40);
      }
      absorbed += Math.min(costPerPoint, amount - absorbed);
      hits.push(p);
    }
    this.syncFieldAndBarrierState();
    return { absorbed: clamp(absorbed, 0, amount), hits };
  }

  excavate(
    center: Vec3,
    radius: number,
    amount: number,
  ): { absorbed: number; removedIds: number[]; brokenBarriers: number[] } {
    const res = this.applyMeasure('damage', amount, center, radius);
    return {
      absorbed: res.absorbed,
      removedIds: res.destroyedIds,
      brokenBarriers: res.brokenBarriers,
    };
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
    if (!(amount > 0)) {
      return { absorbed: 0, removedFields, removedBarriers, removedTethers, cleansedIds };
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
    for (const [id, b] of [...this.barriers.entries()]) {
      if (rem <= 1e-6) break;
      if (!b.alive || b.hp <= 0) continue;
      if (b.locus?.tag === 'caster') continue;
      if (dist(center, b.center) <= radius + b.radius) {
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
      const a = this.pointById(t.aId);
      const hitA = a !== undefined && dist(center, a.pos) <= radius + a.r;
      const hitAnchor = t.anchor !== undefined && dist(center, t.anchor) <= radius + 0.5;
      if (hitA || hitAnchor) {
        this.tethers.delete(id);
        removedTethers.push(id);
        const spent = Math.min(rem, 12);
        rem -= spent;
        absorbed += spent;
      }
    }
    for (const p of this.alive()) {
      if (rem <= 0) break;
      if (dist(center, p.pos) > radius + p.r) continue;
      const dirt = p.burning + p.frost + p.oiled + p.charge + p.acidCoat + p.poison + p.blood + p.imbuePower;
      if (dirt <= 0) continue;
      const cleanseRatio = clamp((rem * 3) / dirt, 0, 1);
      const cleared = dirt * cleanseRatio;
      p.burning *= 1 - cleanseRatio;
      p.frost *= 1 - cleanseRatio;
      p.oiled *= 1 - cleanseRatio;
      p.charge *= 1 - cleanseRatio;
      p.acidCoat *= 1 - cleanseRatio;
      p.poison *= 1 - cleanseRatio;
      p.blood *= 1 - cleanseRatio;
      p.imbuePower *= 1 - cleanseRatio;
      if (p.imbuePower < 1) p.imbued = null;
      const spent = Math.min(rem, cleared / 3);
      rem -= spent;
      absorbed += spent;
      cleansedIds.push(p.id);
    }

    this.syncFieldAndBarrierState();
    return {
      absorbed: clamp(absorbed, 0, amount),
      removedFields,
      removedBarriers,
      removedTethers,
      cleansedIds,
    };
  }

  /** Imbues a single point with `measure` and synchronizes its physical coating fields. */
  imbuePoint(p: KinPoint, measure: string, share: number): number {
    if (!p.alive || !(share > 0)) return 0;
    const base = p.imbued === measure ? p.imbuePower : 0;
    const room = Math.max(0, 100 - base);
    const gain = Math.min(room, share * 2);
    if (gain <= 0) return 0;
    const used = gain / 2;
    p.imbued = measure;
    p.imbuePower = clamp(base + gain, 0, 100);
    const coatGain = clamp(used * 1.15, 0, 55);
    switch (measure) {
      case 'oil':
        p.oiled = clamp(p.oiled + coatGain, 0, 100);
        break;
      case 'water':
      case 'liquid':
        p.wet = clamp(p.wet + coatGain, 0, 100);
        p.burning = Math.max(0, p.burning - coatGain * 0.5);
        break;
      case 'poison':
        p.poison = clamp(p.poison + coatGain, 0, 100);
        break;
      case 'acid':
        p.acidCoat = clamp(p.acidCoat + coatGain, 0, 100);
        break;
      case 'heat':
      case 'lava':
        p.burning = clamp(p.burning + coatGain, 0, 100);
        p.temp = clamp(p.temp + coatGain * 1.2, MIN_TEMP, MAX_TEMP);
        break;
      case 'frost':
      case 'ice':
        p.frost = clamp(p.frost + coatGain, 0, 100);
        p.temp = clamp(p.temp - coatGain * 0.8, MIN_TEMP, MAX_TEMP);
        break;
      case 'electricity':
      case 'electric':
        p.charge = clamp(p.charge + coatGain, 0, 100);
        break;
      case 'blood':
        p.blood = clamp(p.blood + coatGain, 0, 100);
        p.burning = Math.max(0, p.burning - coatGain * 0.4);
        break;
      default:
        break;
    }
    this.syncFieldAndBarrierState();
    return used;
  }

  imbue(
    center: Vec3,
    radius: number,
    measure: string,
    amount: number,
  ): { absorbed: number; hits: KinPoint[] } {
    if (!(amount > 0)) return { absorbed: 0, hits: [] };
    const targets = this.alive().filter((p) => dist(center, p.pos) <= radius + p.r);
    if (targets.length === 0) return { absorbed: 0, hits: [] };
    const share = amount / targets.length;
    let absorbed = 0;
    const hits: KinPoint[] = [];
    for (const p of targets) {
      const used = this.imbuePoint(p, measure, share);
      if (used <= 0) continue;
      absorbed += used;
      hits.push(p);
    }
    return { absorbed: clamp(absorbed, 0, amount), hits };
  }

  catalyze(
    center: Vec3,
    radius: number,
    amount: number,
    catalystMeasure?: string,
  ): { absorbed: number; reactions: string[]; hits: KinPoint[]; brokenBarriers: number[]; destroyedIds: number[] } {
    const reactions: string[] = [];
    const hits: KinPoint[] = [];
    const brokenBarriers: number[] = [];
    const destroyedIds: number[] = [];
    if (!(amount > 0)) return { absorbed: 0, reactions, hits, brokenBarriers, destroyedIds };

    const cat = catalystMeasure === 'electric' ? 'electricity' : catalystMeasure;
    const isIgniteCat =
      cat === undefined ||
      cat === 'heat' ||
      cat === 'lava' ||
      cat === 'electricity' ||
      cat === 'mana' ||
      cat === 'radiance' ||
      cat === 'oil' ||
      cat === 'damage';

    let rem = amount;
    let absorbed = 0;
    for (const p of this.alive()) {
      if (rem <= 0) break;
      if (dist(center, p.pos) > radius + p.r) continue;
      let reacted = false;
      if (p.oiled > 5 && (isIgniteCat || p.temp > 30 || p.imbued === 'heat' || p.imbued === 'lava' || p.burning > 0)) {
        p.burning = clamp(p.burning + 35 + p.oiled * 0.7, 0, 100);
        p.temp = clamp(p.temp + 120, MIN_TEMP, MAX_TEMP);
        p.oiled = 0;
        this.damagePoint(p, Math.min(rem, 18), 'heat', brokenBarriers, destroyedIds);
        this.reactionsCount++;
        reactions.push(`oil_ignition:${p.id}`);
        this.logReaction(p.pos, 'IGNITE!', '#f97316');
        reacted = true;
      }
      if (
        p.alive &&
        p.mat === 'explosive' &&
        (p.temp > 50 || p.charge > 20 || p.burning > 0 || cat === 'heat' || cat === 'lava' || cat === 'electricity')
      ) {
        this.triggerDetonation(p, reactions, brokenBarriers, destroyedIds);
        reacted = true;
      }
      if (
        p.alive &&
        ((p.charge > 15 || p.imbued === 'electricity') && (p.wet > 5 || p.mat === 'metal' || cat === 'electricity' || cat === 'mana')) ||
        (p.wet > 5 && cat === 'electricity')
      ) {
        p.charge = clamp(p.charge + 30, 0, 100);
        this.triggerElectricArc(p, Math.min(rem, 25), reactions, brokenBarriers, destroyedIds);
        this.damagePoint(p, Math.min(rem, 16), 'electricity', brokenBarriers, destroyedIds);
        reacted = true;
      } else if (p.alive && p.wet > 5 && (cat === 'frost' || cat === 'ice' || p.frost > 15 || p.imbued === 'frost')) {
        p.frost = clamp(p.frost + 35 + p.wet * 0.6, 0, 100);
        p.temp = clamp(p.temp - 40, MIN_TEMP, MAX_TEMP);
        p.wet = 0;
        this.reactionsCount++;
        reactions.push(`flash_freeze:${p.id}`);
        this.logReaction(p.pos, 'FREEZE!', '#67e8f9');
        reacted = true;
      } else if (p.alive && p.wet > 5 && (cat === 'heat' || cat === 'lava' || p.burning > 5)) {
        p.wet = 0;
        this.damagePoint(p, Math.min(rem, 14), 'heat', brokenBarriers, destroyedIds);
        this.reactionsCount++;
        reactions.push(`steam_scald:${p.id}`);
        this.logReaction(p.pos, 'STEAM!', '#cbd5e1');
        reacted = true;
      }
      if (p.alive && p.acidCoat > 5) {
        const dmg = Math.min(rem, 8 + p.acidCoat * 0.6);
        this.damagePoint(p, dmg, 'acid', brokenBarriers, destroyedIds);
        p.acidCoat *= 0.5;
        this.reactionsCount++;
        reactions.push(`acid_surge:${p.id}`);
        this.logReaction(p.pos, 'CORRODE!', '#a3e635');
        reacted = true;
      }
      if (p.alive && p.poison > 5) {
        const dmg = Math.min(rem, 8 + p.poison * 0.45);
        this.damagePoint(p, dmg, 'poison', brokenBarriers, destroyedIds);
        p.poison *= 0.5;
        this.reactionsCount++;
        reactions.push(`toxic_flare:${p.id}`);
        this.logReaction(p.pos, 'TOXIC!', '#22c55e');
        reacted = true;
      }
      if (p.alive && p.blood > 5) {
        const dmg = Math.min(rem, 8 + p.blood * 0.4);
        this.damagePoint(p, dmg, 'damage', brokenBarriers, destroyedIds);
        p.blood *= 0.5;
        this.reactionsCount++;
        reactions.push(`blood_catalysis:${p.id}`);
        this.logReaction(p.pos, 'HEMO!', '#dc2626');
        reacted = true;
      }
      if (p.alive && p.mat === 'ice' && (p.temp > -5 || cat === 'heat' || cat === 'lava')) {
        p.temp += 25;
        p.wet = clamp(p.wet + 35, 0, 100);
        this.damagePoint(p, 25, 'heat', brokenBarriers, destroyedIds);
        this.reactionsCount++;
        reactions.push(`ice_melt:${p.id}`);
        this.logReaction(p.pos, 'MELT!', '#38bdf8');
        reacted = true;
      }
      if (p.alive && !reacted && (p.burning > 8 || p.frost > 15 || p.charge > 15 || p.imbuePower > 10)) {
        const primed = Math.max(p.burning, p.frost, p.charge, p.imbuePower);
        this.damagePoint(p, Math.min(rem, 8 + primed * 0.35), cat ?? p.imbued ?? 'damage', brokenBarriers, destroyedIds);
        p.imbuePower *= 0.5;
        if (p.imbuePower < 1) p.imbued = null;
        this.reactionsCount++;
        reactions.push(`catalyze_flare:${p.id}`);
        this.logReaction(p.pos, 'CATALYZE!', '#f59e0b');
        reacted = true;
      }
      if (reacted) {
        const spent = Math.min(rem, 20);
        rem -= spent;
        absorbed += spent;
        hits.push(p);
      }
    }
    this.syncFieldAndBarrierState();
    return { absorbed: clamp(absorbed, 0, amount), reactions, hits, brokenBarriers, destroyedIds };
  }

  teleportPoint(
    pointIdOrCenter: number | Vec3,
    destination: Vec3,
    radius = 2.0,
  ): { moved: boolean; point?: KinPoint; from?: Vec3; to?: Vec3; reason?: string } {
    const p =
      typeof pointIdOrCenter === 'number'
        ? this.pointById(pointIdOrCenter)
        : this.alive()
            .filter((x) => !x.cloaked && dist(pointIdOrCenter, x.pos) <= radius + x.r)
            .sort((a, b) => dist(pointIdOrCenter, a.pos) - dist(pointIdOrCenter, b.pos))[0];
    if (!p) return { moved: false, reason: 'not_found' };
    if (p.anchored) return { moved: false, point: p, reason: 'anchored' };
    const from: Vec3 = [p.pos[0], p.pos[1], p.pos[2]];
    const to: Vec3 = [destination[0], destination[1], Math.max(p.r, destination[2])];
    p.pos[0] = to[0];
    p.pos[1] = to[1];
    p.pos[2] = to[2];
    this.syncFieldAndBarrierState();
    return { moved: true, point: p, from, to };
  }

  swapPoints(idA: number, idB: number): { swapped: boolean; a?: KinPoint; b?: KinPoint; reason?: string } {
    const a = this.pointById(idA);
    const b = this.pointById(idB);
    if (!a || !b || a.id === b.id) return { swapped: false, reason: 'not_found' };
    if (a.anchored || b.anchored) return { swapped: false, a, b, reason: 'anchored' };
    const ax = a.pos[0];
    const ay = a.pos[1];
    const az = a.pos[2];
    a.pos[0] = b.pos[0];
    a.pos[1] = b.pos[1];
    a.pos[2] = Math.max(a.r, b.pos[2]);
    b.pos[0] = ax;
    b.pos[1] = ay;
    b.pos[2] = Math.max(b.r, az);
    this.syncFieldAndBarrierState();
    return { swapped: true, a, b };
  }

  raycast(
    origin: Vec3,
    dirIn: Vec3,
    maxDist: number,
    opts?: { ignoreIds?: readonly number[]; includeCloaked?: boolean },
  ): KinRaycastHit | null {
    if (!(maxDist > 0)) return null;
    const dir = norm(dirIn);
    let best: KinRaycastHit | null = null;

    // Ground plane z = 0
    if (dir[2] < -1e-9 && origin[2] >= 0) {
      const t = -origin[2] / dir[2];
      if (t >= 0 && t <= maxDist) {
        best = {
          kind: 'ground',
          t,
          point: [origin[0] + dir[0] * t, origin[1] + dir[1] * t, 0],
          normal: [0, 0, 1],
        };
      }
    }

    const testSphere = (center: Vec3, radius: number, kind: 'point' | 'barrier', id: number) => {
      const oc = sub(origin, center);
      const b = dot(oc, dir);
      const c = dot(oc, oc) - radius * radius;
      const disc = b * b - c;
      if (disc < 0) return;
      const t = -b - Math.sqrt(disc);
      if (t < 0 || t > maxDist || (best && t >= best.t)) return;
      const pt: Vec3 = [origin[0] + dir[0] * t, origin[1] + dir[1] * t, origin[2] + dir[2] * t];
      best = { kind, t, point: pt, normal: norm(sub(pt, center), [0, 0, 1]), id };
    };

    for (const bar of this.barriers.values()) {
      if (!bar.alive || bar.hp <= 0) continue;
      const limit = best ? best.t : maxDist;
      const hit = raycast3DBarrier(origin, dir, limit, bar);
      if (hit && (!best || hit.t < best.t)) {
        best = { kind: 'barrier', t: hit.t, point: hit.point, normal: hit.normal, id: bar.channelId };
      }
    }

    const ignore = opts?.ignoreIds ?? [];
    for (const p of this.alive()) {
      if (ignore.includes(p.id)) continue;
      if (p.cloaked && !opts?.includeCloaked) continue;
      testSphere(p.pos, p.r, 'point', p.id);
    }
    return best;
  }

  querySubstance(center: Vec3, radius: number, substance: string): KinSubstanceQuery {
    const hits: KinPoint[] = [];
    let intensity = 0;
    for (const p of this.alive()) {
      if (p.cloaked) continue;
      if (dist(center, p.pos) > radius + p.r) continue;
      let val = 0;
      switch (substance) {
        case 'stone':
        case 'metal':
        case 'ice':
        case 'wood':
        case 'explosive':
          val = p.mat === substance ? p.mass : 0;
          break;
        case 'heat':
        case 'fire':
          val = Math.max(0, p.temp - AMBIENT_TEMP) + p.burning;
          break;
        case 'frost':
          val = p.frost + Math.max(0, -p.temp);
          break;
        case 'water':
        case 'liquid':
        case 'wet':
          val = p.wet;
          break;
        case 'oil':
        case 'oiled':
          val = p.oiled;
          break;
        case 'electricity':
        case 'charge':
          val = p.charge;
          break;
        case 'acid':
          val = p.acidCoat;
          break;
        case 'poison':
          val = p.poison;
          break;
        case 'blood':
          val = p.blood;
          break;
        case 'kinetic':
          val = 0.5 * p.mass * (p.vel[0] ** 2 + p.vel[1] ** 2 + p.vel[2] ** 2);
          break;
        case 'damaged':
          val = Math.max(0, p.maxHp - p.hp);
          break;
        default:
          val = p.imbued === substance ? p.imbuePower : 1;
          break;
      }
      if (val > 0) {
        intensity += val;
        hits.push(p);
      }
    }
    return { count: hits.length, intensity, hits };
  }

  // ---- Simulation Step ----------------------------------------------------------------

  step(dt: number): void {
    if (!(dt > 0)) return;
    this.syncFieldAndBarrierState();
    const live = this.alive();

    // 1. Apply 3D damped Hooke spring tethers.
    for (const tether of this.tethers.values()) {
      const a = this.pointById(tether.aId);
      if (!a) continue;
      const b = tether.bId !== undefined ? this.pointById(tether.bId) : undefined;
      const posB: Vec3 | undefined = b ? b.pos : tether.anchor;
      if (!posB) continue;
      const velB: Vec3 = b ? b.vel : [0, 0, 0];
      const delta = sub(posB, a.pos);
      const d = len(delta);
      if (d < 1e-6) continue;
      const u = norm(delta);
      const stretch = d - tether.restLength;
      const relVel = dot(sub(velB, a.vel), u);
      const fMag = clamp(tether.stiffness * stretch + tether.damping * relVel, -tether.maxForce, tether.maxForce);
      if (!a.anchored) {
        const accelA = fMag / a.mass;
        a.vel[0] += u[0] * accelA * dt;
        a.vel[1] += u[1] * accelA * dt;
        a.vel[2] += u[2] * accelA * dt;
      }
      if (b && !b.anchored) {
        const accelB = -fMag / b.mass;
        b.vel[0] += u[0] * accelB * dt;
        b.vel[1] += u[1] * accelB * dt;
        b.vel[2] += u[2] * accelB * dt;
      }
    }

    // 2. Apply micro-gravity, central orbital attraction, active 3D fields, integration, and soft bounding shell.
    const orbitalCores = live.filter(
      (c) => c.alive && c.mass >= ORBITAL_CORE_MASS_THRESHOLD && c.mat === 'metal',
    );
    for (const p of live) {
      if (p.anchored) {
        p.vel[0] = 0;
        p.vel[1] = 0;
        p.vel[2] = 0;
      } else {
        let gravScale = this.gravityAt(p);
        let dampRate = 0;

        // Gentle central orbital pull from heavy metal cores onto surrounding satellites.
        if (p.mass < ORBITAL_CORE_MASS_THRESHOLD) {
          for (const core of orbitalCores) {
            const toCore = sub(core.pos, p.pos);
            const d = len(toCore);
            if (d <= 0.35 || d > 14) continue;
            const u = norm(toCore);
            const acc = (ORBITAL_G * core.mass) / (d * d + 0.35);
            p.vel[0] += u[0] * acc * dt;
            p.vel[1] += u[1] * acc * dt;
            p.vel[2] += u[2] * acc * dt;
          }
        } else if (p.name === 'orbital_core') {
          // Gentle suspension spring keeping the heavy hub near z = 4.0 while reacting to fields & hits.
          p.vel[2] += ((4.0 - p.pos[2]) * 0.45 - p.vel[2] * 0.35) * dt;
        }

        for (const f of this.fields.values()) {
          const d = this.fieldContains(f, p.pos, p.r);
          if (d < 0) continue;
          const falloff = Math.max(0.15, 1 - d / Math.max(f.radius + p.r, 1e-6));
          switch (f.kind) {
            case 'levitate':
              gravScale -= f.strength;
              break;
            case 'attract': {
              const toCenter = norm(sub(f.center, p.pos), [0, 0, 0]);
              const acc = f.strength * 14 * falloff;
              p.vel[0] += toCenter[0] * acc * dt;
              p.vel[1] += toCenter[1] * acc * dt;
              p.vel[2] += toCenter[2] * acc * dt;
              break;
            }
            case 'repel': {
              const away = norm(sub(p.pos, f.center), [0, 0, 1]);
              const acc = f.strength * 14 * falloff;
              p.vel[0] += away[0] * acc * dt;
              p.vel[1] += away[1] * acc * dt;
              p.vel[2] += away[2] * acc * dt;
              break;
            }
            case 'vortex': {
              const axis = norm(f.axis ?? [0, 0, 1], [0, 0, 1]);
              const radial = sub(p.pos, f.center);
              const tang: Vec3 = [
                axis[1] * radial[2] - axis[2] * radial[1],
                axis[2] * radial[0] - axis[0] * radial[2],
                axis[0] * radial[1] - axis[1] * radial[0],
              ];
              const uTang = norm(tang, [0, 1, 0]);
              const uIn = norm(sub(f.center, p.pos), [0, 0, 0]);
              const acc = f.strength * 12 * falloff;
              p.vel[0] += (uTang[0] * acc + uIn[0] * acc * 0.3) * dt;
              p.vel[1] += (uTang[1] * acc + uIn[1] * acc * 0.3) * dt;
              p.vel[2] += (uTang[2] * acc + uIn[2] * acc * 0.3) * dt;
              break;
            }
            case 'accelerate': {
              const dir = f.forward ? norm(f.forward) : norm(p.vel, [1, 0, 0]);
              const acc = f.strength * 10 * falloff;
              p.vel[0] += dir[0] * acc * dt;
              p.vel[1] += dir[1] * acc * dt;
              p.vel[2] += dir[2] * acc * dt;
              break;
            }
            case 'damp':
              dampRate += Math.max(0, f.strength) * 2.5;
              break;
            default:
              break;
          }
        }

        // Soft containment shell acceleration near boundaries x:[-2,22], y:[-6,6], z:[0.5,8.5].
        const softPush = (val: number, lo: number, hi: number): number => {
          if (val < lo + SHELL_SOFT_MARGIN) return (lo + SHELL_SOFT_MARGIN - val) * 4.0;
          if (val > hi - SHELL_SOFT_MARGIN) return -(val - (hi - SHELL_SOFT_MARGIN)) * 4.0;
          return 0;
        };
        p.vel[0] += softPush(p.pos[0], SHELL_MIN_X + p.r, SHELL_MAX_X - p.r) * dt;
        p.vel[1] += softPush(p.pos[1], SHELL_MIN_Y + p.r, SHELL_MAX_Y - p.r) * dt;
        p.vel[2] += softPush(p.pos[2], SHELL_MIN_Z, SHELL_MAX_Z - p.r) * dt;

        p.vel[2] -= this.g * gravScale * dt;
        if (dampRate > 0) {
          const factor = Math.exp(-dampRate * dt);
          p.vel[0] *= factor;
          p.vel[1] *= factor;
          p.vel[2] *= factor;
        }
        const spd = len(p.vel);
        if (spd > MAX_SPEED) {
          const s = MAX_SPEED / spd;
          p.vel[0] *= s;
          p.vel[1] *= s;
          p.vel[2] *= s;
        }
        p.pos[0] += p.vel[0] * dt;
        p.pos[1] += p.vel[1] * dt;
        p.pos[2] += p.vel[2] * dt;

        // Clean elastic containment at shell bounds.
        const minX = SHELL_MIN_X + p.r;
        const maxX = SHELL_MAX_X - p.r;
        const minY = SHELL_MIN_Y + p.r;
        const maxY = SHELL_MAX_Y - p.r;
        const minZ = Math.max(p.r, SHELL_MIN_Z);
        const maxZ = SHELL_MAX_Z - p.r;

        if (p.pos[0] < minX) {
          p.pos[0] = minX;
          if (p.vel[0] < 0) p.vel[0] = -p.vel[0] * 0.6;
        } else if (p.pos[0] > maxX) {
          p.pos[0] = maxX;
          if (p.vel[0] > 0) p.vel[0] = -p.vel[0] * 0.6;
        }
        if (p.pos[1] < minY) {
          p.pos[1] = minY;
          if (p.vel[1] < 0) p.vel[1] = -p.vel[1] * 0.6;
        } else if (p.pos[1] > maxY) {
          p.pos[1] = maxY;
          if (p.vel[1] > 0) p.vel[1] = -p.vel[1] * 0.6;
        }
        if (p.pos[2] < minZ) {
          p.pos[2] = minZ;
          if (p.vel[2] < 0) p.vel[2] = -p.vel[2] * 0.6;
        } else if (p.pos[2] > maxZ) {
          p.pos[2] = maxZ;
          if (p.vel[2] > 0) p.vel[2] = -p.vel[2] * 0.6;
        }
      }
    }

    // 3. Pairwise 3D sphere-sphere elastic separation.
    for (let i = 0; i < live.length; i++) {
      const a = live[i]!;
      for (let j = i + 1; j < live.length; j++) {
        const b = live[j]!;
        const delta = sub(b.pos, a.pos);
        const d = len(delta);
        const minDist = a.r + b.r;
        if (d >= minDist || d < 1e-9) continue;
        const n = norm(delta);
        const invA = a.anchored ? 0 : 1 / a.mass;
        const invB = b.anchored ? 0 : 1 / b.mass;
        if (invA + invB <= 0) continue;
        const corr = (minDist - d) / (invA + invB);
        a.pos[0] -= n[0] * corr * invA;
        a.pos[1] -= n[1] * corr * invA;
        a.pos[2] = Math.max(a.r, a.pos[2] - n[2] * corr * invA);
        b.pos[0] += n[0] * corr * invB;
        b.pos[1] += n[1] * corr * invB;
        b.pos[2] = Math.max(b.r, b.pos[2] + n[2] * corr * invB);
        const vRel = dot(sub(b.vel, a.vel), n);
        if (vRel < 0) {
          const impulse = (-(1 + 0.35) * vRel) / (invA + invB);
          a.vel[0] -= n[0] * impulse * invA;
          a.vel[1] -= n[1] * impulse * invA;
          a.vel[2] -= n[2] * impulse * invA;
          b.vel[0] += n[0] * impulse * invB;
          b.vel[1] += n[1] * impulse * invB;
          b.vel[2] += n[2] * impulse * invB;
        }
      }
    }

    // 4. Thermodynamics, coats, and ongoing elemental reactions.
    const stepReactions: string[] = [];
    const stepBroken: number[] = [];
    const stepDestroyed: number[] = [];
    for (const p of live) {
      if (!p.alive) continue;
      if (p.burning > 0) {
        this.damagePoint(p, p.burning * 0.35 * dt, 'heat', stepBroken, stepDestroyed);
        p.temp = clamp(p.temp + p.burning * 0.8 * dt, MIN_TEMP, MAX_TEMP);
        p.burning *= Math.exp(-(p.wet > 5 ? 1.5 : 0.25) * dt);
        if (p.burning < 0.2) p.burning = 0;
      }
      if (p.alive && p.acidCoat > 0) {
        this.damagePoint(p, p.acidCoat * 0.22 * dt, 'acid', stepBroken, stepDestroyed);
        p.acidCoat *= Math.exp(-0.18 * dt);
        if (p.acidCoat < 0.2) p.acidCoat = 0;
      }
      if (p.alive && p.poison > 0) {
        this.damagePoint(p, p.poison * 0.2 * dt, 'poison', stepBroken, stepDestroyed);
        p.poison *= Math.exp(-0.18 * dt);
        if (p.poison < 0.2) p.poison = 0;
      }
      p.blood *= Math.exp(-0.08 * dt);
      if (p.blood < 0.2) p.blood = 0;
      if (p.alive && p.mat === 'ice' && p.temp > 2) {
        const melt = (p.temp - 2) * 0.3 * dt;
        p.hp = Math.max(0, p.hp - melt);
        p.wet = clamp(p.wet + melt, 0, 100);
        if (p.hp <= 1e-9) {
          p.alive = false;
          this.reactionsCount++;
        }
      }
      if (p.alive && p.mat === 'explosive' && p.temp >= 140) {
        this.triggerDetonation(p, stepReactions, stepBroken, stepDestroyed);
      }
      const targetTemp = p.mat === 'ice' && p.temp <= 0 ? -15 : AMBIENT_TEMP;
      p.temp += (targetTemp - p.temp) * (1 - Math.exp(-0.08 * dt));
      p.frost *= Math.exp(-0.12 * dt);
      p.wet *= Math.exp(-0.08 * dt);
      p.charge *= Math.exp(-0.35 * dt);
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

  metrics(): Record<string, number> {
    const live = this.alive();
    const totalKinetic = live.reduce(
      (s, p) => s + 0.5 * p.mass * (p.vel[0] ** 2 + p.vel[1] ** 2 + p.vel[2] ** 2),
      0,
    );
    return {
      bodyCount: this.points.length,
      aliveCount: live.length,
      totalHp: live.reduce((s, p) => s + p.hp, 0),
      totalKinetic,
      meanTemp: live.length > 0 ? live.reduce((s, p) => s + p.temp, 0) / live.length : AMBIENT_TEMP,
      totalCharge: live.reduce((s, p) => s + p.charge, 0),
      totalAcid: live.reduce((s, p) => s + p.acidCoat, 0),
      activeFields: this.fields.size,
      activeBarriers: this.barriers.size,
      activeTethers: this.tethers.size,
      reactions: this.reactionsCount,
      detonations: this.detonations,
      brokenBarriersTotal: this.brokenBarriersTotal,
    };
  }
}
