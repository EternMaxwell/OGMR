/**
 * 2D Multi-Material Rigid-Body Physics & Thermodynamics World (`worlds/rigid2d/world.ts`).
 *
 * Authentic side-view 2D rigid-body simulation backing OGMR v1.0.0:
 * - 7 distinct materials (`wood`, `stone`, `metal`, `ice`, `oil_barrel`, `powder_keg`,
 *   `slime_cube`) with physical density, restitution, friction, conductivity, flammability,
 *   and melting point.
 * - Continuous thermodynamics & phase/chemical physics: ice melting, wood/oil ignition,
 *   powder keg chain detonation, metal/wet electrical conduction, and acid corrosion.
 * - Real persistent fields (`attract`, `repel`, `vortex`, `levitate`, `accelerate`, `damp`,
 *   `weaken`, `anchor`, `cloak`), physical force barriers (blocking bodies & absorbing
 *   impact energy, recording broken channel IDs), and Hooke's-law damped spring tethers.
 * - Strictly honest absorption accounting across all 20 spatial/alchemy measures.
 */
import type { SpatialLocusData } from '../../kits/locus.ts';
import { pointInSpatialLocus } from '../../kits/physical-shapes.ts';
import { clamp } from '../../kits/util.ts';

export const SPECIFIC_HEAT = 500; // J/(kg K) reference constant
export const AMBIENT_TEMP = 20; // deg C

export type RigidMaterial =
  | 'wood'
  | 'stone'
  | 'metal'
  | 'ice'
  | 'oil_barrel'
  | 'powder_keg'
  | 'slime_cube';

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

export interface MaterialSpec {
  readonly density: number;
  readonly restitution: number;
  readonly friction: number;
  readonly conductivity: number;
  readonly flammability: number;
  readonly meltingPoint: number;
  readonly specificHeat: number;
  readonly integrityPerKg: number;
  readonly hardness: number;
}

export const MATERIAL_SPECS: Readonly<Record<RigidMaterial, MaterialSpec>> = {
  wood: {
    density: 0.75,
    restitution: 0.28,
    friction: 0.55,
    conductivity: 0.05,
    flammability: 0.75,
    meltingPoint: Infinity,
    specificHeat: 1700,
    integrityPerKg: 38,
    hardness: 0.6,
  },
  stone: {
    density: 2.4,
    restitution: 0.15,
    friction: 0.72,
    conductivity: 0.08,
    flammability: 0,
    meltingPoint: 1200,
    specificHeat: 820,
    integrityPerKg: 62,
    hardness: 1.15,
  },
  metal: {
    density: 4.2,
    restitution: 0.35,
    friction: 0.3,
    conductivity: 0.95,
    flammability: 0,
    meltingPoint: 1450,
    specificHeat: 460,
    integrityPerKg: 90,
    hardness: 1.6,
  },
  ice: {
    density: 0.92,
    restitution: 0.22,
    friction: 0.05,
    conductivity: 0.15,
    flammability: 0,
    meltingPoint: 80,
    specificHeat: 2100,
    integrityPerKg: 30,
    hardness: 0.45,
  },
  oil_barrel: {
    density: 1.1,
    restitution: 0.25,
    friction: 0.45,
    conductivity: 0.35,
    flammability: 1.0,
    meltingPoint: Infinity,
    specificHeat: 480,
    integrityPerKg: 28,
    hardness: 0.55,
  },
  powder_keg: {
    density: 0.95,
    restitution: 0.22,
    friction: 0.5,
    conductivity: 0.15,
    flammability: 1.25,
    meltingPoint: Infinity,
    specificHeat: 350,
    integrityPerKg: 24,
    hardness: 0.45,
  },
  slime_cube: {
    density: 0.85,
    restitution: 0.82,
    friction: 0.18,
    conductivity: 0.25,
    flammability: 0.1,
    meltingPoint: 260,
    specificHeat: 3200,
    integrityPerKg: 42,
    hardness: 0.5,
  },
};

export interface RigidImbue {
  reagent: string;
  remaining: number;
  strength: number;
}

export interface RigidBody {
  id: number;
  x: number;
  y: number;
  vx: number;
  vy: number;
  r: number;
  m: number;
  mat: RigidMaterial;
  density: number;
  restitution: number;
  friction: number;
  conductivity: number;
  flammability: number;
  meltingPoint: number;
  temp: number;
  frost: number;
  wet: number;
  oiled: number;
  blood: number;
  poison: number;
  charge: number;
  acidCoat: number;
  burning: number;
  vulnerability: number;
  barrierHp: number;
  barrierMaxHp: number;
  anchored: number;
  cloaked: number;
  integrity: number;
  maxIntegrity: number;
  fixed: boolean;
  alive: boolean;
  imbued: RigidImbue | null;
}

/** Alias retained for clean interoperability. */
export type Body = RigidBody;

export interface GravityZone {
  id: number;
  x: number;
  y: number;
  r: number;
  value: number;
}

export interface RigidField {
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

export interface RigidBarrier {
  id: number;
  channelId: number;
  x: number;
  y: number;
  radius: number;
  hp: number;
  maxHp: number;
  element: string;
  entityId?: number;
  x2?: number;
  y2?: number;
  locus?: SpatialLocusData;
}

export interface RigidTether {
  id: number;
  aBodyId?: number;
  ax: number;
  ay: number;
  bBodyId?: number;
  bx: number;
  by: number;
  restLength: number;
  stiffness: number;
  damping: number;
}

export interface ReactionCallout {
  x: number;
  y: number;
  text: string;
  color: string;
  ttl: number;
}

export interface RigidRaycastHit {
  kind: 'body' | 'barrier' | 'boundary';
  x: number;
  y: number;
  nx: number;
  ny: number;
  dist: number;
  bodyId?: number;
  barrierId?: number;
}

export interface RigidMeasureOpts {
  dirX?: number;
  dirY?: number;
  falloff?: number;
  ignoreBodyId?: number;
}

export interface SpawnBodyOpts {
  fixed?: boolean;
  integrity?: number;
  mass?: number;
  temp?: number;
  vx?: number;
  vy?: number;
}

const MAX_BODIES = 320;
const MAX_SPEED = 65;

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
]);

function normalizeMeasure(measure: string): string {
  if (measure === 'electricity') return 'electric';
  return measure;
}

function measureToRigidMat(m: string): RigidMaterial | null {
  switch (m) {
    case 'wood': return 'wood';
    case 'stone': return 'stone';
    case 'metal': return 'metal';
    case 'ice': return 'ice';
    case 'oil':
    case 'oil_barrel': return 'oil_barrel';
    case 'gunpowder':
    case 'powder_keg': return 'powder_keg';
    case 'slime':
    case 'slime_cube': return 'slime_cube';
    default: return null;
  }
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

function pointInConeSectorRigid(
  bar: RigidBarrier,
  x: number,
  y: number,
  radiusPad = 0,
  angleTol = 0.08,
): boolean {
  const shape = bar.locus?.shape;
  if (!bar.locus || shape?.kind !== 'cone') return false;
  const dx = x - bar.x;
  const dy = y - bar.y;
  const d = Math.hypot(dx, dy);
  if (d > shape.range + radiusPad + 1e-6) return false;
  if (d <= 0.15) return false;
  const fx = bar.locus.forward[0];
  const fy = bar.locus.forward[1];
  const fl = Math.hypot(fx, fy) || 1;
  const cosTheta = clamp((dx * (fx / fl) + dy * (fy / fl)) / d, -1, 1);
  const halfAngle = clamp(shape.angle * 0.5, 0, Math.PI);
  return Math.acos(cosTheta) <= halfAngle + angleTol;
}

function barrierDistRigid(bar: RigidBarrier, x: number, y: number): number {
  if (bar.x2 !== undefined && bar.y2 !== undefined) {
    const [cx, cy] = closestPointOnSegment(x, y, bar.x, bar.y, bar.x2, bar.y2);
    return Math.hypot(x - cx, y - cy);
  }
  return Math.hypot(bar.x - x, bar.y - y);
}

function pointInBarrierShapeRigid(bar: RigidBarrier, x: number, y: number, pad = 0): boolean {
  if (bar.x2 !== undefined && bar.y2 !== undefined) {
    return barrierDistRigid(bar, x, y) <= Math.max(0.16, bar.radius) + pad;
  }
  if (bar.locus?.shape?.kind === 'cone') {
    return pointInConeSectorRigid(bar, x, y, pad, pad > 0 ? 0.12 : 0.02);
  }
  if (isNonDiskShape(bar.locus) && bar.locus) {
    return pointInSpatialLocus([x, y, 0], bar.locus, 2, pad).inside;
  }
  return Math.hypot(x - bar.x, y - bar.y) <= bar.radius + pad;
}

function closestPointOnSegment(
  px: number,
  py: number,
  x1: number,
  y1: number,
  x2: number,
  y2: number,
): [number, number] {
  const dx = x2 - x1;
  const dy = y2 - y1;
  const lenSq = dx * dx + dy * dy;
  if (lenSq < 1e-12) return [x1, y1];
  const t = clamp(((px - x1) * dx + (py - y1) * dy) / lenSq, 0, 1);
  return [x1 + t * dx, y1 + t * dy];
}

export class RigidWorld {
  readonly width: number;
  readonly height: number;
  readonly g = 9.81;
  readonly bodies: RigidBody[] = [];
  readonly zones: GravityZone[] = [];
  readonly fields = new Map<number, RigidField>();
  readonly barriers = new Map<number, RigidBarrier>();
  readonly tethers = new Map<number, RigidTether>();
  readonly brokenBarriers: number[] = [];
  readonly reactionLog: ReactionCallout[] = [];
  t = 0;
  broken = 0;
  detonations = 0;
  melted = 0;
  reactionCount = 0;
  barriersBrokenCount = 0;
  private nextId = 1;
  private reactionDepth = 0;

  constructor(width = 30, height = 16) {
    this.width = Math.max(4, width);
    this.height = Math.max(4, height);
  }

  getBody(id: number): RigidBody | undefined {
    return this.bodies.find((b) => b.id === id);
  }

  spawnBody(
    x: number,
    y: number,
    r: number,
    mat: RigidMaterial = 'stone',
    opts: SpawnBodyOpts = {},
  ): RigidBody {
    const spec = MATERIAL_SPECS[mat];
    const radius = clamp(r, 0.08, 3.0);
    const areaMass = Math.max(0.5, Math.PI * radius * radius * spec.density * 32);
    const m = Math.max(0.25, opts.mass ?? areaMass);
    const maxIntegrity = Math.max(10, opts.integrity ?? m * spec.integrityPerKg);
    const initTemp = opts.temp ?? (mat === 'ice' ? -10 : AMBIENT_TEMP);
    const b: RigidBody = {
      id: this.nextId++,
      x: clamp(x, radius, this.width - radius),
      y: clamp(y, radius, this.height - radius),
      vx: opts.vx ?? 0,
      vy: opts.vy ?? 0,
      r: radius,
      m,
      mat,
      density: spec.density,
      restitution: spec.restitution,
      friction: spec.friction,
      conductivity: spec.conductivity,
      flammability: spec.flammability,
      meltingPoint: spec.meltingPoint,
      temp: initTemp,
      frost: mat === 'ice' ? 40 : 0,
      wet: 0,
      oiled: mat === 'oil_barrel' ? 40 : 0,
      blood: 0,
      poison: 0,
      charge: 0,
      acidCoat: 0,
      burning: 0,
      vulnerability: 1,
      barrierHp: 0,
      barrierMaxHp: 0,
      anchored: 0,
      cloaked: 0,
      integrity: maxIntegrity,
      maxIntegrity,
      fixed: opts.fixed ?? false,
      alive: true,
      imbued: null,
    };
    this.bodies.push(b);
    return b;
  }

  /** Backward-compatible body constructor accepting explicit mass and optional material. */
  addBody(
    x: number,
    y: number,
    r: number,
    m: number,
    opts: { fixed?: boolean; integrity?: number; mat?: RigidMaterial; temp?: number } = {},
  ): RigidBody {
    const mat: RigidMaterial = opts.mat ?? 'stone';
    return this.spawnBody(x, y, r, mat, {
      fixed: opts.fixed,
      mass: m,
      integrity: opts.integrity ?? m * 50,
      temp: opts.temp,
    });
  }

  spawnPowderKeg(x: number, y: number, r = 0.34): RigidBody {
    return this.spawnBody(x, y, r, 'powder_keg');
  }

  spawnIceBlock(x: number, y: number, r = 0.36): RigidBody {
    return this.spawnBody(x, y, r, 'ice', { temp: -15 });
  }

  applyImpulse(bodyId: number, jx: number, jy: number): boolean {
    const b = this.getBody(bodyId);
    if (!b || !b.alive || b.fixed || b.anchored >= 0.95) return false;
    const scale = (1 - b.anchored * 0.85) / Math.max(0.25, b.m);
    b.vx = clamp(b.vx + jx * scale, -MAX_SPEED, MAX_SPEED);
    b.vy = clamp(b.vy + jy * scale, -MAX_SPEED, MAX_SPEED);
    return true;
  }

  live(): RigidBody[] {
    return this.bodies.filter((b) => b.alive);
  }

  private pushCallout(x: number, y: number, text: string, color: string, ttl = 1.6): void {
    for (let i = this.reactionLog.length - 1; i >= 0; i--) {
      const prev = this.reactionLog[i]!;
      if (prev.text === text && Math.hypot(prev.x - x, prev.y - y) < 1.5 && prev.ttl > ttl * 0.55) {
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
   * Populate the Multi-Material Demolition & Contraption Stage (`width = 30, height = 16`):
   * - Foreground lane (`x = 5.5..10.3`): cracked wooden target crate, bouncy `slime_cube`,
   *   and rolling conductive `metal` spheres.
   * - Multi-story destructible tower (`x = 12..18`): 5 columns of stacked `stone` pillars,
   *   `wood` beams, `ice` blocks, and `metal` capstones, with an `oil_barrel` on level 1
   *   and a `powder_keg` tucked inside level 2.
   * - Rear catcher (`x = 19.3..20.6`): secondary `slime_cube` and `metal` sphere.
   */
  buildStage(): this {
    this.bodies.length = 0;
    this.zones.length = 0;
    this.fields.clear();
    this.barriers.clear();
    this.tethers.clear();
    this.brokenBarriers.length = 0;
    this.reactionLog.length = 0;
    this.t = 0;
    this.broken = 0;
    this.detonations = 0;
    this.melted = 0;
    this.reactionCount = 0;
    this.barriersBrokenCount = 0;
    this.nextId = 1;

    // Foreground contraption & repair/conduction lane
    const crackedCrate = this.spawnBody(5.5, 0.36, 0.36, 'wood');
    crackedCrate.integrity = crackedCrate.maxIntegrity * 0.45;
    this.spawnBody(7.4, 0.42, 0.42, 'slime_cube');
    this.spawnBody(9.1, 0.35, 0.35, 'metal');
    this.spawnBody(10.3, 0.35, 0.35, 'metal');

    // Multi-story destructible tower spanning x = 12..18 (strictly aligned vertical columns)
    const r = 0.45;
    const columns: ReadonlyArray<{ x: number; mats: readonly RigidMaterial[] }> = [
      { x: 12.4, mats: ['stone', 'wood', 'ice', 'metal'] },
      { x: 13.7, mats: ['oil_barrel', 'wood', 'stone', 'metal'] },
      { x: 15.0, mats: ['stone', 'powder_keg', 'ice', 'wood', 'metal'] },
      { x: 16.3, mats: ['wood', 'ice', 'wood', 'metal'] },
      { x: 17.6, mats: ['stone', 'stone', 'wood', 'metal'] },
    ];
    for (const col of columns) {
      let topY = 0;
      for (let level = 0; level < col.mats.length; level++) {
        const mat = col.mats[level]!;
        const br =
          mat === 'powder_keg'
            ? 0.36
            : mat === 'oil_barrel'
              ? 0.38
              : level === col.mats.length - 1 && mat === 'metal'
                ? 0.38
                : r;
        const y = topY + br;
        topY += 2 * br;
        const opts =
          mat === 'ice'
            ? { temp: -12 }
            : mat === 'powder_keg'
              ? { mass: 8 }
              : mat === 'oil_barrel'
                ? { mass: 10 }
                : {};
        this.spawnBody(col.x, y, br, mat, opts);
      }
    }

    // Flanking slime cube and rolling metal sphere behind the tower
    this.spawnBody(19.3, 0.42, 0.42, 'slime_cube');
    this.spawnBody(20.6, 0.36, 0.36, 'metal');

    return this;
  }

  /* ----------------------------------------------------------------------- */
  /* Fields, Barriers & Tethers Registry                                     */
  /* ----------------------------------------------------------------------- */

  private fieldContainsPoint(
    f: RigidField,
    x: number,
    y: number,
    pad = 0,
  ): { inside: boolean; dist: number; falloff: number } {
    const dx = x - f.x;
    const dy = y - f.y;
    const d = Math.hypot(dx, dy);
    if (isNonDiskShape(f.locus) && f.locus) {
      const c = pointInSpatialLocus([x, y, 0], f.locus, 2, pad);
      return {
        inside: c.inside,
        dist: c.dist,
        falloff: clamp(c.falloff, 0.2, 1),
      };
    }
    const innerR = f.innerRadius ?? 0;
    const inside = d <= f.radius + pad && !(innerR > 1e-6 && d < innerR);
    return {
      inside,
      dist: d,
      falloff: clamp(1 - d / (f.radius + pad + 0.5), 0.2, 1),
    };
  }

  setField(id: number, spec: Omit<RigidField, 'id'>): void {
    const radius = Math.max(0.2, spec.radius);
    const innerRadius = Math.max(0, Math.min(spec.innerRadius ?? 0, radius));
    const locus = spec.locus
      ? {
          ...cloneLocus(spec.locus),
          pos: [spec.x, spec.y, spec.locus.pos[2]] as [number, number, number],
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
    spec: Omit<RigidBarrier, 'id' | 'maxHp' | 'channelId' | 'element'> & {
      channelId?: number;
      maxHp?: number;
      element?: string;
    },
  ): void {
    const hp = Math.max(0.01, spec.hp);
    const maxHp = Math.max(hp, spec.maxHp ?? hp);
    const channelId = spec.channelId ?? id;
    const element = spec.element ?? 'arcane';
    const isWall = spec.x2 !== undefined && spec.y2 !== undefined;
    let x = spec.x;
    let y = spec.y;
    const body = spec.entityId !== undefined ? this.getBody(spec.entityId) : undefined;
    if (body && body.alive && !isWall) {
      x = body.x;
      y = body.y;
    }
    const locus = spec.locus
      ? {
          ...cloneLocus(spec.locus),
          pos: [
            isWall ? 0.5 * (x + spec.x2!) : x,
            isWall ? 0.5 * (y + spec.y2!) : y,
            spec.locus.pos[2],
          ] as [number, number, number],
        }
      : undefined;
    this.barriers.set(id, {
      id,
      channelId,
      x,
      y,
      radius: Math.max(0.2, spec.radius),
      hp,
      maxHp,
      element,
      ...(spec.entityId !== undefined ? { entityId: spec.entityId } : {}),
      ...(spec.x2 !== undefined ? { x2: spec.x2 } : {}),
      ...(spec.y2 !== undefined ? { y2: spec.y2 } : {}),
      ...(locus ? { locus } : {}),
    });
    if (body && body.alive) this.syncBodyBarrierTotals(body);
  }

  removeBarrier(id: number): boolean {
    const bar = this.barriers.get(id);
    if (!bar) return false;
    this.barriers.delete(id);
    if (bar.entityId !== undefined) {
      const b = this.getBody(bar.entityId);
      if (b) this.syncBodyBarrierTotals(b);
    }
    return true;
  }

  drainBrokenBarriers(): number[] {
    if (this.brokenBarriers.length === 0) return [];
    return this.brokenBarriers.splice(0, this.brokenBarriers.length);
  }

  private syncBodyBarrierTotals(b: RigidBody): void {
    let hp = 0;
    let maxHp = 0;
    for (const bar of this.barriers.values()) {
      if (bar.entityId === b.id) {
        hp += bar.hp;
        maxHp += bar.maxHp;
      }
    }
    b.barrierHp = hp;
    b.barrierMaxHp = maxHp;
  }

  damageBarrier(id: number, rawDmg: number): { absorbed: number; broken: boolean } {
    const bar = this.barriers.get(id);
    if (!bar || !(rawDmg > 0)) return { absorbed: 0, broken: false };
    const blocked = Math.min(bar.hp, rawDmg);
    bar.hp -= blocked;
    if (bar.entityId !== undefined) {
      const b = this.getBody(bar.entityId);
      if (b) this.syncBodyBarrierTotals(b);
    }
    if (bar.hp <= 1e-6) {
      this.shatterBarrier(bar);
      return { absorbed: blocked, broken: true };
    }
    return { absorbed: blocked, broken: false };
  }

  private shatterBarrier(bar: RigidBarrier): void {
    if (!this.barriers.delete(bar.id)) return;
    if (bar.entityId !== undefined) {
      const b = this.getBody(bar.entityId);
      if (b) this.syncBodyBarrierTotals(b);
    }
    this.brokenBarriers.push(bar.channelId);
    this.barriersBrokenCount++;
    this.reactionCount++;
    this.pushCallout(bar.x, bar.y, 'SHATTER!', '#22d3ee');

    // Elemental backlash on barrier break
    const elem = normalizeMeasure(bar.element);
    if (elem === 'heat' || elem === 'electric' || elem === 'frost') {
      const blastR = Math.max(2.5, bar.radius + 1.5);
      for (const b of this.live()) {
        if (b.id === bar.entityId) continue;
        const dx = b.x - bar.x;
        const dy = b.y - bar.y;
        const d = Math.hypot(dx, dy);
        if (d > blastR + b.r) continue;
        const fall = clamp(1 - d / (blastR + 0.5), 0.25, 1);
        if (elem === 'heat') {
          b.temp = clamp(b.temp + 180 * fall, -180, 1600);
        } else if (elem === 'electric') {
          b.charge = clamp(b.charge + 55 * fall, 0, 100);
          this.applyDamageToBody(b, 45 * fall, bar.x, bar.y);
        } else if (elem === 'frost') {
          b.temp = clamp(b.temp - 120 * fall, -180, 1600);
          b.frost = clamp(b.frost + 60 * fall, 0, 100);
        }
      }
    }
  }

  setTether(id: number, spec: Omit<RigidTether, 'id'>): void {
    this.tethers.set(id, {
      id,
      ...(spec.aBodyId !== undefined ? { aBodyId: spec.aBodyId } : {}),
      ax: spec.ax,
      ay: spec.ay,
      ...(spec.bBodyId !== undefined ? { bBodyId: spec.bBodyId } : {}),
      bx: spec.bx,
      by: spec.by,
      restLength: Math.max(0.05, spec.restLength),
      stiffness: Math.max(0, spec.stiffness),
      damping: Math.max(0, spec.damping),
    });
  }

  removeTether(id: number): boolean {
    return this.tethers.delete(id);
  }

  gravityFactorAt(x: number, y: number): number {
    let f = 1;
    for (const z of this.zones) {
      if (Math.hypot(x - z.x, y - z.y) <= z.r) f += z.value;
    }
    for (const fld of this.fields.values()) {
      if (fld.kind === 'levitate' && this.fieldContainsPoint(fld, x, y, 0).inside) {
        f -= fld.strength;
      }
    }
    return f;
  }

  /* ----------------------------------------------------------------------- */
  /* Damage, Detonation & Shattering                                         */
  /* ----------------------------------------------------------------------- */

  applyDamageToBody(
    b: RigidBody,
    rawDmg: number,
    sourceX?: number,
    sourceY?: number,
  ): number {
    if (!b.alive || !(rawDmg > 0)) return 0;
    let remaining = rawDmg;
    let absorbed = 0;

    // 1. Body-attached barriers intercept first
    for (const bar of [...this.barriers.values()]) {
      if (remaining <= 1e-9) break;
      if (bar.entityId !== b.id) continue;
      const res = this.damageBarrier(bar.id, remaining);
      absorbed += res.absorbed;
      remaining -= res.absorbed;
    }

    // 2. World dome barriers intercept external damage
    if (remaining > 1e-9) {
      for (const bar of [...this.barriers.values()]) {
        if (remaining <= 1e-9) break;
        if (bar.entityId !== undefined || bar.x2 !== undefined) continue;
        if (Math.hypot(b.x - bar.x, b.y - bar.y) > bar.radius) continue;
        const outside =
          sourceX === undefined ||
          sourceY === undefined ||
          Math.hypot(sourceX - bar.x, sourceY - bar.y) > bar.radius;
        if (!outside) continue;
        const res = this.damageBarrier(bar.id, remaining);
        absorbed += res.absorbed;
        remaining -= res.absorbed;
      }
    }

    if (remaining <= 1e-9) return absorbed;

    const eff = Math.max(0.2, b.vulnerability);
    const needed = b.integrity / eff;
    const rawUsed = Math.min(remaining, needed);
    b.integrity = Math.max(0, b.integrity - rawUsed * eff);
    absorbed += rawUsed;

    if (b.integrity <= 1e-6) {
      this.shatter(b);
    }
    return absorbed;
  }

  private detonateKeg(b: RigidBody): void {
    if (!b.alive || this.reactionDepth > 5) return;
    this.reactionDepth++;
    try {
      b.alive = false;
      this.broken++;
      this.detonations++;
      this.reactionCount++;
      this.pushCallout(b.x, b.y + b.r, 'DETONATE!', '#ef4444');

      // Release attached barriers
      for (const bar of [...this.barriers.values()]) {
        if (bar.entityId === b.id) this.shatterBarrier(bar);
      }

      const blastR = Math.max(4.2, b.r * 12);
      const cx = b.x;
      const cy = b.y;

      // Damage spatial barriers in blast
      for (const bar of [...this.barriers.values()]) {
        if (bar.entityId !== undefined) continue;
        const d = Math.hypot(bar.x - cx, bar.y - cy);
        if (d <= blastR + bar.radius) {
          const fall = clamp(1 - d / (blastR + bar.radius + 0.5), 0.2, 1);
          this.damageBarrier(bar.id, 140 * fall);
        }
      }

      // Blast all live bodies in range
      for (const other of this.live()) {
        const dx = other.x - cx;
        const dy = other.y - cy;
        const d = Math.hypot(dx, dy);
        if (d > blastR + other.r) continue;
        const fall = clamp(1 - d / (blastR + 0.6), 0.25, 1);
        const nx = d > 1e-5 ? dx / d : 0;
        const ny = d > 1e-5 ? dy / d : 1;
        if (!other.fixed && other.anchored < 0.9) {
          const j = 160 * fall * (1 - other.anchored * 0.85);
          other.vx = clamp(other.vx + (nx * j) / Math.max(0.5, other.m), -MAX_SPEED, MAX_SPEED);
          other.vy = clamp(other.vy + ((ny + 0.35) * j) / Math.max(0.5, other.m), -MAX_SPEED, MAX_SPEED);
        }
        other.temp = clamp(other.temp + 190 * fall, -180, 1600);
        this.applyDamageToBody(other, 220 * fall, cx, cy);
        if (other.alive && other.mat === 'powder_keg' && other.temp > 150) {
          this.detonateKeg(other);
        }
      }
    } finally {
      this.reactionDepth--;
    }
  }

  private burstOilBarrel(b: RigidBody): void {
    if (!b.alive || this.reactionDepth > 5) return;
    this.reactionDepth++;
    try {
      b.alive = false;
      this.broken++;
      this.reactionCount++;
      this.pushCallout(b.x, b.y + b.r, 'IGNITE!', '#ff7a1a');
      const blastR = Math.max(3.5, b.r * 10);
      for (const other of this.live()) {
        const dx = other.x - b.x;
        const dy = other.y - b.y;
        const d = Math.hypot(dx, dy);
        if (d > blastR + other.r) continue;
        const fall = clamp(1 - d / (blastR + 0.5), 0.25, 1);
        other.oiled = clamp(other.oiled + 65 * fall, 0, 100);
        other.temp = clamp(other.temp + 220 * fall, -180, 1600);
        other.burning = clamp(other.burning + 50 * fall, 0, 100);
        if (!other.fixed && other.anchored < 0.9) {
          const nx = d > 1e-5 ? dx / d : 0;
          const ny = d > 1e-5 ? dy / d : 1;
          const j = 65 * fall;
          other.vx = clamp(other.vx + (nx * j) / Math.max(0.5, other.m), -MAX_SPEED, MAX_SPEED);
          other.vy = clamp(other.vy + (ny * j) / Math.max(0.5, other.m), -MAX_SPEED, MAX_SPEED);
        }
      }
    } finally {
      this.reactionDepth--;
    }
  }

  private shatter(b: RigidBody): void {
    if (!b.alive) return;
    if (b.mat === 'powder_keg') {
      this.detonateKeg(b);
      return;
    }
    if (b.mat === 'oil_barrel' && (b.temp > 140 || b.burning > 10)) {
      this.burstOilBarrel(b);
      return;
    }

    b.alive = false;
    this.broken++;
    this.pushCallout(b.x, b.y + b.r, 'SHATTER!', b.mat === 'ice' ? '#67e8f9' : '#cbd5e1');
    for (const bar of [...this.barriers.values()]) {
      if (bar.entityId === b.id) this.shatterBarrier(bar);
    }

    if (b.mat === 'ice') {
      // Ice shatter cools and wets neighbors
      for (const other of this.live()) {
        const d = Math.hypot(other.x - b.x, other.y - b.y);
        if (d <= 2.5 + other.r) {
          other.wet = clamp(other.wet + 30, 0, 100);
          other.temp = clamp(other.temp - 25, -180, 1600);
        }
      }
    }

    if (b.r < 0.14 || b.fixed || this.bodies.length >= MAX_BODIES - 3) return;
    const fragR = (b.r / Math.sqrt(3)) * 0.92;
    const fragMat: RigidMaterial = b.mat === 'oil_barrel' ? 'metal' : b.mat;
    for (let k = 0; k < 3; k++) {
      const a = (2 * Math.PI * k) / 3;
      const p = this.spawnBody(
        b.x + Math.cos(a) * fragR,
        Math.max(fragR, b.y + Math.sin(a) * fragR),
        fragR,
        fragMat,
        {
          mass: b.m / 3,
          integrity: Math.max(12, b.maxIntegrity / 3),
          temp: b.temp,
          vx: b.vx + Math.cos(a) * 2.2,
          vy: b.vy + Math.sin(a) * 2.2 + 0.8,
        },
      );
      p.burning = b.burning * 0.7;
      p.oiled = b.oiled * 0.7;
      p.wet = b.wet * 0.7;
    }
  }

  /* ----------------------------------------------------------------------- */
  /* Physics, Thermodynamics & Reactions Step                                */
  /* ----------------------------------------------------------------------- */

  step(dt: number): void {
    if (!(dt > 0) || !Number.isFinite(dt)) return;
    const clampedDt = Math.min(dt, 0.1);

    // Decay floating reaction callouts for live visualization
    if (this.reactionLog.length > 0) {
      let write = 0;
      for (let i = 0; i < this.reactionLog.length; i++) {
        const item = this.reactionLog[i]!;
        item.ttl -= clampedDt;
        if (item.ttl > 0) {
          this.reactionLog[write++] = item;
        }
      }
      this.reactionLog.length = write;
    }

    // 1. Reset dynamic field-driven flags before substeps
    const liveAll = this.live();
    for (const b of liveAll) {
      b.cloaked = 0;
      b.anchored = 0;
      b.vulnerability = 1 + b.acidCoat * 0.015;
    }

    // Apply non-kinematic field states (weaken, anchor, cloak)
    for (const f of this.fields.values()) {
      if (f.kind !== 'weaken' && f.kind !== 'anchor' && f.kind !== 'cloak') continue;
      for (const b of liveAll) {
        const cont = this.fieldContainsPoint(f, b.x, b.y, b.r);
        if (!cont.inside) continue;
        const fall = Math.max(0.25, cont.falloff);
        if (f.kind === 'weaken') b.vulnerability += Math.max(0.1, f.strength) * 0.6 * fall;
        else if (f.kind === 'anchor') b.anchored = clamp(b.anchored + Math.max(0.5, f.strength) * fall, 0, 1);
        else if (f.kind === 'cloak') b.cloaked = clamp(b.cloaked + Math.max(0.6, f.strength) * fall, 0, 1);
      }
    }

    // 2. Substepped kinematics, forces, tethers, barriers, collisions
    const sub = 4;
    const h = clampedDt / sub;
    for (let s = 0; s < sub; s++) {
      const live = this.live();

      // Sync entity-attached barriers
      for (const bar of [...this.barriers.values()]) {
        if (bar.entityId !== undefined) {
          const owner = this.getBody(bar.entityId);
          if (!owner || !owner.alive) {
            this.shatterBarrier(bar);
          } else {
            bar.x = owner.x;
            bar.y = owner.y;
            if (bar.locus) {
              bar.locus = { ...bar.locus, pos: [owner.x, owner.y, bar.locus.pos[2]] };
            }
          }
        }
      }

      // Apply spring tethers (pulling elastic rope / grapple)
      for (const tether of this.tethers.values()) {
        const ba = tether.aBodyId !== undefined ? this.getBody(tether.aBodyId) : undefined;
        const bb = tether.bBodyId !== undefined ? this.getBody(tether.bBodyId) : undefined;
        if (tether.aBodyId !== undefined && (!ba || !ba.alive)) continue;
        if (tether.bBodyId !== undefined && (!bb || !bb.alive)) continue;
        const ax = ba ? ba.x : tether.ax;
        const ay = ba ? ba.y : tether.ay;
        const bx = bb ? bb.x : tether.bx;
        const by = bb ? bb.y : tether.by;
        const dx = bx - ax;
        const dy = by - ay;
        const d = Math.hypot(dx, dy);
        if (d < 1e-6) continue;
        const stretch = d - tether.restLength;
        if (stretch <= 0) continue;
        const nx = dx / d;
        const ny = dy / d;
        const rvx = (bb ? bb.vx : 0) - (ba ? ba.vx : 0);
        const rvy = (bb ? bb.vy : 0) - (ba ? ba.vy : 0);
        const vAlong = rvx * nx + rvy * ny;
        const force = clamp(tether.stiffness * stretch + tether.damping * vAlong, 0, 1400);
        if (ba && !ba.fixed && ba.anchored < 0.95) {
          const invM = (1 - ba.anchored * 0.85) / Math.max(0.25, ba.m);
          ba.vx += nx * force * invM * h;
          ba.vy += ny * force * invM * h;
        }
        if (bb && !bb.fixed && bb.anchored < 0.95) {
          const invM = (1 - bb.anchored * 0.85) / Math.max(0.25, bb.m);
          bb.vx -= nx * force * invM * h;
          bb.vy -= ny * force * invM * h;
        }
      }

      // Integrate forces & fields per body
      for (const b of live) {
        if (b.fixed) continue;

        if (b.anchored >= 0.95) {
          b.vx *= Math.exp(-18 * h);
          b.vy *= Math.exp(-18 * h);
          continue;
        }

        const anchorScale = 1 - b.anchored * 0.85;
        b.vy -= this.g * this.gravityFactorAt(b.x, b.y) * anchorScale * h;

        // Kinematic persistent fields
        for (const f of this.fields.values()) {
          const cont = this.fieldContainsPoint(f, b.x, b.y, b.r);
          if (!cont.inside) continue;
          const dx = b.x - f.x;
          const dy = b.y - f.y;
          const d = cont.dist;
          const fall = cont.falloff;
          switch (f.kind) {
            case 'attract': {
              if (d > 0.1) {
                const a = 14 * Math.max(0.1, f.strength) * fall * anchorScale;
                b.vx -= (dx / d) * a * h;
                b.vy -= (dy / d) * a * h;
              }
              break;
            }
            case 'repel': {
              const nx = d > 1e-5 ? dx / d : 0;
              const ny = d > 1e-5 ? dy / d : 1;
              const a = 16 * Math.max(0.1, f.strength) * fall * anchorScale;
              b.vx += nx * a * h;
              b.vy += ny * a * h;
              break;
            }
            case 'vortex': {
              const nx = d > 1e-5 ? dx / d : 1;
              const ny = d > 1e-5 ? dy / d : 0;
              const tx = -ny;
              const ty = nx;
              const swirl = 15 * f.strength * fall * anchorScale;
              const pull = 5 * Math.abs(f.strength) * fall * anchorScale;
              b.vx += (tx * swirl - nx * pull) * h;
              b.vy += (ty * swirl - ny * pull) * h;
              break;
            }
            case 'accelerate': {
              const spd = Math.hypot(b.vx, b.vy);
              const ux = f.dirX !== undefined ? f.dirX : spd > 0.1 ? b.vx / spd : 1;
              const uy = f.dirY !== undefined ? f.dirY : spd > 0.1 ? b.vy / spd : 0;
              const ul = Math.hypot(ux, uy) || 1;
              const boost = 12 * Math.max(0.1, f.strength) * fall * anchorScale;
              b.vx += (ux / ul) * boost * h;
              b.vy += (uy / ul) * boost * h;
              break;
            }
            case 'damp': {
              const damp = Math.exp(-Math.max(0.1, f.strength) * 5.5 * fall * h);
              b.vx *= damp;
              b.vy *= damp;
              break;
            }
            default:
              break;
          }
        }

        if (b.anchored > 0) {
          const ad = Math.exp(-b.anchored * 12 * h);
          b.vx *= ad;
          b.vy *= ad;
        }

        b.vx = clamp(b.vx, -MAX_SPEED, MAX_SPEED);
        b.vy = clamp(b.vy, -MAX_SPEED, MAX_SPEED);
        b.x += b.vx * h;
        b.y += b.vy * h;

        // World boundary collisions with material friction & resting-contact damping
        if (b.y - b.r < 0) {
          b.y = b.r;
          if (b.vy < 0) b.vy = b.vy < -0.35 ? -b.vy * b.restitution : 0;
          const groundFric = clamp(1 - b.friction * 2.8 * h, 0.7, 0.999);
          b.vx *= groundFric;
        }
        if (b.y + b.r > this.height) {
          b.y = this.height - b.r;
          if (b.vy > 0) b.vy = b.vy > 0.35 ? -b.vy * b.restitution : 0;
        }
        if (b.x - b.r < 0) {
          b.x = b.r;
          if (b.vx < 0) b.vx = Math.abs(b.vx) * b.restitution;
        }
        if (b.x + b.r > this.width) {
          b.x = this.width - b.r;
          if (b.vx > 0) b.vx = -Math.abs(b.vx) * b.restitution;
        }

        // Physical barrier collisions (world-anchored barriers bounce & absorb kinetic energy!)
        this.collideWithBarriers(b);
      }

      // Body-body collisions (6 Gauss-Seidel iterations for crisp multi-story stack stability)
      for (let iter = 0; iter < 6; iter++) {
        for (let i = 0; i < live.length; i++) {
          for (let j = i + 1; j < live.length; j++) {
            this.collide(live[i]!, live[j]!);
          }
        }
        for (const b of live) {
          if (b.alive && !b.fixed && b.y - b.r < 0) {
            b.y = b.r;
            if (b.vy < 0) b.vy = 0;
          }
        }
      }
    }

    // 3. Thermodynamics, phase changes, electrical arcs, acid corrosion & combustion
    this.stepThermodynamics(clampedDt);
    this.t += clampedDt;
  }

  private collideWithBarriers(b: RigidBody): void {
    for (const bar of [...this.barriers.values()]) {
      if (bar.entityId !== undefined) continue;
      if (bar.x2 !== undefined && bar.y2 !== undefined) {
        const [cx, cy] = closestPointOnSegment(b.x, b.y, bar.x, bar.y, bar.x2, bar.y2);
        const dx = b.x - cx;
        const dy = b.y - cy;
        const d = Math.hypot(dx, dy);
        const minD = b.r + 0.12;
        if (d < minD && d > 1e-6) {
          const nx = dx / d;
          const ny = dy / d;
          b.x += nx * (minD - d);
          b.y += ny * (minD - d);
          const vn = b.vx * nx + b.vy * ny;
          if (vn < 0) {
            const ke = 0.5 * b.m * vn * vn;
            const bounce = Math.max(0.35, b.restitution);
            b.vx -= (1 + bounce) * vn * nx;
            b.vy -= (1 + bounce) * vn * ny;
            this.damageBarrier(bar.id, Math.max(1, ke * 0.35));
          }
        }
      } else {
        if (isNonDiskShape(bar.locus) && !pointInBarrierShapeRigid(bar, b.x, b.y, b.r)) {
          continue;
        }
        const dx = b.x - bar.x;
        const dy = b.y - bar.y;
        const d = Math.hypot(dx, dy);
        const outerR = bar.radius + b.r;
        // Outer shell intercepts approaching bodies
        if (d < outerR && d > bar.radius * 0.55) {
          const nx = d > 1e-6 ? dx / d : 0;
          const ny = d > 1e-6 ? dy / d : 1;
          const vn = b.vx * nx + b.vy * ny;
          if (vn < 0) {
            b.x = bar.x + nx * outerR;
            b.y = bar.y + ny * outerR;
            const ke = 0.5 * b.m * vn * vn;
            const bounce = Math.max(0.4, b.restitution);
            b.vx -= (1 + bounce) * vn * nx;
            b.vy -= (1 + bounce) * vn * ny;
            this.damageBarrier(bar.id, Math.max(1, ke * 0.35));
          }
        }
      }
    }
  }

  private collide(a: RigidBody, b: RigidBody): void {
    if (!a.alive || !b.alive) return;
    const dx = b.x - a.x;
    const dy = b.y - a.y;
    const d = Math.hypot(dx, dy);
    const overlap = a.r + b.r - d;
    if (overlap <= 0 || d < 1e-9) return;
    const nx = dx / d;
    const ny = dy / d;
    const ia = a.fixed || a.anchored >= 0.95 ? 0 : (1 - a.anchored * 0.85) / a.m;
    const ib = b.fixed || b.anchored >= 0.95 ? 0 : (1 - b.anchored * 0.85) / b.m;
    if (ia + ib === 0) return;

    const corr = overlap / (ia + ib);
    a.x -= nx * corr * ia;
    a.y -= ny * corr * ia;
    b.x += nx * corr * ib;
    b.y += ny * corr * ib;

    const rvx = b.vx - a.vx;
    const rvy = b.vy - a.vy;
    const vrel = rvx * nx + rvy * ny;
    if (vrel >= 0) return;

    const rest = -vrel < 0.35 ? 0 : 0.5 * (a.restitution + b.restitution);
    const j = (-(1 + rest) * vrel) / (ia + ib);
    a.vx -= j * nx * ia;
    a.vy -= j * ny * ia;
    b.vx += j * nx * ib;
    b.vy += j * ny * ib;

    // Tangential friction impulse
    const tx = -ny;
    const ty = nx;
    const vt = rvx * tx + rvy * ty;
    const mu = Math.sqrt(a.friction * b.friction);
    const jt = clamp(-vt / (ia + ib), -mu * Math.abs(j), mu * Math.abs(j));
    a.vx -= jt * tx * ia;
    a.vy -= jt * ty * ia;
    b.vx += jt * tx * ib;
    b.vy += jt * ty * ib;

    // Contact heat & electric conduction
    const kTherm = 0.08 * (0.2 + 0.5 * (a.conductivity + b.conductivity));
    const dT = (a.temp - b.temp) * kTherm;
    a.temp -= dT;
    b.temp += dT;

    const condA = Math.max(a.conductivity, a.wet * 0.01);
    const condB = Math.max(b.conductivity, b.wet * 0.01);
    if ((a.charge > 2 || b.charge > 2) && condA > 0.2 && condB > 0.2) {
      const avg = 0.5 * (a.charge + b.charge);
      const transfer = 0.45 * Math.min(condA, condB);
      a.charge += (avg - a.charge) * transfer;
      b.charge += (avg - b.charge) * transfer;
    }

    // Imbued coating transfer on collision
    if (a.imbued) this.transferImbue(a.imbued.reagent, a.imbued.strength * 0.2, b);
    if (b.imbued) this.transferImbue(b.imbued.reagent, b.imbued.strength * 0.2, a);

    // High-energy impact fracture
    const impactSpeed = -vrel;
    if (impactSpeed > 6.5) {
      const reducedMass = 1 / (ia + ib);
      const impactDmg = 0.12 * reducedMass * (impactSpeed - 5.5) ** 2;
      if (impactDmg > 2) {
        this.applyDamageToBody(a, impactDmg * 0.5, b.x, b.y);
        this.applyDamageToBody(b, impactDmg * 0.5, a.x, a.y);
      }
    }
  }

  private transferImbue(reagent: string, strength: number, target: RigidBody): void {
    const m = normalizeMeasure(reagent);
    if (m === 'heat' || m === 'lava') target.temp = clamp(target.temp + strength * 4, -180, 1600);
    else if (m === 'frost' || m === 'ice') {
      target.temp = clamp(target.temp - strength * 3, -180, 1600);
      target.frost = clamp(target.frost + strength, 0, 100);
    } else if (m === 'electric') target.charge = clamp(target.charge + strength * 1.4, 0, 100);
    else if (m === 'acid') target.acidCoat = clamp(target.acidCoat + strength, 0, 100);
    else if (m === 'oil') target.oiled = clamp(target.oiled + strength, 0, 100);
    else if (m === 'water') target.wet = clamp(target.wet + strength, 0, 100);
  }

  private stepThermodynamics(dt: number): void {
    const live = this.live();

    // Nearby electric arc conduction between conductive/wet bodies
    for (let i = 0; i < live.length; i++) {
      const a = live[i]!;
      if (!a.alive || a.charge < 12) continue;
      const condA = Math.max(a.conductivity, a.wet * 0.012);
      if (condA < 0.25) continue;
      for (let j = i + 1; j < live.length; j++) {
        const b = live[j]!;
        if (!b.alive) continue;
        const condB = Math.max(b.conductivity, b.wet * 0.012);
        if (condB < 0.25) continue;
        const d = Math.hypot(b.x - a.x, b.y - a.y);
        if (d > a.r + b.r + 2.4) continue;
        const diff = a.charge - b.charge;
        if (Math.abs(diff) > 4) {
          const arc = diff * 0.35 * Math.min(condA, condB) * Math.min(1, dt * 6);
          a.charge -= arc * 0.5;
          b.charge += arc * 0.85;
          b.temp = clamp(b.temp + Math.abs(arc) * 1.6, -180, 1600);
          this.applyDamageToBody(b, Math.abs(arc) * 1.5, a.x, a.y);
          this.reactionCount++;
        }
      }
    }

    for (const b of live) {
      if (!b.alive) continue;

      if (b.imbued) {
        b.imbued.remaining -= dt;
        if (b.imbued.remaining <= 0) b.imbued = null;
      }

      // Relax temperature gently toward ambient 20 C
      b.temp = AMBIENT_TEMP + (b.temp - AMBIENT_TEMP) * Math.exp(-0.08 * dt);

      // Wet cools hot bodies (evaporative cooling) and suppresses burning
      if (b.wet > 1 && b.temp > 60) {
        const boil = Math.min(b.wet, (b.temp - 60) * 0.15 * dt);
        b.wet -= boil;
        b.temp -= boil * 2.5;
        b.burning = Math.max(0, b.burning - boil * 1.5);
      }

      // Frost chills toward -30 C
      if (b.frost > 1) {
        b.temp = Math.max(-180, b.temp - b.frost * 0.35 * dt);
        b.frost *= Math.exp(-0.18 * dt);
      }

      // 1. Ice melting when temp > 80
      if (b.mat === 'ice' && b.temp > b.meltingPoint) {
        const excess = b.temp - b.meltingPoint;
        const shrink = excess * 0.0028 * dt;
        const newR = b.r - shrink;
        if (newR < 0.09) {
          b.alive = false;
          this.melted++;
          this.reactionCount++;
          this.pushCallout(b.x, b.y + b.r, 'MELT!', '#38bdf8');
          // Splash melted water onto nearby bodies
          for (const other of this.live()) {
            const d = Math.hypot(other.x - b.x, other.y - b.y);
            if (d <= 2.6 + other.r) {
              other.wet = clamp(other.wet + 40, 0, 100);
              other.temp = clamp(other.temp - 35, -180, 1600);
            }
          }
          continue;
        } else {
          if (excess > 20) this.pushCallout(b.x, b.y + b.r, 'MELT!', '#38bdf8', 1.2);
          const ratio = newR / b.r;
          b.r = newR;
          b.m = Math.max(0.25, b.m * ratio * ratio);
          b.integrity = Math.min(b.integrity, b.maxIntegrity * ratio);
          b.wet = clamp(b.wet + excess * 0.25 * dt, 0, 100);
        }
      }

      // 2. Powder keg detonation (temp > 150 or charge > 40)
      if (b.mat === 'powder_keg' && (b.temp > 150 || b.charge > 40)) {
        this.detonateKeg(b);
        continue;
      }

      // 3. Oil barrel & wood (or oiled bodies) ignition when temp > 180
      if ((b.flammability > 0.3 || b.oiled > 15) && b.temp > 180) {
        const wasBurning = b.burning > 5;
        const fuel = Math.max(b.flammability, b.oiled * 0.012);
        b.burning = clamp(b.burning + 35 * fuel * dt, 0, 100);
        if (!wasBurning && b.burning > 5) {
          this.pushCallout(b.x, b.y + b.r, 'IGNITE!', '#ff7a1a');
        }
      }
      if (b.burning > 2) {
        const fuel = Math.max(0.5, b.flammability + b.oiled * 0.015);
        b.temp = clamp(b.temp + 28 * fuel * dt, -180, 1600);
        b.oiled = Math.max(0, b.oiled - 8 * dt);
        this.applyDamageToBody(b, b.burning * 0.45 * fuel * dt, b.x, b.y);
        if (!b.alive) continue;
        // Radiate heat to close neighbors
        for (const other of this.live()) {
          if (other.id === b.id) continue;
          const d = Math.hypot(other.x - b.x, other.y - b.y);
          if (d <= b.r + other.r + 1.8) {
            other.temp = clamp(other.temp + b.burning * 0.35 * dt, -180, 1600);
          }
        }
        if (b.mat === 'oil_barrel' && b.temp > 260) {
          this.burstOilBarrel(b);
          continue;
        }
      }

      // 4. Acid corrosion steadily eats integrity & self-consumes honestly
      if (b.acidCoat > 0.5) {
        const eat = b.acidCoat * 1.45 * dt;
        this.applyDamageToBody(b, eat, b.x, b.y);
        if (!b.alive) continue;
        b.acidCoat = Math.max(0, b.acidCoat * Math.exp(-0.22 * dt) - 1.5 * dt);
      }

      // 5. High-temp structural thermal stress on stone/metal/slime
      if (Number.isFinite(b.meltingPoint) && b.mat !== 'ice' && b.temp > b.meltingPoint * 0.55) {
        const over = b.temp - b.meltingPoint * 0.55;
        this.applyDamageToBody(b, over * 0.8 * dt, b.x, b.y);
        if (!b.alive) continue;
      }

      // Decay residual coatings
      b.burning *= Math.exp(-0.22 * dt);
      b.wet *= Math.exp(-0.07 * dt);
      b.oiled *= Math.exp(-0.04 * dt);
      b.blood *= Math.exp(-0.07 * dt);
      b.poison *= Math.exp(-0.09 * dt);
      b.charge *= Math.exp(-0.55 * dt);
    }
  }

  private interceptBarriersAt(
    x: number,
    y: number,
    radius: number,
    budget: number,
    ignoreBodyId?: number,
    dmgScale = 1.0,
  ): number {
    if (!(budget > 0) || !(dmgScale > 0)) return 0;
    let used = 0;
    for (const bar of [...this.barriers.values()]) {
      if (used >= budget) break;
      if (bar.entityId !== undefined && ignoreBodyId !== undefined && bar.entityId === ignoreBodyId) {
        continue;
      }
      const hit =
        bar.x2 !== undefined && bar.y2 !== undefined
          ? barrierDistRigid(bar, x, y) <= Math.max(0.2, bar.radius) + Math.max(0.5, radius)
          : bar.locus?.shape?.kind === 'cone'
            ? pointInConeSectorRigid(bar, x, y, radius + 0.2, 0.12)
            : isNonDiskShape(bar.locus) && bar.locus
              ? pointInSpatialLocus([x, y, 0], bar.locus, 2, radius + 0.2).inside
              : Math.hypot(bar.x - x, bar.y - y) <= bar.radius + radius + 0.2;
      if (!hit) continue;
      const res = this.damageBarrier(bar.id, (budget - used) * dmgScale);
      used += Math.min(budget - used, res.absorbed / dmgScale);
    }
    return Math.min(budget, used);
  }

  /* ----------------------------------------------------------------------- */
  /* Adapter Operations (Strictly Honest Absorption)                         */
  /* ----------------------------------------------------------------------- */

  applyMeasure(
    x: number,
    y: number,
    radius: number,
    measure: string,
    amount: number,
    opts: RigidMeasureOpts = {},
  ): { absorbed: number; hitBodies: number[]; reactions: number } {
    const m = normalizeMeasure(measure);
    if (!(amount > 0) || !Number.isFinite(amount) || !SUPPORTED_MEASURES.has(m)) {
      return { absorbed: 0, hitBodies: [], reactions: 0 };
    }

    const r = Math.max(0.25, radius);
    const falloff = Math.max(0, opts.falloff ?? 0.5);
    const hitBodies: number[] = [];
    const reactionsBefore = this.reactionCount;

    const targets = this.live()
      .filter((b) => b.id !== opts.ignoreBodyId)
      .map((b) => ({ b, d: Math.hypot(b.x - x, b.y - y) }))
      .filter(({ b, d }) => d <= r + b.r)
      .sort((a, b) => a.d - b.d);

    const distributeTo = (list: typeof targets, budget: number): number[] => {
      if (list.length === 0 || budget <= 0) return [];
      const ws = list.map(({ d }) => Math.max(0.15, Math.pow(clamp(1 - d / (r + 0.5), 0.1, 1), falloff)));
      const sum = ws.reduce((a, b) => a + b, 0) || 1;
      return ws.map((w) => (budget * w) / sum);
    };

    const done = (absorbed: number) => ({
      absorbed: Math.min(amount, Math.max(0, absorbed)),
      hitBodies,
      reactions: Math.max(0, this.reactionCount - reactionsBefore),
    });

    // 1. Direct Damage
    if (m === 'damage') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, opts.ignoreBodyId, 1.5);
      const scale = 6.5;
      const remBodies = Math.max(0, amount - absorbed);
      if (remBodies > 0 && targets.length > 0) {
        const shares = distributeTo(targets, remBodies);
        targets.forEach(({ b }, i) => {
          const s = shares[i]!;
          const used = this.applyDamageToBody(b, s * scale, x, y) / scale;
          if (used > 0) {
            absorbed += Math.min(s, used);
            hitBodies.push(b.id);
          }
        });
      }
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0) {
        absorbed += this.interceptBarriersAt(x, y, r, rem, opts.ignoreBodyId, scale);
      }
      return done(absorbed);
    }

    // 2. Cohesion (honest integrity repair -- 0 absorbed if all targets at maxIntegrity!)
    if (m === 'cohesion') {
      let absorbed = 0;
      const repairScale = 8.0;
      const damaged = targets.filter(({ b }) => b.integrity < b.maxIntegrity);
      const shares = distributeTo(damaged, amount);
      damaged.forEach(({ b }, i) => {
        const s = shares[i]!;
        const room = b.maxIntegrity - b.integrity;
        const mend = Math.min(room, s * repairScale);
        b.integrity += mend;
        if (mend > 0) {
          absorbed += mend / repairScale;
          hitBodies.push(b.id);
        }
      });
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0) {
        for (const bar of this.barriers.values()) {
          if (absorbed >= amount) break;
          if (bar.hp >= bar.maxHp) continue;
          if (barrierDistRigid(bar, x, y) <= r + bar.radius) {
            const room = bar.maxHp - bar.hp;
            const addHp = Math.min(room, (amount - absorbed) * repairScale);
            bar.hp += addHp;
            if (bar.entityId !== undefined) {
              const owner = this.getBody(bar.entityId);
              if (owner) this.syncBodyBarrierTotals(owner);
            }
            absorbed += addHp / repairScale;
          }
        }
      }
      return done(absorbed);
    }

    // 3. Mana (recharges active barriers + mild arcane nudge on bodies)
    if (m === 'mana') {
      let absorbed = 0;
      for (const bar of this.barriers.values()) {
        if (absorbed >= amount) break;
        if (bar.hp >= bar.maxHp) continue;
        if (barrierDistRigid(bar, x, y) <= r + bar.radius) {
          const addHp = Math.min(bar.maxHp - bar.hp, amount - absorbed);
          bar.hp += addHp;
          if (bar.entityId !== undefined) {
            const owner = this.getBody(bar.entityId);
            if (owner) this.syncBodyBarrierTotals(owner);
          }
          absorbed += addHp;
        }
      }
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0 && targets.length > 0) {
        const shares = distributeTo(targets, rem);
        targets.forEach(({ b }, i) => {
          const s = shares[i]!;
          if (!b.fixed && b.anchored < 0.9) {
            const dv = Math.sqrt((2 * s * 6) / Math.max(0.5, b.m));
            const dx = opts.dirX ?? b.x - x;
            const dy = opts.dirY ?? b.y - y;
            const dl = Math.hypot(dx, dy);
            b.vx = clamp(b.vx + (dl > 1e-5 ? dx / dl : 0) * dv, -MAX_SPEED, MAX_SPEED);
            b.vy = clamp(b.vy + (dl > 1e-5 ? dy / dl : 1) * dv, -MAX_SPEED, MAX_SPEED);
            absorbed += s * 0.65;
            hitBodies.push(b.id);
          }
        });
      }
      return done(absorbed);
    }

    // 4. Kinetic (barriers intercept first + real velocity impulses)
    if (m === 'kinetic') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, opts.ignoreBodyId, 1.0);
      const rem = Math.max(0, amount - absorbed);
      const movable = targets.filter(({ b }) => !b.fixed);
      if (rem > 0 && movable.length > 0) {
        const shares = distributeTo(movable, rem);
        movable.forEach(({ b }, i) => {
          const s = shares[i]!;
          const dx = opts.dirX !== undefined ? opts.dirX : b.x - x;
          const dy = opts.dirY !== undefined ? opts.dirY : b.y - y;
          const dl = Math.hypot(dx, dy);
          const nx = dl > 1e-5 ? dx / dl : 0;
          const ny = dl > 1e-5 ? dy / dl : 1;
          const dv = Math.sqrt((2 * s * 18) / Math.max(0.5, b.m)) * (1 - b.anchored * 0.85);
          b.vx = clamp(b.vx + nx * dv, -MAX_SPEED, MAX_SPEED);
          b.vy = clamp(b.vy + ny * dv, -MAX_SPEED, MAX_SPEED);
          absorbed += s * (1 - b.anchored * 0.5);
          hitBodies.push(b.id);
        });
      }
      return done(absorbed);
    }

    // 5. Heat (barriers intercept first + thermodynamics)
    if (m === 'heat') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, opts.ignoreBodyId, 1.0);
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0 && targets.length > 0) {
        const shares = distributeTo(targets, rem);
        targets.forEach(({ b }, i) => {
          const s = shares[i]!;
          const spec = MATERIAL_SPECS[b.mat];
          const cap = Math.max(100, b.m * spec.specificHeat);
          const room = Math.max(0, 1600 - b.temp);
          const dT = Math.min(room, (s * 42000) / cap);
          b.temp += dT;
          b.frost = Math.max(0, b.frost - s * 0.9);
          const used = dT > 0 ? Math.min(s, (dT * cap) / 42000) : 0;
          if (used > 0) {
            absorbed += used;
            hitBodies.push(b.id);
          }
          if (b.mat === 'powder_keg' && b.temp > 150) this.detonateKeg(b);
        });
      }
      return done(absorbed);
    }

    // 6. Frost (barriers intercept first + cooling)
    if (m === 'frost') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, opts.ignoreBodyId, 0.9);
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0 && targets.length > 0) {
        const shares = distributeTo(targets, rem);
        targets.forEach(({ b }, i) => {
          const s = shares[i]!;
          const spec = MATERIAL_SPECS[b.mat];
          const cap = Math.max(100, b.m * spec.specificHeat);
          const room = Math.max(0, b.temp - -180);
          const dT = Math.min(room, (s * 38000) / cap);
          b.temp -= dT;
          const prevF = b.frost;
          b.frost = clamp(b.frost + s * 1.1, 0, 100);
          b.burning = Math.max(0, b.burning - s * 1.2);
          b.vx *= 0.82;
          b.vy *= 0.82;
          const used = Math.min(s, Math.max((dT * cap) / 38000, b.frost - prevF));
          if (used > 0) {
            absorbed += used;
            hitBodies.push(b.id);
          }
        });
      }
      return done(absorbed);
    }

    // 7. Electric (barriers intercept first + shock)
    if (m === 'electric') {
      let absorbed = this.interceptBarriersAt(x, y, r, amount, opts.ignoreBodyId, 1.1);
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0 && targets.length > 0) {
        const shares = distributeTo(targets, rem);
        targets.forEach(({ b }, i) => {
          const s = shares[i]!;
          const cond = Math.max(b.conductivity, b.wet * 0.012, 0.2);
          const prevC = b.charge;
          b.charge = clamp(b.charge + s * (0.9 + cond), 0, 100);
          b.temp = clamp(b.temp + s * 2.4 * cond, -180, 1600);
          const dmgUsed = this.applyDamageToBody(b, s * 4.5 * (0.6 + cond), x, y) / (4.5 * (0.6 + cond));
          const used = Math.min(s, Math.max(dmgUsed, b.charge - prevC));
          if (used > 0) {
            absorbed += used;
            hitBodies.push(b.id);
          }
          if (b.alive && b.mat === 'powder_keg' && b.charge > 40) this.detonateKeg(b);
        });
      }
      return done(absorbed);
    }

    // 8. Radiance
    if (m === 'radiance') {
      let absorbed = 0;
      const shares = distributeTo(targets, amount);
      targets.forEach(({ b }, i) => {
        const s = shares[i]!;
        const prevAcid = b.acidCoat;
        b.acidCoat = Math.max(0, b.acidCoat - s * 1.1);
        const prevT = b.temp;
        b.temp = clamp(b.temp + s * 1.8, -180, 1600);
        const dmgUsed = this.applyDamageToBody(b, s * 3.0, x, y) / 3.0;
        const used = Math.min(s, Math.max(dmgUsed, (prevAcid - b.acidCoat) + (b.temp - prevT) * 0.4));
        if (used > 0) {
          absorbed += used;
          hitBodies.push(b.id);
        }
      });
      return done(absorbed);
    }

    // 9. Coatings & Fluids (`water`, `acid`, `poison`, `blood`, `lava`)
    if (m === 'water' || m === 'acid' || m === 'poison' || m === 'blood' || m === 'lava') {
      let absorbed =
        m === 'acid' || m === 'lava'
          ? this.interceptBarriersAt(x, y, r, amount, opts.ignoreBodyId, 1.0)
          : 0;
      const remAfterBar = Math.max(0, amount - absorbed);
      if (remAfterBar > 0 && targets.length > 0) {
        const shares = distributeTo(targets, remAfterBar);
        targets.forEach(({ b }, i) => {
          const s = shares[i]!;
          let used = 0;
          if (m === 'water') {
            const prevW = b.wet;
            const prevT = b.temp;
            b.wet = clamp(b.wet + s * 1.2, 0, 100);
            b.burning = Math.max(0, b.burning - s * 1.5);
            if (b.temp > AMBIENT_TEMP) {
              b.temp = Math.max(AMBIENT_TEMP, b.temp - s * 3.5);
            }
            used = Math.min(s, (b.wet - prevW) + (prevT - b.temp) * 0.25);
          } else if (m === 'acid') {
            const prevA = b.acidCoat;
            b.acidCoat = clamp(b.acidCoat + s * 1.2, 0, 100);
            const dmgUsed = this.applyDamageToBody(b, s * 5.0, x, y) / 5.0;
            used = Math.min(s, Math.max(dmgUsed, b.acidCoat - prevA));
          } else if (m === 'poison') {
            const prevP = b.poison;
            b.poison = clamp(b.poison + s * 1.1, 0, 100);
            const dmgUsed = this.applyDamageToBody(b, s * 2.5, x, y) / 2.5;
            used = Math.min(s, Math.max(dmgUsed, b.poison - prevP));
          } else if (m === 'blood') {
            const prevB = b.blood;
            b.blood = clamp(b.blood + s * 1.05, 0, 100);
            used = Math.min(s, b.blood - prevB);
          } else if (m === 'lava') {
            const prevT = b.temp;
            b.temp = clamp(b.temp + s * 11, -180, 1600);
            const dmgUsed = this.applyDamageToBody(b, s * 5.5, x, y) / 5.5;
            used = Math.min(s, Math.max(dmgUsed, (b.temp - prevT) * 0.1));
          }
          if (used > 0) {
            absorbed += used;
            hitBodies.push(b.id);
          }
        });
      }
      // Lava dropped in open space forms a molten stone slag body
      if (m === 'lava' && amount - absorbed >= 24 && this.live().length < MAX_BODIES) {
        const rem = amount - absorbed;
        const rad = clamp(0.18 + rem * 0.004, 0.18, 0.55);
        const slag = this.spawnBody(x, Math.max(rad + 0.05, y), rad, 'stone', { temp: 850 });
        hitBodies.push(slag.id);
        absorbed += Math.min(rem, 32);
      }
      return done(absorbed);
    }

    // 10. Solid & barrel/keg materials (`stone`, `wood`, `metal`, `ice`, `slime`, `oil`, `gunpowder`)
    const spawnMat = measureToRigidMat(m);
    if (spawnMat) {
      let absorbed = 0;
      // Oil / ice / slime also coat existing bodies first if present
      if ((m === 'oil' || m === 'ice' || m === 'slime') && targets.length > 0) {
        const shares = distributeTo(targets, amount * 0.6);
        targets.forEach(({ b }, i) => {
          const s = shares[i]!;
          let used = 0;
          if (m === 'oil') {
            const prev = b.oiled;
            b.oiled = clamp(b.oiled + s * 1.2, 0, 100);
            used = Math.min(s, b.oiled - prev);
          } else if (m === 'ice') {
            const prevF = b.frost;
            b.frost = clamp(b.frost + s * 1.1, 0, 100);
            b.temp = clamp(b.temp - s * 3.0, -180, 1600);
            used = Math.min(s, b.frost - prevF);
          } else if (m === 'slime') {
            b.vx *= 0.65;
            b.vy *= 0.65;
            b.restitution = clamp(b.restitution + 0.12, 0.1, 0.9);
            used = s * 0.6;
          }
          if (used > 0) {
            absorbed += used;
            hitBodies.push(b.id);
          }
        });
      }

      const rem = amount - absorbed;
      const minCost = 14;
      if (rem >= minCost && this.live().length < MAX_BODIES) {
        const cost = Math.min(rem, 42);
        const rad = clamp(0.18 + cost * 0.006, 0.18, 0.62);
        const spawned = this.spawnBody(x, Math.max(rad + 0.05, y), rad, spawnMat, {
          vx: (opts.dirX ?? 0) * 2.5,
          vy: (opts.dirY ?? 0) * 2.5,
        });
        hitBodies.push(spawned.id);
        absorbed += cost;
      }
      return done(absorbed);
    }

    return done(0);
  }

  transmuteBody(
    x: number,
    y: number,
    radius: number,
    targetMat: RigidMaterial | string,
    budget: number,
  ): { absorbed: number; converted: number } {
    const normTarget = normalizeMeasure(targetMat);
    if (!(budget > 0) || !(radius > 0)) return { absorbed: 0, converted: 0 };

    if (normTarget === 'acid') {
      const targets = this.live()
        .filter((b) => b.acidCoat < 95 && Math.hypot(b.x - x, b.y - y) <= radius + b.r)
        .sort((a, b) => Math.hypot(a.x - x, a.y - y) - Math.hypot(b.x - x, b.y - y));
      const costPerBody = 22;
      let absorbed = 0;
      let converted = 0;
      for (const b of targets) {
        if (absorbed + costPerBody * 0.4 > budget) break;
        if (!b.alive) continue;
        const spent = Math.min(costPerBody, budget - absorbed);
        b.acidCoat = clamp(b.acidCoat + 70, 0, 100);
        b.wet = Math.max(0, b.wet - 40);
        b.oiled = Math.max(0, b.oiled - 40);
        b.vulnerability = Math.max(b.vulnerability, 1 + b.acidCoat * 0.015);
        this.applyDamageToBody(b, spent * 1.6, x, y);
        this.reactionCount++;
        this.pushCallout(b.x, b.y + b.r, 'CORRODE!', '#a3e635');
        absorbed += spent;
        converted++;
      }
      return { absorbed: Math.min(budget, absorbed), converted };
    }

    if (normTarget === 'water') {
      const targets = this.live()
        .filter((b) => (b.wet < 95 || b.mat === 'ice' || b.burning > 5) && Math.hypot(b.x - x, b.y - y) <= radius + b.r)
        .sort((a, b) => Math.hypot(a.x - x, a.y - y) - Math.hypot(b.x - x, b.y - y));
      const costPerBody = 22;
      let absorbed = 0;
      let converted = 0;
      for (const b of targets) {
        if (absorbed + costPerBody * 0.4 > budget) break;
        if (!b.alive) continue;
        const spent = Math.min(costPerBody, budget - absorbed);
        b.wet = clamp(b.wet + 70, 0, 100);
        b.burning = 0;
        b.oiled = Math.max(0, b.oiled - 40);
        b.frost = Math.max(0, b.frost - 40);
        if (b.mat === 'ice') {
          b.temp = Math.max(b.temp, AMBIENT_TEMP + 10);
        } else if (b.temp > AMBIENT_TEMP) {
          b.temp = Math.max(AMBIENT_TEMP, b.temp - 240);
        }
        this.reactionCount++;
        this.pushCallout(b.x, b.y + b.r, 'DRENCH!', '#38bdf8');
        absorbed += spent;
        converted++;
      }
      return { absorbed: Math.min(budget, absorbed), converted };
    }

    if (normTarget === 'lava') {
      const targets = this.live()
        .filter((b) => (b.temp < 700 || b.mat !== 'stone') && Math.hypot(b.x - x, b.y - y) <= radius + b.r)
        .sort((a, b) => Math.hypot(a.x - x, a.y - y) - Math.hypot(b.x - x, b.y - y));
      const costPerBody = 24;
      let absorbed = 0;
      let converted = 0;
      const stoneSpec = MATERIAL_SPECS.stone;
      for (const b of targets) {
        if (absorbed + costPerBody * 0.4 > budget) break;
        if (!b.alive) continue;
        const spent = Math.min(costPerBody, budget - absorbed);
        if (b.mat === 'powder_keg') {
          b.temp = clamp(b.temp + 420, -180, 1600);
          this.detonateKeg(b);
          absorbed += spent;
          converted++;
          continue;
        }
        if (b.mat !== 'metal' && b.mat !== 'stone') {
          const frac = clamp(b.integrity / Math.max(1, b.maxIntegrity), 0.1, 1);
          const massRatio = stoneSpec.density / Math.max(0.1, b.density);
          b.mat = 'stone';
          b.density = stoneSpec.density;
          b.restitution = stoneSpec.restitution;
          b.friction = stoneSpec.friction;
          b.conductivity = stoneSpec.conductivity;
          b.flammability = stoneSpec.flammability;
          b.meltingPoint = stoneSpec.meltingPoint;
          b.m = Math.max(0.4, b.m * massRatio);
          b.maxIntegrity = Math.max(12, b.m * stoneSpec.integrityPerKg);
          b.integrity = b.maxIntegrity * frac;
        }
        b.temp = clamp(Math.max(b.temp + 420, 850), -180, 1600);
        b.wet = 0;
        b.frost = 0;
        b.burning = clamp(b.burning + 45, 0, 100);
        this.reactionCount++;
        this.pushCallout(b.x, b.y + b.r, 'MOLTEN!', '#f97316');
        absorbed += spent;
        converted++;
      }
      return { absorbed: Math.min(budget, absorbed), converted };
    }

    if (normTarget === 'blood') {
      const targets = this.live()
        .filter((b) => b.blood < 95 && Math.hypot(b.x - x, b.y - y) <= radius + b.r)
        .sort((a, b) => Math.hypot(a.x - x, a.y - y) - Math.hypot(b.x - x, b.y - y));
      const costPerBody = 22;
      let absorbed = 0;
      let converted = 0;
      for (const b of targets) {
        if (absorbed + costPerBody * 0.4 > budget) break;
        if (!b.alive) continue;
        const spent = Math.min(costPerBody, budget - absorbed);
        b.blood = clamp(b.blood + 75, 0, 100);
        b.burning = Math.max(0, b.burning - 35);
        b.oiled = Math.max(0, b.oiled - 30);
        if (b.temp > 200) b.temp = Math.max(AMBIENT_TEMP + 20, b.temp - 350);
        this.reactionCount++;
        this.pushCallout(b.x, b.y + b.r, 'BLOOD!', '#dc2626');
        absorbed += spent;
        converted++;
      }
      return { absorbed: Math.min(budget, absorbed), converted };
    }

    if (normTarget === 'poison') {
      const targets = this.live()
        .filter((b) => b.poison < 95 && Math.hypot(b.x - x, b.y - y) <= radius + b.r)
        .sort((a, b) => Math.hypot(a.x - x, a.y - y) - Math.hypot(b.x - x, b.y - y));
      const costPerBody = 22;
      let absorbed = 0;
      let converted = 0;
      for (const b of targets) {
        if (absorbed + costPerBody * 0.4 > budget) break;
        if (!b.alive) continue;
        const spent = Math.min(costPerBody, budget - absorbed);
        b.poison = clamp(b.poison + 75, 0, 100);
        b.wet = Math.max(0, b.wet - 30);
        b.vulnerability = Math.max(b.vulnerability, 1.2);
        this.applyDamageToBody(b, spent * 0.9, x, y);
        this.reactionCount++;
        this.pushCallout(b.x, b.y + b.r, 'TOXIC!', '#22c55e');
        absorbed += spent;
        converted++;
      }
      return { absorbed: Math.min(budget, absorbed), converted };
    }

    if (normTarget === 'kinetic' || normTarget === 'sand') {
      // Pulverize solid stone/ice/wood bodies into fragile rubble
      const targets = this.live()
        .filter((b) => !b.fixed && Math.hypot(b.x - x, b.y - y) <= radius + b.r)
        .sort((a, b) => Math.hypot(a.x - x, a.y - y) - Math.hypot(b.x - x, b.y - y));
      const costPerBody = 22;
      let absorbed = 0;
      let converted = 0;
      for (const b of targets) {
        if (absorbed + costPerBody * 0.4 > budget) break;
        if (!b.alive) continue;
        const spent = Math.min(costPerBody, budget - absorbed);
        this.applyDamageToBody(b, spent * 6.0, x, y);
        absorbed += spent;
        converted++;
      }
      return { absorbed: Math.min(budget, absorbed), converted };
    }

    const mat = measureToRigidMat(normTarget);
    if (!mat) return { absorbed: 0, converted: 0 };

    const targets = this.live()
      .filter((b) => b.mat !== mat && Math.hypot(b.x - x, b.y - y) <= radius + b.r)
      .sort((a, b) => Math.hypot(a.x - x, a.y - y) - Math.hypot(b.x - x, b.y - y));

    const spec = MATERIAL_SPECS[mat];
    const costPerBody = 25;
    let absorbed = 0;
    let converted = 0;

    for (const b of targets) {
      if (absorbed + costPerBody * 0.4 > budget) break;
      const frac = clamp(b.integrity / Math.max(1, b.maxIntegrity), 0.1, 1);
      const massRatio = spec.density / Math.max(0.1, b.density);
      b.mat = mat;
      b.density = spec.density;
      b.restitution = spec.restitution;
      b.friction = spec.friction;
      b.conductivity = spec.conductivity;
      b.flammability = spec.flammability;
      b.meltingPoint = spec.meltingPoint;
      b.m = Math.max(0.4, b.m * massRatio);
      b.maxIntegrity = Math.max(12, b.m * spec.integrityPerKg);
      b.integrity = b.maxIntegrity * frac;
      if (mat === 'ice') b.temp = Math.min(b.temp, -10);
      const spent = Math.min(costPerBody, budget - absorbed);
      absorbed += spent;
      converted++;
    }
    return { absorbed: Math.min(budget, absorbed), converted };
  }

  excavate(
    x: number,
    y: number,
    radius: number,
    power: number,
    hardness = 1.0,
  ): { absorbed: number; shattered: number; hitPos?: [number, number] } {
    if (!(power > 0) || !(radius > 0)) return { absorbed: 0, shattered: 0 };
    const hScale = Math.max(0.1, hardness);
    const targets = this.live()
      .filter((b) => Math.hypot(b.x - x, b.y - y) <= radius + b.r)
      .sort((a, b) => Math.hypot(a.x - x, a.y - y) - Math.hypot(b.x - x, b.y - y));

    let rem = power;
    let absorbed = 0;
    let shattered = 0;
    let hitPos: [number, number] | undefined;

    for (const b of targets) {
      if (rem <= 1e-6) break;
      const effHard = MATERIAL_SPECS[b.mat].hardness * hScale;
      const dmgBudget = (rem * 9) / effHard;
      const usedDmg = this.applyDamageToBody(b, dmgBudget, x, y);
      const spent = Math.min(rem, (usedDmg * effHard) / 9);
      rem -= spent;
      absorbed += spent;
      if (!hitPos && spent > 0) hitPos = [b.x, b.y];
      if (!b.alive) shattered++;
    }
    return { absorbed: Math.min(power, absorbed), shattered, ...(hitPos ? { hitPos } : {}) };
  }

  dispel(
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
        const cost = Math.max(12, Math.abs(f.strength) * 18);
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
      if (barrierDistRigid(bar, x, y) <= radius + bar.radius) {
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
      const ba = t.aBodyId !== undefined ? this.getBody(t.aBodyId) : undefined;
      const bb = t.bBodyId !== undefined ? this.getBody(t.bBodyId) : undefined;
      const ax = ba ? ba.x : t.ax;
      const ay = ba ? ba.y : t.ay;
      const bx = bb ? bb.x : t.bx;
      const by = bb ? bb.y : t.by;
      const [cx, cy] = closestPointOnSegment(x, y, ax, ay, bx, by);
      if (Math.hypot(x - cx, y - cy) <= radius) {
        this.tethers.delete(tid);
        const spent = Math.min(rem, 15);
        rem -= spent;
        absorbed += spent;
        dispelled++;
      }
    }

    // 4. Cleanse coatings on bodies
    for (const b of this.live()) {
      if (rem <= 1e-6) break;
      if (Math.hypot(b.x - x, b.y - y) > radius + b.r) continue;
      const delta =
        Math.min(b.charge, rem) +
        Math.min(b.acidCoat, rem) +
        Math.min(b.poison, rem) +
        Math.min(b.blood, rem) +
        Math.min(b.burning, rem) +
        Math.min(b.frost, rem);
      if (delta <= 0) continue;
      const take = Math.min(rem, delta);
      const frac = clamp(take / delta, 0, 1);
      b.charge *= 1 - frac;
      b.acidCoat *= 1 - frac;
      b.poison *= 1 - frac;
      b.blood *= 1 - frac;
      b.burning *= 1 - frac;
      b.frost *= 1 - frac;
      rem -= take;
      absorbed += take;
      dispelled++;
    }

    return { absorbed: Math.min(strength, absorbed), dispelled };
  }

  imbue(
    x: number,
    y: number,
    radius: number,
    reagent: string,
    duration: number,
    amount: number,
  ): { absorbed: number; count: number } {
    const m = normalizeMeasure(reagent);
    if (!(amount > 0) || !(duration > 0) || !SUPPORTED_MEASURES.has(m)) {
      return { absorbed: 0, count: 0 };
    }
    const targets = this.live().filter((b) => Math.hypot(b.x - x, b.y - y) <= radius + b.r);
    if (targets.length === 0) return { absorbed: 0, count: 0 };
    const share = amount / targets.length;
    let absorbed = 0;
    let count = 0;
    for (const b of targets) {
      const used = Math.min(share, 45);
      b.imbued = { reagent: m, remaining: duration, strength: used };
      absorbed += used;
      count++;
    }
    return { absorbed: Math.min(amount, absorbed), count };
  }

  catalyze(
    x: number,
    y: number,
    radius: number,
    boost: number,
    amount: number,
  ): { absorbed: number; reactions: number } {
    if (!(amount > 0) || !(radius > 0)) return { absorbed: 0, reactions: 0 };
    const bScale = clamp(boost, 0.4, 3.0);
    let absorbed = 0;
    let reactions = 0;

    for (const b of this.live()) {
      if (absorbed >= amount) break;
      if (Math.hypot(b.x - x, b.y - y) > radius + b.r) continue;
      if (b.mat === 'powder_keg') {
        this.detonateKeg(b);
        absorbed += Math.min(amount - absorbed, 30);
        reactions++;
      } else if (b.mat === 'oil_barrel' || b.oiled > 12 || b.burning > 8) {
        b.temp = clamp(b.temp + 210 * bScale, -180, 1600);
        b.burning = clamp(b.burning + 55 * bScale, 0, 100);
        if (b.mat === 'oil_barrel') this.burstOilBarrel(b);
        absorbed += Math.min(amount - absorbed, 24);
        reactions++;
      } else if (b.charge > 12) {
        const shock = Math.min(amount - absorbed, b.charge * 0.8 * bScale);
        this.applyDamageToBody(b, shock * 4, x, y);
        b.temp = clamp(b.temp + shock * 3, -180, 1600);
        absorbed += shock;
        reactions++;
      } else if (b.acidCoat > 8) {
        const surge = Math.min(amount - absorbed, b.acidCoat * 0.9 * bScale);
        this.applyDamageToBody(b, surge * 5, x, y);
        absorbed += surge;
        reactions++;
      } else if (b.mat === 'ice' && b.temp > 30) {
        b.temp += 90 * bScale;
        absorbed += Math.min(amount - absorbed, 18);
        reactions++;
      }
    }
    this.reactionCount += reactions;
    return { absorbed: Math.min(amount, absorbed), reactions };
  }

  teleportBody(
    bodyId: number,
    targetX: number,
    targetY: number,
  ): { moved: boolean; dist: number; pos: [number, number] } {
    const b = this.getBody(bodyId);
    if (!b || !b.alive || b.fixed) return { moved: false, dist: 0, pos: [b?.x ?? 0, b?.y ?? 0] };
    if (b.anchored >= 0.5) return { moved: false, dist: 0, pos: [b.x, b.y] };
    const nx = clamp(targetX, b.r, this.width - b.r);
    const ny = clamp(targetY, b.r, this.height - b.r);
    const d = Math.hypot(nx - b.x, ny - b.y);
    b.x = nx;
    b.y = ny;
    return { moved: d > 1e-4, dist: d, pos: [b.x, b.y] };
  }

  swapBodies(aId: number, bId: number): { swapped: boolean; dist: number } {
    if (aId === bId) return { swapped: false, dist: 0 };
    const a = this.getBody(aId);
    const b = this.getBody(bId);
    if (!a || !b || !a.alive || !b.alive || a.fixed || b.fixed) {
      return { swapped: false, dist: 0 };
    }
    if (a.anchored >= 0.5 || b.anchored >= 0.5) return { swapped: false, dist: 0 };
    const d = Math.hypot(b.x - a.x, b.y - a.y);
    const ax = a.x;
    const ay = a.y;
    a.x = clamp(b.x, a.r, this.width - a.r);
    a.y = clamp(b.y, a.r, this.height - a.r);
    b.x = clamp(ax, b.r, this.width - b.r);
    b.y = clamp(ay, b.r, this.height - b.r);
    return { swapped: true, dist: d };
  }

  raycast(
    ox: number,
    oy: number,
    dx: number,
    dy: number,
    maxRange: number,
    ignoreBodyId?: number,
  ): RigidRaycastHit | null {
    const len = Math.hypot(dx, dy);
    if (len < 1e-9 || !(maxRange > 0)) return null;
    const ux = dx / len;
    const uy = dy / len;
    let best: RigidRaycastHit | null = null;

    const consider = (hit: RigidRaycastHit): void => {
      if (hit.dist < 0 || hit.dist > maxRange) return;
      if (!best || hit.dist < best.dist) best = hit;
    };

    // World bounds
    if (uy < -1e-9 && oy >= 0) {
      const t = -oy / uy;
      consider({ kind: 'boundary', x: ox + ux * t, y: 0, nx: 0, ny: 1, dist: t });
    }
    if (uy > 1e-9 && oy <= this.height) {
      const t = (this.height - oy) / uy;
      consider({ kind: 'boundary', x: ox + ux * t, y: this.height, nx: 0, ny: -1, dist: t });
    }
    if (ux < -1e-9 && ox >= 0) {
      const t = -ox / ux;
      consider({ kind: 'boundary', x: 0, y: oy + uy * t, nx: 1, ny: 0, dist: t });
    }
    if (ux > 1e-9 && ox <= this.width) {
      const t = (this.width - ox) / ux;
      consider({ kind: 'boundary', x: this.width, y: oy + uy * t, nx: -1, ny: 0, dist: t });
    }

    // Ray-circle helper
    const hitCircle = (
      cx: number,
      cy: number,
      rad: number,
      allowInside: boolean,
    ): { dist: number; nx: number; ny: number } | null => {
      const fx = ox - cx;
      const fy = oy - cy;
      const C = fx * fx + fy * fy - rad * rad;
      if (C <= 0) {
        if (!allowInside) return null;
        const l = Math.hypot(fx, fy) || 1;
        return { dist: 0, nx: fx / l, ny: fy / l };
      }
      const B = 2 * (fx * ux + fy * uy);
      const disc = B * B - 4 * C;
      if (disc < 0) return null;
      const t = (-B - Math.sqrt(disc)) * 0.5;
      if (t < 0) return null;
      const hx = fx + ux * t;
      const hy = fy + uy * t;
      const hl = Math.hypot(hx, hy) || 1;
      return { dist: t, nx: hx / hl, ny: hy / hl };
    };

    // Spatial barriers (circular domes, shaped cones/polygons/rings, and wall segments)
    for (const bar of this.barriers.values()) {
      if (bar.entityId !== undefined && bar.entityId === ignoreBodyId) continue;
      if (bar.x2 === undefined || bar.y2 === undefined) {
        if (isNonDiskShape(bar.locus) && bar.locus) {
          const isCone = bar.locus.shape?.kind === 'cone';
          const isRing = bar.locus.shape?.kind === 'ring';
          const originOut = isRing
            ? Math.hypot(ox - bar.x, oy - bar.y) > bar.radius
            : !pointInBarrierShapeRigid(bar, ox, oy, 0);
          if (!originOut) continue;
          const fx = ox - bar.x;
          const fy = oy - bar.y;
          const B = 2 * (fx * ux + fy * uy);
          const C = fx * fx + fy * fy - (bar.radius + 0.1) * (bar.radius + 0.1);
          const disc = B * B - 4 * C;
          if (disc < 0) continue;
          const sqrtD = Math.sqrt(disc);
          const tEnter = Math.max(0, (-B - sqrtD) * 0.5);
          const tExit = Math.min(maxRange, (-B + sqrtD) * 0.5);
          if (tExit < tEnter) continue;
          const steps = Math.max(1, Math.ceil((tExit - tEnter) / 0.06));
          for (let i = 0; i <= steps; i++) {
            const t = tEnter + ((tExit - tEnter) * i) / steps;
            const px = ox + ux * t;
            const py = oy + uy * t;
            if (isCone && Math.hypot(px - bar.x, py - bar.y) <= 0.2) continue;
            if (pointInBarrierShapeRigid(bar, px, py, 0)) {
              const hx = px - bar.x;
              const hy = py - bar.y;
              const hl = Math.hypot(hx, hy) || 1;
              consider({
                kind: 'barrier',
                x: px,
                y: py,
                nx: hx / hl,
                ny: hy / hl,
                dist: t,
                barrierId: bar.id,
              });
              break;
            }
          }
          continue;
        }
        const res = hitCircle(bar.x, bar.y, bar.radius, false);
        if (res) {
          consider({
            kind: 'barrier',
            x: ox + ux * res.dist,
            y: oy + uy * res.dist,
            nx: res.nx,
            ny: res.ny,
            dist: res.dist,
            barrierId: bar.id,
          });
        }
      } else {
        const sx = bar.x2 - bar.x;
        const sy = bar.y2 - bar.y;
        const denom = ux * sy - uy * sx;
        if (Math.abs(denom) > 1e-9) {
          const qpx = bar.x - ox;
          const qpy = bar.y - oy;
          const t = (qpx * sy - qpy * sx) / denom;
          const u = (qpx * uy - qpy * ux) / denom;
          if (t >= 0 && u >= 0 && u <= 1) {
            const sl = Math.hypot(sx, sy) || 1;
            let nx = -sy / sl;
            let ny = sx / sl;
            if (nx * ux + ny * uy > 0) {
              nx = -nx;
              ny = -ny;
            }
            consider({
              kind: 'barrier',
              x: ox + ux * t,
              y: oy + uy * t,
              nx,
              ny,
              dist: t,
              barrierId: bar.id,
            });
          }
        }
      }
    }

    // Live bodies
    for (const b of this.live()) {
      if (b.id === ignoreBodyId) continue;
      const res = hitCircle(b.x, b.y, b.r, true);
      if (res) {
        consider({
          kind: 'body',
          x: ox + ux * res.dist,
          y: oy + uy * res.dist,
          nx: res.nx,
          ny: res.ny,
          dist: res.dist,
          bodyId: b.id,
        });
      }
    }

    return best;
  }

  querySubstance(x: number, y: number, radius: number, measure: string): number {
    const m = normalizeMeasure(measure);
    if (!(radius > 0)) return 0;
    let total = 0;
    for (const b of this.live()) {
      if (Math.hypot(b.x - x, b.y - y) > radius + b.r) continue;
      switch (m) {
        case 'stone':
        case 'wood':
        case 'metal':
        case 'ice':
          if (b.mat === m) total += b.m;
          break;
        case 'oil':
          total += b.oiled + (b.mat === 'oil_barrel' ? 80 : 0);
          break;
        case 'gunpowder':
          if (b.mat === 'powder_keg') total += 100;
          break;
        case 'slime':
          if (b.mat === 'slime_cube') total += b.m;
          break;
        case 'water':
          total += b.wet;
          break;
        case 'blood':
          total += b.blood;
          break;
        case 'poison':
          total += b.poison;
          break;
        case 'acid':
          total += b.acidCoat;
          break;
        case 'heat':
        case 'lava':
          total += Math.max(0, b.temp - AMBIENT_TEMP) + b.burning;
          break;
        case 'frost':
          total += Math.max(0, AMBIENT_TEMP - b.temp) + b.frost;
          break;
        case 'electric':
          total += b.charge + (b.mat === 'metal' ? 15 : 0);
          break;
        case 'kinetic':
          total += 0.5 * b.m * (b.vx * b.vx + b.vy * b.vy);
          break;
        case 'cohesion':
          total += b.maxIntegrity - b.integrity;
          break;
        case 'damage':
          total += b.integrity;
          break;
        case 'mana':
          total += b.barrierHp;
          break;
        default:
          break;
      }
    }
    return total;
  }

  metrics(): Record<string, number> {
    const intact = this.live();
    let barrierHp = 0;
    for (const bar of this.barriers.values()) barrierHp += bar.hp;
    return {
      bodiesIntact: intact.length,
      bodiesBroken: this.broken,
      totalIntegrity: intact.reduce((s, b) => s + b.integrity, 0),
      totalKinetic: intact.reduce((s, b) => s + 0.5 * b.m * (b.vx * b.vx + b.vy * b.vy), 0),
      meanTemp: intact.length ? intact.reduce((s, b) => s + b.temp, 0) / intact.length : AMBIENT_TEMP,
      totalCharge: intact.reduce((s, b) => s + b.charge, 0),
      totalAcid: intact.reduce((s, b) => s + b.acidCoat, 0),
      detonations: this.detonations,
      melted: this.melted,
      reactions: this.reactionCount,
      activeBarriers: this.barriers.size,
      totalBarrierHp: barrierHp,
      barriersBroken: this.barriersBrokenCount,
      activeFields: this.fields.size,
      activeTethers: this.tethers.size,
    };
  }
}
