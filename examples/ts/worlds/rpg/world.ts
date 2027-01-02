/**
 * Top-Down 2D Tactical Alchemy & Combat Arena (`worlds/rpg/world.ts`).
 *
 * Authentic world simulation backing OGMR v1.0.0:
 * - Typed ground surfaces (water, oil, ice, fire, acid, poison, lava, slime, gunpowder, blood)
 *   and destructible multi-material walls (stone, wood, metal, ice).
 * - Rich entities with armor, melee combat AI, stealth/cloak aggro visibility, coatings,
 *   and real energy barriers that intercept damage and record broken channel IDs.
 * - Persistent spatial force/status fields (attract, repel, vortex, levitate, accelerate,
 *   damp, weaken, anchor, cloak) and Hooke's-law spring tethers.
 * - Real elemental & alchemical reactions (oil ignition, gunpowder detonation, wet electric
 *   chain shock, wet deep-freeze, lava+water stone quench, acid corrosion).
 * - Strictly honest absorption accounting (zero fake absorption on overkill, full HP,
 *   saturated cells, or unsupported measures).
 */
import type { SpatialLocusData } from '../../kits/locus.ts';
import { pointInSpatialLocus } from '../../kits/physical-shapes.ts';
import { clamp } from '../../kits/util.ts';

export const TILE = 1; // metres per tile

export type SurfaceKind =
  | 'water'
  | 'oil'
  | 'ice'
  | 'fire'
  | 'acid'
  | 'poison'
  | 'lava'
  | 'slime'
  | 'gunpowder'
  | 'blood';

export interface GroundSurface {
  kind: SurfaceKind;
  amount: number;
  ttl: number;
}

export type WallMaterial = 'stone' | 'wood' | 'metal' | 'ice';

export interface RpgWall {
  hp: number;
  maxHp: number;
  mat: WallMaterial;
}

export type RpgTeam = 'player' | 'enemy' | 'ally';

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

export interface EntityBarrier {
  channelId: number;
  hp: number;
  maxHp: number;
  element: string;
  radius: number;
}

export interface SpatialBarrier {
  id: number;
  channelId: number;
  x: number;
  y: number;
  radius: number;
  hp: number;
  maxHp: number;
  element: string;
  entityId?: number;
  sourceId?: number;
  sourceTag?: string;
  runId?: number;
  team?: RpgTeam;
  x2?: number;
  y2?: number;
  offsetX?: number;
  offsetY?: number;
  offsetX2?: number;
  offsetY2?: number;
  locus?: SpatialLocusData;
}

export interface RpgField {
  id: number;
  kind: FieldKind;
  x: number;
  y: number;
  radius: number;
  innerRadius?: number;
  strength: number;
  entityId?: number;
  sourceId?: number;
  team?: RpgTeam;
  teamFilter?: RpgTeam;
  locus?: SpatialLocusData;
}

export interface ReactionCallout {
  x: number;
  y: number;
  text: string;
  color: string;
  ttl: number;
}

export interface RpgDispelOpts {
  sourceId?: number;
  sourceTeam?: RpgTeam;
}

export interface RpgTether {
  id: number;
  aEntityId?: number;
  ax: number;
  ay: number;
  bEntityId?: number;
  bx: number;
  by: number;
  restLength: number;
  stiffness: number;
  damping: number;
}

export interface RpgReactionEvent {
  t: number;
  kind: string;
  x: number;
  y: number;
  intensity: number;
}

export interface RpgRaycastHit {
  kind: 'wall' | 'entity' | 'barrier';
  x: number;
  y: number;
  nx: number;
  ny: number;
  dist: number;
  entityId?: number;
  barrierId?: number;
  tile?: [number, number];
}

export interface RpgMeasureOpts {
  radius?: number;
  dirX?: number;
  dirY?: number;
  sourceEntityId?: number;
  sourceTeam?: RpgTeam;
  falloff?: number;
  ignoreEntityId?: number;
  locus?: SpatialLocusData;
}

export interface RpgCatalyzeOpts {
  ignoreEntityId?: number;
  locus?: SpatialLocusData;
}

export type StatField =
  | 'burning'
  | 'frozen'
  | 'fear'
  | 'wet'
  | 'oiled'
  | 'charged'
  | 'poisoned'
  | 'corroded'
  | 'slimed'
  | 'bleeding'
  | 'gunpowdered';

export interface StatusRule {
  name: string;
  field: StatField;
  threshold: number;
  above: boolean;
}

export const DEFAULT_STATUS_RULES: readonly StatusRule[] = [
  { name: 'burning', field: 'burning', threshold: 8, above: true },
  { name: 'frozen', field: 'frozen', threshold: 25, above: true },
  { name: 'afraid', field: 'fear', threshold: 0.5, above: true },
  { name: 'wet', field: 'wet', threshold: 10, above: true },
  { name: 'oiled', field: 'oiled', threshold: 10, above: true },
  { name: 'charged', field: 'charged', threshold: 10, above: true },
  { name: 'poisoned', field: 'poisoned', threshold: 8, above: true },
  { name: 'corroded', field: 'corroded', threshold: 8, above: true },
  { name: 'slimed', field: 'slimed', threshold: 10, above: true },
  { name: 'bleeding', field: 'bleeding', threshold: 8, above: true },
  { name: 'gunpowdered', field: 'gunpowdered', threshold: 10, above: true },
];

export interface EntityImbue {
  reagent: string;
  remaining: number;
  strength: number;
}

export interface RpgEntity {
  id: number;
  name: string;
  x: number;
  y: number;
  vx: number;
  vy: number;
  walkX: number;
  walkY: number;
  radius: number;
  mass: number;
  hp: number;
  maxHp: number;
  team: RpgTeam;
  speed: number;
  armor: number;
  maxArmor: number;
  meleeCooldown: number;
  meleeDamage: number;
  meleeRange: number;
  barriers: Map<number, EntityBarrier>;
  wet: number;
  oiled: number;
  burning: number;
  frozen: number;
  charged: number;
  poisoned: number;
  corroded: number;
  slimed: number;
  bleeding: number;
  gunpowdered: number;
  fear: number;
  cloaked: number;
  anchored: number;
  vulnerability: number;
  levitating: boolean;
  haste: Map<number, number>;
  slow: Map<number, number>;
  statuses: Set<string>;
  goal: { x: number; y: number } | null;
  imbued: EntityImbue | null;
}

/** Alias retained for clean interoperability. */
export type Entity = RpgEntity;

export interface AddEntityOpts {
  team?: RpgTeam;
  speed?: number;
  armor?: number;
  radius?: number;
  mass?: number;
  meleeDamage?: number;
  meleeRange?: number;
}

const WALL_DEFAULTS: Record<WallMaterial, { hp: number; hardness: number; conductive: boolean; flammable: boolean }> = {
  stone: { hp: 220, hardness: 1.0, conductive: false, flammable: false },
  wood: { hp: 110, hardness: 0.5, conductive: false, flammable: true },
  metal: { hp: 320, hardness: 1.5, conductive: true, flammable: false },
  ice: { hp: 90, hardness: 0.4, conductive: false, flammable: false },
};

const SURFACE_DEFAULT_TTL: Record<SurfaceKind, number> = {
  water: 28,
  oil: 32,
  ice: 24,
  fire: 7,
  acid: 16,
  poison: 18,
  lava: 20,
  slime: 26,
  gunpowder: 40,
  blood: 30,
};

const MAX_SURFACE_AMOUNT = 100;
const MAX_REACTIONS_LOG = 160;
const MAX_ENTITIES = 64;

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
  'fear',
]);

const SURFACE_SET = new Set<string>([
  'water',
  'oil',
  'ice',
  'fire',
  'acid',
  'poison',
  'lava',
  'slime',
  'gunpowder',
  'blood',
]);

const WALL_SET = new Set<string>(['stone', 'wood', 'metal', 'ice']);

function tileKey(tx: number, ty: number): string {
  return `${tx},${ty}`;
}

function parseTileKey(k: string): [number, number] {
  const comma = k.indexOf(',');
  return [Number(k.slice(0, comma)), Number(k.slice(comma + 1))];
}

function normalizeMeasure(measure: string): string {
  if (measure === 'electricity') return 'electric';
  return measure;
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

function isFriendlyRpgTeam(srcTeam: RpgTeam | undefined, targetTeam: RpgTeam): boolean {
  if (srcTeam === undefined) return true;
  return srcTeam === 'enemy' ? targetTeam === 'enemy' : targetTeam === 'player' || targetTeam === 'ally';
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

function pointInConeSector(
  bar: SpatialBarrier,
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
  if (d > shape.range / TILE + radiusPad + 1e-6) return false;
  if (d <= 0.15) return false;
  const fx = bar.locus.forward[0];
  const fy = bar.locus.forward[1];
  const fl = Math.hypot(fx, fy) || 1;
  const cosTheta = clamp((dx * (fx / fl) + dy * (fy / fl)) / d, -1, 1);
  const halfAngle = clamp(shape.angle * 0.5, 0, Math.PI);
  return Math.acos(cosTheta) <= halfAngle + angleTol;
}

function pointInBarrierShape(bar: SpatialBarrier, x: number, y: number, pad = 0): boolean {
  if (bar.x2 !== undefined && bar.y2 !== undefined) {
    return pointToSegmentDist(x, y, bar.x, bar.y, bar.x2, bar.y2) <= Math.max(0.18, bar.radius) + pad;
  }
  if (bar.locus?.shape?.kind === 'cone') {
    return pointInConeSector(bar, x, y, pad, pad > 0 ? 0.12 : 0.02);
  }
  if (isNonDiskShape(bar.locus) && bar.locus) {
    return pointInSpatialLocus([x * TILE, y * TILE, 0], bar.locus, 2, pad * TILE).inside;
  }
  return Math.hypot(x - bar.x, y - bar.y) <= bar.radius + pad;
}

function barrierDist(bar: SpatialBarrier, x: number, y: number): number {
  if (bar.x2 !== undefined && bar.y2 !== undefined) {
    return pointToSegmentDist(x, y, bar.x, bar.y, bar.x2, bar.y2);
  }
  return Math.hypot(bar.x - x, bar.y - y);
}

function segmentsIntersect2D(
  ax: number,
  ay: number,
  bx: number,
  by: number,
  cx: number,
  cy: number,
  dx: number,
  dy: number,
): boolean {
  const cross = (ux: number, uy: number, vx: number, vy: number, wx: number, wy: number) =>
    (vx - ux) * (wy - uy) - (vy - uy) * (wx - ux);
  const onSeg = (ux: number, uy: number, vx: number, vy: number, px: number, py: number) =>
    px >= Math.min(ux, vx) - 1e-9 &&
    px <= Math.max(ux, vx) + 1e-9 &&
    py >= Math.min(uy, vy) - 1e-9 &&
    py <= Math.max(uy, vy) + 1e-9;

  const d1 = cross(cx, cy, dx, dy, ax, ay);
  const d2 = cross(cx, cy, dx, dy, bx, by);
  const d3 = cross(ax, ay, bx, by, cx, cy);
  const d4 = cross(ax, ay, bx, by, dx, dy);

  if (((d1 > 0 && d2 < 0) || (d1 < 0 && d2 > 0)) && ((d3 > 0 && d4 < 0) || (d3 < 0 && d4 > 0))) {
    return true;
  }
  if (Math.abs(d1) <= 1e-9 && onSeg(cx, cy, dx, dy, ax, ay)) return true;
  if (Math.abs(d2) <= 1e-9 && onSeg(cx, cy, dx, dy, bx, by)) return true;
  if (Math.abs(d3) <= 1e-9 && onSeg(ax, ay, bx, by, cx, cy)) return true;
  if (Math.abs(d4) <= 1e-9 && onSeg(ax, ay, bx, by, dx, dy)) return true;
  return false;
}

function segmentToSegmentDist(
  ax: number,
  ay: number,
  bx: number,
  by: number,
  cx: number,
  cy: number,
  dx: number,
  dy: number,
): number {
  if (segmentsIntersect2D(ax, ay, bx, by, cx, cy, dx, dy)) return 0;
  return Math.min(
    pointToSegmentDist(ax, ay, cx, cy, dx, dy),
    pointToSegmentDist(bx, by, cx, cy, dx, dy),
    pointToSegmentDist(cx, cy, ax, ay, bx, by),
    pointToSegmentDist(dx, dy, ax, ay, bx, by),
  );
}

export class RpgWorld {
  readonly w: number;
  readonly h: number;
  readonly walls = new Map<string, RpgWall>();
  readonly surfaces = new Map<string, GroundSurface>();
  readonly entities: RpgEntity[] = [];
  readonly fields = new Map<number, RpgField>();
  readonly barriers = new Map<number, SpatialBarrier>();
  readonly tethers = new Map<number, RpgTether>();
  readonly brokenBarriers: number[] = [];
  readonly reactions: RpgReactionEvent[] = [];
  readonly reactionLog: ReactionCallout[] = [];
  readonly predicates: StatusRule[];
  t = 0;
  reactionCount = 0;
  meleeHits = 0;
  barriersBrokenCount = 0;
  private nextId = 1;
  private reactionDepth = 0;

  constructor(w = 24, h = 16, rules?: readonly StatusRule[]) {
    this.w = Math.max(4, Math.floor(w));
    this.h = Math.max(4, Math.floor(h));
    this.predicates =
      rules && rules.length
        ? rules.map((r) => ({ ...r }))
        : DEFAULT_STATUS_RULES.map((r) => ({ ...r }));
  }

  get caster(): RpgEntity | undefined {
    return this.entities.find((e) => e.team === 'player' || e.name === 'caster');
  }

  get goblins(): RpgEntity[] {
    return this.entities.filter((e) => e.team === 'enemy');
  }

  get allies(): RpgEntity[] {
    return this.entities.filter((e) => e.team === 'ally');
  }

  /** Compatibility view of water surface tile keys. */
  get water(): Set<string> {
    const out = new Set<string>();
    for (const [k, s] of this.surfaces) {
      if (s.kind === 'water' && s.amount > 0) out.add(k);
    }
    return out;
  }

  insideTile(tx: number, ty: number): boolean {
    return tx >= 0 && ty >= 0 && tx < this.w && ty < this.h;
  }

  getEntity(id: number): RpgEntity | undefined {
    return this.entities.find((e) => e.id === id);
  }

  addEntity(
    name: string,
    x: number,
    y: number,
    hp = 100,
    goal: { x: number; y: number } | null = null,
    opts: AddEntityOpts = {},
  ): RpgEntity {
    const team: RpgTeam =
      opts.team ??
      (name === 'caster' ? 'player' : name === 'goblin' || name === 'enemy' ? 'enemy' : 'ally');
    const maxHp = Math.max(1, hp);
    const defaultArmor = team === 'player' ? 10 : team === 'ally' ? 12 : 6;
    const armor = Math.max(0, opts.armor ?? defaultArmor);
    const e: RpgEntity = {
      id: this.nextId++,
      name,
      x: clamp(x, 0.5, this.w - 0.5),
      y: clamp(y, 0.5, this.h - 0.5),
      vx: 0,
      vy: 0,
      walkX: 0,
      walkY: 0,
      radius: opts.radius ?? 0.4,
      mass: opts.mass ?? 80,
      hp: maxHp,
      maxHp,
      team,
      speed: opts.speed ?? (team === 'enemy' ? 1.4 : 2.2),
      armor,
      maxArmor: armor,
      meleeCooldown: 0,
      meleeDamage: opts.meleeDamage ?? (team === 'enemy' ? 14 : 16),
      meleeRange: opts.meleeRange ?? 0.55,
      barriers: new Map(),
      wet: 0,
      oiled: 0,
      burning: 0,
      frozen: 0,
      charged: 0,
      poisoned: 0,
      corroded: 0,
      slimed: 0,
      bleeding: 0,
      gunpowdered: 0,
      fear: 0,
      cloaked: 0,
      anchored: 0,
      vulnerability: 1,
      levitating: false,
      haste: new Map(),
      slow: new Map(),
      statuses: new Set(),
      goal,
      imbued: null,
    };
    this.entities.push(e);
    return e;
  }

  addWall(x: number, y: number, hp?: number, mat: WallMaterial = 'stone'): void {
    this.buildWall(x, y, mat, hp);
  }

  buildWall(x: number, y: number, mat: WallMaterial = 'stone', hp?: number): void {
    const tx = Math.floor(x);
    const ty = Math.floor(y);
    if (!this.insideTile(tx, ty)) return;
    const def = WALL_DEFAULTS[mat];
    const maxHp = Math.max(1, hp ?? def.hp);
    const k = tileKey(tx, ty);
    this.walls.set(k, { hp: maxHp, maxHp, mat });
    this.surfaces.delete(k);
  }

  setSurface(
    x: number,
    y: number,
    kind: SurfaceKind,
    amount = 60,
    ttl?: number,
  ): number {
    const tx = Math.floor(x);
    const ty = Math.floor(y);
    if (!this.insideTile(tx, ty)) return 0;
    const k = tileKey(tx, ty);
    if (this.isWall(tx + 0.5, ty + 0.5)) return 0;
    const addAmt = clamp(amount, 0, MAX_SURFACE_AMOUNT);
    if (addAmt <= 0) return 0;

    const existing = this.surfaces.get(k);
    if (existing) {
      // Immediate cross-surface reactions on placement
      if (
        (existing.kind === 'water' && kind === 'lava') ||
        (existing.kind === 'lava' && kind === 'water')
      ) {
        this.surfaces.delete(k);
        this.quenchLavaWaterAt(tx, ty);
        return addAmt;
      }
      if (
        (existing.kind === 'oil' && (kind === 'fire' || kind === 'lava')) ||
        ((existing.kind === 'fire' || existing.kind === 'lava') && kind === 'oil')
      ) {
        this.surfaces.set(k, { kind: 'fire', amount: MAX_SURFACE_AMOUNT, ttl: SURFACE_DEFAULT_TTL.fire });
        this.igniteOilBurst(tx + 0.5, ty + 0.5, 1.0);
        return addAmt;
      }
      if (
        (existing.kind === 'gunpowder' && (kind === 'fire' || kind === 'lava')) ||
        ((existing.kind === 'fire' || existing.kind === 'lava') && kind === 'gunpowder')
      ) {
        this.surfaces.delete(k);
        this.detonateGunpowder(tx + 0.5, ty + 0.5, 1.0);
        return addAmt;
      }
      if (existing.kind === 'water' && kind === 'ice') {
        existing.kind = 'ice';
        existing.amount = Math.min(MAX_SURFACE_AMOUNT, existing.amount + addAmt);
        existing.ttl = Math.max(existing.ttl, ttl ?? SURFACE_DEFAULT_TTL.ice);
        return addAmt;
      }
      if (existing.kind === 'ice' && (kind === 'fire' || kind === 'lava')) {
        existing.kind = 'water';
        existing.amount = Math.min(MAX_SURFACE_AMOUNT, existing.amount);
        existing.ttl = SURFACE_DEFAULT_TTL.water;
        this.recordReaction('melt', tx + 0.5, ty + 0.5, addAmt);
        return addAmt;
      }
      if (existing.kind === 'fire' && kind === 'water') {
        const quenched = Math.min(existing.amount, addAmt);
        existing.amount -= quenched;
        if (existing.amount <= 1) {
          this.surfaces.set(k, { kind: 'water', amount: Math.max(10, addAmt - quenched), ttl: SURFACE_DEFAULT_TTL.water });
        }
        this.recordReaction('steam_quench', tx + 0.5, ty + 0.5, quenched);
        return addAmt;
      }
      if (existing.kind === kind) {
        const room = MAX_SURFACE_AMOUNT - existing.amount;
        const added = Math.min(room, addAmt);
        existing.amount += added;
        existing.ttl = Math.max(existing.ttl, ttl ?? SURFACE_DEFAULT_TTL[kind]);
        return added;
      }
      // Different non-reacting surface: replace if stronger or top up
      if (addAmt >= existing.amount * 0.6) {
        const capped = Math.min(MAX_SURFACE_AMOUNT, addAmt);
        this.surfaces.set(k, { kind, amount: capped, ttl: ttl ?? SURFACE_DEFAULT_TTL[kind] });
        return capped;
      }
      return 0;
    }

    this.surfaces.set(k, {
      kind,
      amount: addAmt,
      ttl: ttl ?? SURFACE_DEFAULT_TTL[kind],
    });
    return addAmt;
  }

  getSurface(x: number, y: number): GroundSurface | undefined {
    const tx = Math.floor(x);
    const ty = Math.floor(y);
    if (!this.insideTile(tx, ty)) return undefined;
    return this.surfaces.get(tileKey(tx, ty));
  }

  addWater(x: number, y: number, amount = 60): void {
    this.setSurface(x, y, 'water', amount);
  }

  isWater(x: number, y: number): boolean {
    const s = this.getSurface(x, y);
    return s !== undefined && s.kind === 'water' && s.amount > 0;
  }

  isWall(x: number, y: number): boolean {
    if (x < 0 || y < 0 || x >= this.w || y >= this.h) return true;
    const w = this.walls.get(tileKey(Math.floor(x), Math.floor(y)));
    return w !== undefined && w.hp > 0;
  }

  alive(): RpgEntity[] {
    return this.entities.filter((e) => e.hp > 0);
  }

  /**
   * Populate the default 2D Tactical Alchemy Proving-Ground Stage:
   * - Caster at (2, 6); injured ally off the forward corridor at (2.5, 9.0) with 45/100 HP.
   * - Four goblins in tactical formation at (8.5, 6.0), (10.2, 6.0), (10.6, 7.2), (10.6, 4.8)
   *   marching at 1.4 m/s so projectiles, beams, and reactions unfold clearly.
   * - Elemental combo terrain in the firing lane: water puddle (7, 6)..(8, 6), oil slick
   *   (9, 6)..(9, 7), gunpowder cache (10, 5), and a multi-material destructible wall
   *   (stone, wood, ice, metal segments) at x = 13, y = 3..9.
   */
  buildStage(): this {
    this.walls.clear();
    this.surfaces.clear();
    this.entities.length = 0;
    this.fields.clear();
    this.barriers.clear();
    this.tethers.clear();
    this.brokenBarriers.length = 0;
    this.reactions.length = 0;
    this.reactionLog.length = 0;
    this.t = 0;
    this.reactionCount = 0;
    this.meleeHits = 0;
    this.barriersBrokenCount = 0;
    this.nextId = 1;

    const caster = this.addEntity('caster', 2, 6, 100, null, { team: 'player' });
    const ally = this.addEntity('ally', 2.5, 9.0, 100, null, { team: 'ally' });
    ally.hp = 45;

    // Elemental combo terrain staged right in the forward firing lane
    this.setSurface(7, 6, 'water', 85);
    this.setSurface(8, 6, 'water', 85);
    this.setSurface(9, 6, 'oil', 85);
    this.setSurface(9, 7, 'oil', 85);
    this.setSurface(10, 5, 'gunpowder', 95);

    // Tactical 4-goblin formation (1.4 m/s advance speed)
    const vanguard = this.addEntity('goblin', 8.5, 6.0, 300, { x: caster.x, y: caster.y }, {
      team: 'enemy',
      speed: 1.4,
    });
    vanguard.wet = 25;
    for (const [gx, gy] of [
      [10.2, 6.0],
      [10.6, 7.2],
      [10.6, 4.8],
    ] as const) {
      this.addEntity('goblin', gx, gy, 300, { x: caster.x, y: caster.y }, {
        team: 'enemy',
        speed: 1.4,
      });
    }

    // Multi-material destructible barrier wall at x = 13, y = 3..9
    const wallMats: readonly WallMaterial[] = [
      'stone',
      'wood',
      'ice',
      'stone',
      'metal',
      'wood',
      'ice',
    ];
    for (let idx = 0; idx < wallMats.length; idx++) {
      const ty = 3 + idx;
      if (this.insideTile(13, ty)) {
        this.buildWall(13, ty, wallMats[idx]!);
      }
    }

    return this;
  }

  /* ----------------------------------------------------------------------- */
  /* Interactive Sandbox Actions                                             */
  /* ----------------------------------------------------------------------- */

  spawnGoblin(x?: number, y?: number, hp = 180): RpgEntity {
    const c = this.caster;
    const gx = x ?? clamp(this.w - 4 - (this.goblins.length % 4) * 1.1, 1.5, this.w - 1.5);
    const gy = y ?? clamp(3 + (this.goblins.length % 5) * 2.1, 1.5, this.h - 1.5);
    const goal = c ? { x: c.x, y: c.y } : { x: 3, y: this.h * 0.5 };
    return this.addEntity('goblin', gx, gy, hp, goal, { team: 'enemy' });
  }

  addPuddle(x: number, y: number, radius = 1.4): void {
    this.paintSurfaceDisk(x, y, radius, 'water', 75);
  }

  addOilPool(x: number, y: number, radius = 1.6): void {
    this.paintSurfaceDisk(x, y, radius, 'oil', 80);
  }

  addPowderKeg(x: number, y: number): void {
    this.paintSurfaceDisk(x, y, 1.2, 'gunpowder', 95);
  }

  healAlly(amount = 40): RpgEntity | null {
    const ally =
      this.allies.find((e) => e.hp > 0 && e.hp < e.maxHp) ??
      this.allies.find((e) => e.hp > 0) ??
      (this.entities.length < MAX_ENTITIES
        ? this.addEntity(
            'ally',
            (this.caster?.x ?? 3) + 1.2,
            clamp((this.caster?.y ?? this.h * 0.5) + 1.2, 1.5, this.h - 1.5),
            110,
            null,
            { team: 'ally' },
          )
        : null);
    if (!ally) return null;
    if (amount >= 0) {
      ally.hp = clamp(ally.hp + amount, 0, ally.maxHp);
    } else {
      ally.hp = clamp(ally.hp + amount, 1, ally.maxHp);
    }
    return ally;
  }

  damageCaster(amount = 25): { absorbed: number; hp: number } {
    const c = this.caster;
    if (!c || c.hp <= 0 || !(amount > 0)) return { absorbed: 0, hp: c?.hp ?? 0 };
    const absorbed = this.applyDamageToEntity(c, amount, { sourceX: c.x + 2, sourceY: c.y });
    return { absorbed, hp: c.hp };
  }

  private paintSurfaceDisk(
    cx: number,
    cy: number,
    radius: number,
    kind: SurfaceKind,
    amount: number,
  ): void {
    const r = Math.max(0.4, radius);
    const x0 = Math.max(0, Math.floor(cx - r));
    const x1 = Math.min(this.w - 1, Math.floor(cx + r));
    const y0 = Math.max(0, Math.floor(cy - r));
    const y1 = Math.min(this.h - 1, Math.floor(cy + r));
    for (let ty = y0; ty <= y1; ty++) {
      for (let tx = x0; tx <= x1; tx++) {
        if (Math.hypot(tx + 0.5 - cx, ty + 0.5 - cy) <= r) {
          this.setSurface(tx, ty, kind, amount);
        }
      }
    }
  }

  /* ----------------------------------------------------------------------- */
  /* Fields, Barriers & Tethers Registry                                     */
  /* ----------------------------------------------------------------------- */

  private syncEntityBarrier(bar: SpatialBarrier, owner: RpgEntity): void {
    if (
      bar.x2 !== undefined &&
      bar.y2 !== undefined &&
      bar.offsetX !== undefined &&
      bar.offsetY !== undefined &&
      bar.offsetX2 !== undefined &&
      bar.offsetY2 !== undefined
    ) {
      bar.x = owner.x + bar.offsetX;
      bar.y = owner.y + bar.offsetY;
      bar.x2 = owner.x + bar.offsetX2;
      bar.y2 = owner.y + bar.offsetY2;
      if (bar.locus) {
        const cx = 0.5 * (bar.x + bar.x2);
        const cy = 0.5 * (bar.y + bar.y2);
        bar.locus = {
          ...bar.locus,
          pos: [cx * TILE, cy * TILE, bar.locus.pos[2]],
        };
      }
      return;
    }
    bar.x = owner.x;
    bar.y = owner.y;
    if (bar.locus) {
      bar.locus = {
        ...bar.locus,
        pos: [owner.x * TILE, owner.y * TILE, bar.locus.pos[2]],
      };
    }
  }

  private syncEntityField(f: RpgField, owner: RpgEntity): void {
    f.x = owner.x;
    f.y = owner.y;
    if (f.locus) {
      f.locus = {
        ...f.locus,
        pos: [owner.x * TILE, owner.y * TILE, f.locus.pos[2]],
      };
    }
  }

  private fieldContainsEntity(
    f: RpgField,
    e: RpgEntity,
  ): { inside: boolean; dist: number; falloff: number } {
    const dx = e.x - f.x;
    const dy = e.y - f.y;
    const d = Math.hypot(dx, dy);
    if (isNonDiskShape(f.locus) && f.locus) {
      const c = pointInSpatialLocus([e.x * TILE, e.y * TILE, 0], f.locus, 2, e.radius * TILE);
      return {
        inside: c.inside,
        dist: c.dist / TILE,
        falloff: clamp(c.falloff, 0.25, 1),
      };
    }
    const innerR = f.innerRadius ?? 0;
    const inside = d <= f.radius + e.radius && !(innerR > 1e-6 && d < innerR);
    return {
      inside,
      dist: d,
      falloff: clamp(1 - d / (f.radius + e.radius + 0.5), 0.25, 1),
    };
  }

  setField(id: number, spec: Omit<RpgField, 'id'>): void {
    const owner = spec.entityId !== undefined ? this.getEntity(spec.entityId) : undefined;
    const x = owner && owner.hp > 0 ? owner.x : spec.x;
    const y = owner && owner.hp > 0 ? owner.y : spec.y;
    const radius = Math.max(0.2, spec.radius);
    const innerRadius = Math.max(0, Math.min(spec.innerRadius ?? 0, radius));
    const locus = spec.locus
      ? {
          ...cloneLocus(spec.locus),
          pos: [x * TILE, y * TILE, spec.locus.pos[2]] as [number, number, number],
        }
      : undefined;
    this.fields.set(id, {
      id,
      kind: spec.kind,
      x,
      y,
      radius,
      ...(innerRadius > 0 ? { innerRadius } : {}),
      strength: Number.isFinite(spec.strength) ? spec.strength : 1,
      ...(spec.entityId !== undefined ? { entityId: spec.entityId } : {}),
      ...(spec.sourceId !== undefined ? { sourceId: spec.sourceId } : {}),
      ...(spec.team !== undefined ? { team: spec.team } : {}),
      ...(spec.teamFilter !== undefined ? { teamFilter: spec.teamFilter } : {}),
      ...(locus ? { locus } : {}),
    });
  }

  removeField(id: number): boolean {
    return this.fields.delete(id);
  }

  setBarrier(
    id: number,
    spec: Omit<SpatialBarrier, 'id' | 'maxHp' | 'channelId' | 'element'> & {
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
    let offsetX = spec.offsetX;
    let offsetY = spec.offsetY;
    let offsetX2 = spec.offsetX2;
    let offsetY2 = spec.offsetY2;
    const entity = spec.entityId !== undefined ? this.getEntity(spec.entityId) : undefined;
    if (entity && entity.hp > 0) {
      if (isWall) {
        offsetX = offsetX ?? x - entity.x;
        offsetY = offsetY ?? y - entity.y;
        offsetX2 = offsetX2 ?? spec.x2! - entity.x;
        offsetY2 = offsetY2 ?? spec.y2! - entity.y;
      } else {
        x = entity.x;
        y = entity.y;
      }
      entity.barriers.set(id, {
        channelId,
        hp,
        maxHp,
        element,
        radius: Math.max(entity.radius + 0.25, spec.radius),
      });
    }
    const locus = spec.locus
      ? {
          ...cloneLocus(spec.locus),
          pos: [
            (isWall ? 0.5 * (x + spec.x2!) : x) * TILE,
            (isWall ? 0.5 * (y + spec.y2!) : y) * TILE,
            spec.locus.pos[2],
          ] as [number, number, number],
        }
      : undefined;
    this.barriers.set(id, {
      id,
      channelId,
      x,
      y,
      radius: Math.max(0.3, spec.radius),
      hp,
      maxHp,
      element,
      ...(spec.entityId !== undefined ? { entityId: spec.entityId } : {}),
      ...(spec.sourceId !== undefined ? { sourceId: spec.sourceId } : {}),
      ...(spec.sourceTag !== undefined ? { sourceTag: spec.sourceTag } : {}),
      ...(spec.runId !== undefined ? { runId: spec.runId } : {}),
      ...(spec.team !== undefined
        ? { team: spec.team }
        : entity
          ? { team: entity.team }
          : {}),
      ...(spec.x2 !== undefined ? { x2: spec.x2 } : {}),
      ...(spec.y2 !== undefined ? { y2: spec.y2 } : {}),
      ...(offsetX !== undefined ? { offsetX } : {}),
      ...(offsetY !== undefined ? { offsetY } : {}),
      ...(offsetX2 !== undefined ? { offsetX2 } : {}),
      ...(offsetY2 !== undefined ? { offsetY2 } : {}),
      ...(locus ? { locus } : {}),
    });
  }

  removeBarrier(id: number): boolean {
    const bar = this.barriers.get(id);
    if (!bar) return false;
    if (bar.entityId !== undefined) {
      const e = this.getEntity(bar.entityId);
      e?.barriers.delete(id);
    }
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
    if (bar.entityId !== undefined) {
      const eb = this.getEntity(bar.entityId)?.barriers.get(id);
      if (eb) eb.hp = bar.hp;
    }
    if (bar.hp <= 1e-6) {
      this.shatterBarrier(bar);
      return { absorbed: blocked, broken: true };
    }
    return { absorbed: blocked, broken: false };
  }

  private shatterBarrier(bar: SpatialBarrier): void {
    const exists = this.barriers.delete(bar.id);
    if (bar.entityId !== undefined) {
      this.getEntity(bar.entityId)?.barriers.delete(bar.id);
    }
    if (!exists) return;
    this.brokenBarriers.push(bar.channelId);
    this.barriersBrokenCount++;
    const bx = bar.x2 !== undefined ? 0.5 * (bar.x + bar.x2) : bar.x;
    const by = bar.y2 !== undefined ? 0.5 * (bar.y + bar.y2) : bar.y;
    this.recordReaction('barrier_break', bx, by, bar.maxHp);

    // Elemental backlash on barrier shatter
    const elem = normalizeMeasure(bar.element);
    if (elem === 'heat' || elem === 'electric' || elem === 'frost') {
      const blastR = Math.max(2.2, bar.radius + 1.4);
      const owner = bar.entityId !== undefined ? this.getEntity(bar.entityId) : undefined;
      for (const other of this.alive()) {
        if (owner && other.team === owner.team) continue;
        const d = Math.hypot(other.x - bx, other.y - by);
        if (d > blastR + other.radius) continue;
        const fall = clamp(1 - d / (blastR + 0.5), 0.25, 1);
        const burst = Math.max(12, bar.maxHp * 0.35) * fall;
        if (elem === 'heat') {
          other.burning = clamp(other.burning + burst * 0.9, 0, 100);
          this.applyDamageToEntity(other, burst * 0.55, { skipBarriers: false, sourceX: bx, sourceY: by });
        } else if (elem === 'electric') {
          other.charged = clamp(other.charged + burst * 1.0, 0, 100);
          const wetBonus = other.wet > 10 || other.bleeding > 10 ? 1.8 : 1.0;
          this.applyDamageToEntity(other, burst * 0.65 * wetBonus, { sourceX: bx, sourceY: by });
        } else if (elem === 'frost') {
          other.frozen = clamp(other.frozen + burst * 1.2, 0, 100);
          this.applyDamageToEntity(other, burst * 0.35, { sourceX: bx, sourceY: by });
        }
      }
      this.recordReaction(`barrier_backlash_${elem}`, bx, by, bar.maxHp);
    }
  }

  setTether(id: number, spec: Omit<RpgTether, 'id'>): void {
    this.tethers.set(id, {
      id,
      ...(spec.aEntityId !== undefined ? { aEntityId: spec.aEntityId } : {}),
      ax: spec.ax,
      ay: spec.ay,
      ...(spec.bEntityId !== undefined ? { bEntityId: spec.bEntityId } : {}),
      bx: spec.bx,
      by: spec.by,
      restLength: Math.max(0.1, spec.restLength),
      stiffness: Math.max(0, spec.stiffness),
      damping: Math.max(0, spec.damping),
    });
  }

  removeTether(id: number): boolean {
    return this.tethers.delete(id);
  }

  /* ----------------------------------------------------------------------- */
  /* Damage Interception & Reactions                                         */
  /* ----------------------------------------------------------------------- */

  private pushCallout(x: number, y: number, text: string, color: string, ttl = 1.6): void {
    for (let i = this.reactionLog.length - 1; i >= 0; i--) {
      const prev = this.reactionLog[i]!;
      if (prev.text === text && Math.hypot(prev.x - x, prev.y - y) < 1.35 && prev.ttl > ttl * 0.55) {
        prev.ttl = Math.max(prev.ttl, ttl);
        return;
      }
    }
    this.reactionLog.push({ x, y, text, color, ttl });
    if (this.reactionLog.length > 24) {
      this.reactionLog.shift();
    }
  }

  private recordReaction(kind: string, x: number, y: number, intensity: number): void {
    this.reactionCount++;
    this.reactions.push({ t: this.t, kind, x, y, intensity });
    if (this.reactions.length > MAX_REACTIONS_LOG) {
      this.reactions.shift();
    }
    if (kind === 'oil_ignition') this.pushCallout(x, y, 'IGNITE!', '#ff7a1a');
    else if (kind === 'gunpowder_detonation') this.pushCallout(x, y, 'BOOM!', '#ef4444');
    else if (kind === 'electric_conduction') this.pushCallout(x, y, 'SHOCK x2!', '#facc15');
    else if (kind === 'deep_freeze') this.pushCallout(x, y, 'FREEZE!', '#67e8f9');
    else if (kind === 'lava_water_stone') this.pushCallout(x, y, 'STONE!', '#9ca3af');
    else if (kind === 'barrier_break') this.pushCallout(x, y, 'SHATTER!', '#22d3ee');
    else if (kind === 'melt') this.pushCallout(x, y, 'MELT!', '#38bdf8');
    else if (kind === 'steam_quench') this.pushCallout(x, y, 'STEAM!', '#cbd5e1');
    else if (kind === 'acid_corrosion') this.pushCallout(x, y, 'CORRODE!', '#a3e635');
    else if (kind === 'toxic_flash') this.pushCallout(x, y, 'TOXIC!', '#22c55e');
    else if (kind === 'catalyze_flare') this.pushCallout(x, y, 'CATALYZE!', '#fb923c');
    else if (kind.startsWith('barrier_backlash_')) this.pushCallout(x, y, 'BACKLASH!', '#f43f5e');
  }

  /**
   * Deals honest damage to an entity. Active entity barriers and enclosing spatial dome
   * barriers intercept incoming damage FIRST. Returns the exact raw damage absorbed
   * (never counting overkill beyond remaining HP).
   */
  applyDamageToEntity(
    e: RpgEntity,
    rawDamage: number,
    opts: {
      ignoreArmor?: boolean;
      skipBarriers?: boolean;
      sourceX?: number;
      sourceY?: number;
    } = {},
  ): number {
    if (e.hp <= 0 || !(rawDamage > 0)) return 0;
    let remaining = rawDamage;
    let absorbed = 0;

    if (!opts.skipBarriers) {
      // 1. Entity-attached barriers absorb first (respecting cone sector & wall directionality!)
      for (const [bid] of [...e.barriers.entries()]) {
        if (remaining <= 1e-9) break;
        const bar = this.barriers.get(bid);
        if (bar && opts.sourceX !== undefined && opts.sourceY !== undefined) {
          if (bar.locus?.shape?.kind === 'cone') {
            const dx = opts.sourceX - e.x;
            const dy = opts.sourceY - e.y;
            const d = Math.hypot(dx, dy);
            if (d > 0.05) {
              const fx = bar.locus.forward[0];
              const fy = bar.locus.forward[1];
              const fl = Math.hypot(fx, fy) || 1;
              const cosTheta = clamp((dx * (fx / fl) + dy * (fy / fl)) / d, -1, 1);
              const halfAngle = clamp(bar.locus.shape.angle * 0.5, 0, Math.PI);
              if (Math.acos(cosTheta) > halfAngle + 0.12) {
                continue;
              }
            }
          } else if (bar.x2 !== undefined && bar.y2 !== undefined) {
            const wallR = Math.max(0.2, bar.radius);
            const segDist = segmentToSegmentDist(
              opts.sourceX,
              opts.sourceY,
              e.x,
              e.y,
              bar.x,
              bar.y,
              bar.x2,
              bar.y2,
            );
            if (segDist > wallR + 0.25) {
              continue;
            }
          }
        }
        const res = this.damageBarrier(bid, remaining);
        absorbed += res.absorbed;
        remaining -= res.absorbed;
      }

      // 2. Spatial dome & wall barriers protecting this entity from outside attacks
      if (remaining > 1e-9) {
        for (const bar of [...this.barriers.values()]) {
          if (remaining <= 1e-9) break;
          if (bar.entityId !== undefined) continue;
          if (bar.x2 !== undefined && bar.y2 !== undefined) {
            const wallR = Math.max(0.2, bar.radius);
            const friendlyProtected =
              bar.team === undefined ||
              bar.team === e.team ||
              (bar.team === 'player' && e.team === 'ally') ||
              (bar.team === 'ally' && e.team === 'player');
            let shields = false;
            if (opts.sourceX !== undefined && opts.sourceY !== undefined) {
              const segDist = segmentToSegmentDist(
                opts.sourceX,
                opts.sourceY,
                e.x,
                e.y,
                bar.x,
                bar.y,
                bar.x2,
                bar.y2,
              );
              shields = segDist <= 1e-6 || (friendlyProtected && segDist <= wallR);
            } else {
              shields =
                friendlyProtected &&
                pointToSegmentDist(e.x, e.y, bar.x, bar.y, bar.x2, bar.y2) <= wallR + e.radius + 1.0;
            }
            if (!shields) continue;
            const res = this.damageBarrier(bar.id, remaining);
            absorbed += res.absorbed;
            remaining -= res.absorbed;
            continue;
          }
          const inside = pointInBarrierShape(bar, e.x, e.y, 0);
          if (!inside) continue;
          const sourceOutside =
            opts.sourceX === undefined ||
            opts.sourceY === undefined ||
            !pointInBarrierShape(bar, opts.sourceX, opts.sourceY, 0);
          if (!sourceOutside) continue;
          const res = this.damageBarrier(bar.id, remaining);
          absorbed += res.absorbed;
          remaining -= res.absorbed;
        }
      }
    }

    if (remaining <= 1e-9) return absorbed;

    const armorFactor = opts.ignoreArmor ? 1 : 1 - clamp(e.armor / (e.armor + 45), 0, 0.65);
    const effMult = Math.max(0.1, armorFactor * e.vulnerability);
    const neededRaw = e.hp / effMult;
    const rawConsumed = Math.min(remaining, neededRaw);
    const hpLost = Math.min(e.hp, rawConsumed * effMult);
    e.hp = Math.max(0, e.hp - hpLost);
    absorbed += rawConsumed;

    if (e.hp <= 0) {
      // Clean up any barriers attached to a fallen entity
      for (const [bid] of [...e.barriers.entries()]) {
        const bar = this.barriers.get(bid);
        if (bar) this.shatterBarrier(bar);
      }
    }
    return absorbed;
  }

  private quenchLavaWaterAt(tx: number, ty: number): void {
    const cx = tx + 0.5;
    const cy = ty + 0.5;
    const occupied = this.alive().some(
      (e) => Math.hypot(e.x - cx, e.y - cy) < Math.max(0.55, e.radius + 0.15),
    );
    if (!occupied) {
      this.buildWall(tx, ty, 'stone', 180);
      // Gently clear any entity whose center sits on the exact tile edge so it is never trapped
      for (const e of this.alive()) {
        if (Math.floor(e.x) === tx && Math.floor(e.y) === ty) {
          const dx = e.x - cx;
          const dy = e.y - cy;
          const dl = Math.hypot(dx, dy) || 1;
          const nx = clamp(e.x + (dx / dl) * 0.15, e.radius, this.w - e.radius);
          const ny = clamp(e.y + (dy / dl) * 0.15, e.radius, this.h - e.radius);
          if (!this.isWall(nx, ny)) {
            e.x = nx;
            e.y = ny;
          }
        }
      }
    } else {
      // Steam burst scalds occupant instead of trapping them inside solid rock
      for (const e of this.alive()) {
        if (Math.hypot(e.x - cx, e.y - cy) <= 1.8) {
          this.applyDamageToEntity(e, 14, { sourceX: cx, sourceY: cy });
        }
      }
    }
    this.recordReaction('lava_water_stone', cx, cy, 80);
  }

  private allowReactionEntity(e: RpgEntity, opts?: RpgCatalyzeOpts): boolean {
    if (opts?.ignoreEntityId !== undefined && e.id === opts.ignoreEntityId) return false;
    if (opts?.locus?.shape?.kind === 'cone') {
      const loc = opts.locus;
      const dx = e.x * TILE - loc.pos[0];
      const dy = e.y * TILE - loc.pos[1];
      const fl = Math.hypot(loc.forward[0], loc.forward[1]) || 1;
      const proj = (dx * loc.forward[0] + dy * loc.forward[1]) / fl;
      if (proj <= 0.2) return false;
      if (!pointInSpatialLocus([e.x * TILE, e.y * TILE, 0], loc, 2, e.radius * TILE).inside) {
        return false;
      }
    }
    return true;
  }

  private allowReactionTile(tx: number, ty: number, opts?: RpgCatalyzeOpts): boolean {
    if (opts?.locus?.shape?.kind === 'cone') {
      const loc = opts.locus;
      const px = (tx + 0.5) * TILE;
      const py = (ty + 0.5) * TILE;
      const dx = px - loc.pos[0];
      const dy = py - loc.pos[1];
      const fl = Math.hypot(loc.forward[0], loc.forward[1]) || 1;
      if ((dx * loc.forward[0] + dy * loc.forward[1]) / fl <= 0.35) return false;
      return pointInSpatialLocus([px, py, 0], loc, 2, TILE * 0.4).inside;
    }
    return true;
  }

  private igniteOilBurst(cx: number, cy: number, boost: number, opts?: RpgCatalyzeOpts): number {
    if (this.reactionDepth > 4) return 0;
    this.reactionDepth++;
    let count = 1;
    try {
      const blastR = 2.3 * clamp(boost, 0.5, 2.0);
      this.recordReaction('oil_ignition', cx, cy, 45 * boost);

      // Ignite nearby oil tiles and wooden walls
      const x0 = Math.max(0, Math.floor(cx - blastR));
      const x1 = Math.min(this.w - 1, Math.floor(cx + blastR));
      const y0 = Math.max(0, Math.floor(cy - blastR));
      const y1 = Math.min(this.h - 1, Math.floor(cy + blastR));
      for (let ty = y0; ty <= y1; ty++) {
        for (let tx = x0; tx <= x1; tx++) {
          if (Math.hypot(tx + 0.5 - cx, ty + 0.5 - cy) > blastR) continue;
          if (!this.allowReactionTile(tx, ty, opts)) continue;
          const k = tileKey(tx, ty);
          const surf = this.surfaces.get(k);
          if (surf?.kind === 'oil') {
            this.surfaces.set(k, { kind: 'fire', amount: 90, ttl: SURFACE_DEFAULT_TTL.fire });
            count++;
          } else if (surf?.kind === 'gunpowder') {
            this.surfaces.delete(k);
            count += this.detonateGunpowder(tx + 0.5, ty + 0.5, boost, opts);
          }
          const wall = this.walls.get(k);
          if (wall && wall.mat === 'wood') {
            wall.hp = Math.max(0, wall.hp - 35 * boost);
            if (wall.hp <= 0) {
              this.walls.delete(k);
              this.surfaces.set(k, { kind: 'fire', amount: 75, ttl: SURFACE_DEFAULT_TTL.fire });
            }
          } else if (wall && wall.mat === 'ice') {
            wall.hp = Math.max(0, wall.hp - 45 * boost);
            if (wall.hp <= 0) {
              this.walls.delete(k);
              this.surfaces.set(k, { kind: 'water', amount: 70, ttl: SURFACE_DEFAULT_TTL.water });
            }
          }
        }
      }

      for (const e of this.alive()) {
        if (!this.allowReactionEntity(e, opts)) continue;
        const d = Math.hypot(e.x - cx, e.y - cy);
        if (d > blastR + e.radius) continue;
        const fall = clamp(1 - d / (blastR + 0.6), 0.25, 1);
        const oilBonus = 1 + e.oiled * 0.015;
        e.oiled = Math.max(0, e.oiled - 45);
        e.burning = clamp(e.burning + 35 * fall * boost * oilBonus, 0, 100);
        e.frozen = Math.max(0, e.frozen - 30 * fall);
        this.applyDamageToEntity(e, 26 * fall * boost * oilBonus, { sourceX: cx, sourceY: cy });
        if (e.gunpowdered > 15) {
          e.gunpowdered = 0;
          count += this.detonateGunpowder(e.x, e.y, boost, opts);
        }
      }
    } finally {
      this.reactionDepth--;
    }
    return count;
  }

  private detonateGunpowder(cx: number, cy: number, boost: number, opts?: RpgCatalyzeOpts): number {
    if (this.reactionDepth > 4) return 0;
    this.reactionDepth++;
    let count = 1;
    try {
      const blastR = 3.0 * clamp(boost, 0.5, 2.0);
      this.recordReaction('gunpowder_detonation', cx, cy, 85 * boost);

      const x0 = Math.max(0, Math.floor(cx - blastR));
      const x1 = Math.min(this.w - 1, Math.floor(cx + blastR));
      const y0 = Math.max(0, Math.floor(cy - blastR));
      const y1 = Math.min(this.h - 1, Math.floor(cy + blastR));
      for (let ty = y0; ty <= y1; ty++) {
        for (let tx = x0; tx <= x1; tx++) {
          const d = Math.hypot(tx + 0.5 - cx, ty + 0.5 - cy);
          if (d > blastR) continue;
          if (!this.allowReactionTile(tx, ty, opts)) continue;
          const k = tileKey(tx, ty);
          const wall = this.walls.get(k);
          if (wall && wall.hp > 0) {
            const dmg = 85 * boost * clamp(1 - d / (blastR + 0.5), 0.25, 1);
            wall.hp = Math.max(0, wall.hp - dmg / WALL_DEFAULTS[wall.mat].hardness);
            if (wall.hp <= 0) this.walls.delete(k);
          }
          const surf = this.surfaces.get(k);
          if (surf?.kind === 'gunpowder') {
            this.surfaces.delete(k);
            count += this.detonateGunpowder(tx + 0.5, ty + 0.5, boost * 0.9, opts);
          } else if (surf?.kind === 'oil') {
            this.surfaces.set(k, { kind: 'fire', amount: 85, ttl: SURFACE_DEFAULT_TTL.fire });
            count += this.igniteOilBurst(tx + 0.5, ty + 0.5, boost * 0.8, opts);
          }
        }
      }

      // Damage spatial barriers in blast (including caster-bound rim hits when owner is outside blast)
      for (const bar of [...this.barriers.values()]) {
        if (bar.entityId !== undefined) {
          if (opts?.ignoreEntityId !== undefined && bar.entityId === opts.ignoreEntityId) continue;
          const owner = this.getEntity(bar.entityId);
          if (owner && Math.hypot(owner.x - cx, owner.y - cy) <= blastR + owner.radius) {
            continue; // applyDamageToEntity below handles entity barriers directly
          }
        }
        const d = barrierDist(bar, cx, cy);
        if (d <= blastR + bar.radius) {
          this.damageBarrier(bar.id, 45 * boost * clamp(1 - d / (blastR + bar.radius + 0.5), 0.2, 1));
        }
      }

      // Blast entities
      for (const e of this.alive()) {
        if (!this.allowReactionEntity(e, opts)) continue;
        const dx = e.x - cx;
        const dy = e.y - cy;
        const d = Math.hypot(dx, dy);
        if (d > blastR + e.radius) continue;
        const fall = clamp(1 - d / (blastR + 0.5), 0.25, 1);
        const dmg = 48 * fall * boost;
        this.applyDamageToEntity(e, dmg, { sourceX: cx, sourceY: cy });
        e.burning = clamp(e.burning + 22 * fall * boost, 0, 100);
        if (e.anchored < 0.8) {
          const push = (9.5 * fall * boost * (1 - e.anchored * 0.85)) / Math.max(0.5, e.mass / 80);
          const nx = d > 1e-5 ? dx / d : 1;
          const ny = d > 1e-5 ? dy / d : 0;
          e.vx += nx * push;
          e.vy += ny * push;
        }
      }
    } finally {
      this.reactionDepth--;
    }
    return count;
  }

  private conductElectricChain(
    cx: number,
    cy: number,
    shockAmount: number,
    boost: number,
    alreadyHit: Set<number>,
    opts?: RpgCatalyzeOpts,
  ): number {
    if (this.reactionDepth > 3 || shockAmount < 4) return 0;
    this.reactionDepth++;
    let reactions = 0;
    try {
      const chainR = 3.2 * clamp(boost, 0.5, 1.8);
      // Check if epicenter is conductive (water/blood surface or metal wall or wet target)
      const surf = this.getSurface(cx, cy);
      const centerConductive =
        surf?.kind === 'water' || surf?.kind === 'blood' || alreadyHit.size > 0;
      if (!centerConductive) return 0;

      let shockedAny = false;
      for (const e of this.alive()) {
        if (alreadyHit.has(e.id)) continue;
        if (!this.allowReactionEntity(e, opts)) continue;
        const d = Math.hypot(e.x - cx, e.y - cy);
        if (d > chainR + e.radius) continue;
        const esurf = this.getSurface(e.x, e.y);
        const conductive =
          e.wet > 8 ||
          e.bleeding > 8 ||
          esurf?.kind === 'water' ||
          esurf?.kind === 'blood' ||
          e.charged > 15;
        if (!conductive) continue;
        alreadyHit.add(e.id);
        shockedAny = true;
        const dmg = shockAmount * 0.7 * boost * (e.wet > 8 || esurf?.kind === 'water' ? 2.0 : 1.4);
        this.applyDamageToEntity(e, dmg, { sourceX: cx, sourceY: cy });
        e.charged = clamp(e.charged + shockAmount * 0.65, 0, 100);
        if (e.gunpowdered > 10) {
          e.gunpowdered = 0;
          reactions += this.detonateGunpowder(e.x, e.y, boost, opts);
        }
      }
      if (shockedAny) {
        reactions++;
        this.recordReaction('electric_conduction', cx, cy, shockAmount * boost);
      }
    } finally {
      this.reactionDepth--;
    }
    return reactions;
  }

  triggerReaction(
    x: number,
    y: number,
    boost = 1,
    scanRadius = 2.4,
    catalystMeasure?: string,
  ): number {
    const res = this.runReactionsInRadius(x, y, scanRadius, boost, Infinity, catalystMeasure);
    return res.reactions;
  }

  private runReactionsInRadius(
    x: number,
    y: number,
    radius: number,
    boost: number,
    budget: number,
    catalystMeasure?: string,
    opts?: RpgCatalyzeOpts,
  ): { absorbed: number; reactions: number; hitPos?: [number, number] } {
    const b = clamp(boost, 0.25, 3.0);
    const scanR = Math.max(0.5, radius);
    const m = catalystMeasure ? normalizeMeasure(catalystMeasure) : undefined;
    let reactions = 0;
    let absorbed = 0;
    let firstHitPos: [number, number] | undefined;
    const shocked = new Set<number>();

    const noteHit = (hx: number, hy: number): void => {
      if (!firstHitPos) firstHitPos = [hx, hy];
    };

    // 1. Scan ALL ground surfaces within radius (closest tiles first)
    const tiles: Array<{ tx: number; ty: number; d: number }> = [];
    const x0 = Math.max(0, Math.floor(x - scanR));
    const x1 = Math.min(this.w - 1, Math.floor(x + scanR));
    const y0 = Math.max(0, Math.floor(y - scanR));
    const y1 = Math.min(this.h - 1, Math.floor(y + scanR));
    for (let ty = y0; ty <= y1; ty++) {
      for (let tx = x0; tx <= x1; tx++) {
        const d = Math.hypot(tx + 0.5 - x, ty + 0.5 - y);
        if (d <= scanR && this.allowReactionTile(tx, ty, opts)) tiles.push({ tx, ty, d });
      }
    }
    tiles.sort((a, bTile) => a.d - bTile.d);

    for (const { tx, ty } of tiles) {
      if (absorbed >= budget) break;
      const k = tileKey(tx, ty);
      const surf = this.surfaces.get(k);
      if (!surf || surf.amount <= 0) continue;
      const cx = tx + 0.5;
      const cy = ty + 0.5;

      if (surf.kind === 'gunpowder') {
        this.surfaces.delete(k);
        const n = this.detonateGunpowder(cx, cy, b, opts);
        if (n > 0) {
          reactions += n;
          absorbed += Math.min(budget - absorbed, n * 22);
          noteHit(cx, cy);
        }
      } else if (surf.kind === 'oil') {
        this.surfaces.set(k, { kind: 'fire', amount: 90, ttl: SURFACE_DEFAULT_TTL.fire });
        const n = this.igniteOilBurst(cx, cy, b, opts);
        if (n > 0) {
          reactions += n;
          absorbed += Math.min(budget - absorbed, n * 20);
          noteHit(cx, cy);
        }
      } else if (surf.kind === 'lava') {
        let quenched = false;
        for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
          const nk = tileKey(tx + dx, ty + dy);
          if (this.surfaces.get(nk)?.kind === 'water') {
            this.surfaces.delete(k);
            this.surfaces.delete(nk);
            this.quenchLavaWaterAt(tx, ty);
            reactions++;
            absorbed += Math.min(budget - absorbed, 20);
            noteHit(cx, cy);
            quenched = true;
            break;
          }
        }
        if (!quenched && (m === 'water' || m === 'frost' || m === 'ice')) {
          this.surfaces.delete(k);
          this.quenchLavaWaterAt(tx, ty);
          reactions++;
          absorbed += Math.min(budget - absorbed, 20);
          noteHit(cx, cy);
        }
      } else if (surf.kind === 'water') {
        let reacted = false;
        for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
          const nk = tileKey(tx + dx, ty + dy);
          if (this.surfaces.get(nk)?.kind === 'lava') {
            this.surfaces.delete(k);
            this.surfaces.delete(nk);
            this.quenchLavaWaterAt(tx, ty);
            reactions++;
            absorbed += Math.min(budget - absorbed, 20);
            noteHit(cx, cy);
            reacted = true;
            break;
          }
        }
        if (!reacted && m === 'electric') {
          const shockPower = Number.isFinite(budget) ? Math.max(22, Math.min(45, budget - absorbed)) : 32;
          const n = this.conductElectricChain(cx, cy, shockPower, b, shocked, opts);
          if (n > 0) {
            reactions += n;
            absorbed += Math.min(budget - absorbed, n * 18);
            noteHit(cx, cy);
          }
        } else if (!reacted && (m === 'frost' || m === 'ice')) {
          surf.kind = 'ice';
          surf.ttl = SURFACE_DEFAULT_TTL.ice;
          this.recordReaction('deep_freeze', cx, cy, 24 * b);
          reactions++;
          absorbed += Math.min(budget - absorbed, 16);
          noteHit(cx, cy);
        }
      } else if (surf.kind === 'acid') {
        // Acid corrosion burst: rapidly eats nearby walls & corrodes nearby foes
        const wallUsed = this.damageWallsInRadius(cx, cy, 1.8, Math.min(45 * b, Math.max(16, budget - absorbed)), 1.35);
        let splashUsed = 0;
        for (const e of this.alive()) {
          if (!this.allowReactionEntity(e, opts)) continue;
          if (Math.hypot(e.x - cx, e.y - cy) <= 1.8 + e.radius) {
            e.corroded = clamp(e.corroded + 22 * b, 0, 100);
            e.armor = Math.max(0, e.armor - 4 * b);
            splashUsed += this.applyDamageToEntity(e, 14 * b, { ignoreArmor: true, sourceX: cx, sourceY: cy });
          }
        }
        surf.amount = Math.max(0, surf.amount - 25);
        if (surf.amount <= 1) this.surfaces.delete(k);
        if (wallUsed > 0 || splashUsed > 0 || m === 'acid' || m === 'heat') {
          this.recordReaction('acid_corrosion', cx, cy, Math.max(18 * b, wallUsed + splashUsed));
          reactions++;
          absorbed += Math.min(budget - absorbed, Math.max(16, wallUsed + splashUsed));
          noteHit(cx, cy);
        }
      } else if (surf.kind === 'poison' && m === 'heat') {
        this.surfaces.delete(k);
        let hitDmg = 0;
        for (const e of this.alive()) {
          if (!this.allowReactionEntity(e, opts)) continue;
          if (Math.hypot(e.x - cx, e.y - cy) <= 2.2 + e.radius) {
            hitDmg += this.applyDamageToEntity(e, 20 * b, { ignoreArmor: true, sourceX: cx, sourceY: cy });
          }
        }
        this.recordReaction('toxic_flash', cx, cy, Math.max(20 * b, hitDmg));
        reactions++;
        absorbed += Math.min(budget - absorbed, Math.max(16, hitDmg));
        noteHit(cx, cy);
      }
    }

    // 2. Scan ALL alive entities within radius for coating & elemental combo reactions
    const entitiesInRange = this.alive()
      .filter((e) => this.allowReactionEntity(e, opts) && Math.hypot(e.x - x, e.y - y) <= scanR + e.radius)
      .sort((a, bEnt) => Math.hypot(a.x - x, a.y - y) - Math.hypot(bEnt.x - x, bEnt.y - y));

    for (const e of entitiesInRange) {
      if (absorbed >= budget) break;
      if (e.hp <= 0) continue;

      if (e.gunpowdered > 8) {
        e.gunpowdered = 0;
        const n = this.detonateGunpowder(e.x, e.y, b, opts);
        if (n > 0) {
          reactions += n;
          absorbed += Math.min(budget - absorbed, n * 22);
          noteHit(e.x, e.y);
        }
      }

      if (e.hp <= 0 || absorbed >= budget) continue;

      if (
        e.oiled > 8 &&
        (e.burning > 5 || m === 'heat' || m === 'lava' || m === 'fire' || m === undefined)
      ) {
        const n = this.igniteOilBurst(e.x, e.y, b, opts);
        if (n > 0) {
          reactions += n;
          absorbed += Math.min(budget - absorbed, n * 20);
          noteHit(e.x, e.y);
        }
      }

      if (e.hp <= 0 || absorbed >= budget) continue;

      const esurf = this.getSurface(e.x, e.y);
      const isWetConductive =
        e.wet > 8 || e.bleeding > 8 || esurf?.kind === 'water' || esurf?.kind === 'blood';
      if (isWetConductive && (e.charged > 8 || m === 'electric')) {
        let localShock = 0;
        if (!shocked.has(e.id)) {
          shocked.add(e.id);
          const shockAmt = Math.min(
            budget - absorbed,
            Math.max(18, e.charged * 0.85 + 16) * b * (e.wet > 8 || esurf?.kind === 'water' ? 1.8 : 1.35),
          );
          const dmg = this.applyDamageToEntity(e, shockAmt, { sourceX: x, sourceY: y });
          e.charged = clamp(e.charged + 30 * b, 0, 100);
          localShock = Math.max(dmg, 14);
          this.recordReaction('electric_conduction', e.x, e.y, localShock);
          reactions++;
          absorbed += Math.min(budget - absorbed, localShock);
          noteHit(e.x, e.y);
        }
        const chainN = this.conductElectricChain(
          e.x,
          e.y,
          Math.max(22, e.charged * 0.8),
          b,
          shocked,
          opts,
        );
        if (chainN > 0) {
          reactions += chainN;
          absorbed += Math.min(budget - absorbed, chainN * 18);
          noteHit(e.x, e.y);
        }
      }

      if (e.hp <= 0 || absorbed >= budget) continue;

      if (e.wet > 8 && (e.frozen > 10 || m === 'frost' || m === 'ice')) {
        e.frozen = clamp(e.frozen + 45 * b, 0, 100);
        e.wet = Math.max(0, e.wet - 35);
        this.setSurface(e.x, e.y, 'ice', 70);
        this.recordReaction('deep_freeze', e.x, e.y, 45 * b);
        reactions++;
        absorbed += Math.min(budget - absorbed, 20);
        noteHit(e.x, e.y);
      }

      if (e.hp <= 0 || absorbed >= budget) continue;

      if (e.corroded > 8) {
        const burst = Math.min(budget - absorbed, Math.max(16, e.corroded * 0.65) * b);
        e.armor = Math.max(0, e.armor - 6 * b);
        const dmg = this.applyDamageToEntity(e, burst, { ignoreArmor: true, sourceX: x, sourceY: y });
        const wallDmg = this.damageWallsInRadius(e.x, e.y, 1.8, 28 * b, 1.3);
        e.corroded = Math.max(0, e.corroded - 20);
        this.recordReaction('acid_corrosion', e.x, e.y, Math.max(dmg, wallDmg, 14));
        reactions++;
        absorbed += Math.min(budget - absorbed, Math.max(dmg + wallDmg * 0.5, 14));
        noteHit(e.x, e.y);
      }

      if (e.hp <= 0 || absorbed >= budget) continue;

      if (e.poisoned > 8 && (e.burning > 8 || m === 'heat' || m === 'poison')) {
        const dmg = this.applyDamageToEntity(e, Math.min(budget - absorbed, 24 * b), {
          ignoreArmor: true,
          sourceX: e.x,
          sourceY: e.y,
        });
        e.poisoned = Math.max(0, e.poisoned - 25);
        this.recordReaction('toxic_flash', e.x, e.y, Math.max(22 * b, dmg));
        reactions++;
        absorbed += Math.min(budget - absorbed, Math.max(dmg, 16));
        noteHit(e.x, e.y);
      }
    }

    return {
      absorbed: Math.min(budget, absorbed),
      reactions,
      ...(firstHitPos ? { hitPos: firstHitPos } : {}),
    };
  }

  /* ----------------------------------------------------------------------- */
  /* Simulation Step                                                         */
  /* ----------------------------------------------------------------------- */

  speedFactor(e: RpgEntity): number {
    let f = 1;
    for (const v of e.haste.values()) f *= Math.max(0.1, v);
    for (const v of e.slow.values()) f *= clamp(v, 0.1, 1);
    if (e.slimed > 10) f *= clamp(1 - e.slimed * 0.0055, 0.35, 1);
    if (e.frozen >= 60) return 0;
    if (e.statuses.has('frozen')) f *= 0.3;
    if (e.anchored >= 0.85) return 0;
    if (e.anchored > 0) f *= 1 - e.anchored * 0.85;
    return f;
  }

  casterHasteFactor(): number {
    const c = this.caster;
    return c && c.hp > 0 ? this.speedFactor(c) : 1;
  }

  step(dt: number): void {
    if (!(dt > 0) || !Number.isFinite(dt)) return;
    const h = Math.min(dt, 0.1);

    // 1. Update surfaces (decay, cross-tile reactions, acid dissolving adjacent walls)
    this.stepSurfaces(h);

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

    // 2. Sync entity-attached spatial barriers and fields
    for (const bar of [...this.barriers.values()]) {
      if (bar.entityId !== undefined) {
        const owner = this.getEntity(bar.entityId);
        if (!owner || owner.hp <= 0) {
          this.shatterBarrier(bar);
        } else {
          this.syncEntityBarrier(bar, owner);
        }
      }
    }
    for (const f of this.fields.values()) {
      if (f.entityId !== undefined) {
        const owner = this.getEntity(f.entityId);
        if (owner && owner.hp > 0) {
          this.syncEntityField(f, owner);
        }
      }
    }

    // 3. Reset dynamic per-step field properties on alive entities
    const alive = this.alive();
    const fieldSpeedMult = new Map<number, number>();
    const fieldDampExtra = new Map<number, number>();
    for (const e of alive) {
      e.cloaked = 0;
      e.anchored = 0;
      e.levitating = false;
      e.vulnerability = 1 + e.corroded * 0.012;
      for (const hk of [...e.haste.keys()]) {
        if (hk < 0) e.haste.delete(hk);
      }
      fieldSpeedMult.set(e.id, 1);
      fieldDampExtra.set(e.id, 0);
    }

    // 4. Apply persistent spatial fields
    for (const f of this.fields.values()) {
      for (const e of alive) {
        if (f.teamFilter && e.team !== f.teamFilter) continue;
        const cont = this.fieldContainsEntity(f, e);
        if (!cont.inside) continue;
        const dx = e.x - f.x;
        const dy = e.y - f.y;
        const d = cont.dist;
        const fall = cont.falloff;
        const s = f.strength;
        switch (f.kind) {
          case 'attract': {
            if (f.sourceId !== undefined && e.id === f.sourceId) break;
            if (d > 0.15) {
              const accel = 9.5 * Math.max(0.1, s) * fall;
              e.vx -= (dx / d) * accel * h;
              e.vy -= (dy / d) * accel * h;
            }
            break;
          }
          case 'repel': {
            if (f.sourceId !== undefined && e.id === f.sourceId) {
              break;
            }
            if (d <= 1e-4 && f.sourceId === undefined && e.team === 'player') {
              break;
            }
            const nx = d > 1e-5 ? dx / d : e.team === 'enemy' ? 1 : -1;
            const ny = d > 1e-5 ? dy / d : 0;
            const accel = 10.5 * Math.max(0.1, s) * fall;
            e.vx += nx * accel * h;
            e.vy += ny * accel * h;
            break;
          }
          case 'vortex': {
            if (f.sourceId !== undefined && e.id === f.sourceId) break;
            const nx = d > 1e-5 ? dx / d : 1;
            const ny = d > 1e-5 ? dy / d : 0;
            // Tangential swirl + mild inward pull
            const tx = -ny;
            const ty = nx;
            const swirl = 11.0 * s * fall;
            const pull = 3.5 * Math.abs(s) * fall;
            e.vx += (tx * swirl - nx * pull) * h;
            e.vy += (ty * swirl - ny * pull) * h;
            break;
          }
          case 'levitate': {
            e.levitating = true;
            fieldSpeedMult.set(e.id, (fieldSpeedMult.get(e.id) ?? 1) * (1 + clamp(s * 0.15, 0, 0.6)));
            break;
          }
          case 'accelerate': {
            const srcTeam =
              f.team ?? (f.sourceId !== undefined ? this.getEntity(f.sourceId)?.team : undefined);
            const friendlyCast = srcTeam === 'player' || srcTeam === 'ally';
            // Avoid hasting enemy goblins inside a caster's aura unless centered specifically on them
            if (friendlyCast && e.team === 'enemy' && d > e.radius + 0.65) {
              break;
            }
            const boost = 1 + clamp(s * 0.55, 0.1, 2.5);
            e.haste.set(-f.id, boost);
            const spd = Math.hypot(e.vx, e.vy);
            if (spd > 0.15) {
              const nextSpd = Math.min(24, spd * (1 + clamp(s * 0.7, 0.15, 2.2) * h));
              const ratio = nextSpd / spd;
              e.vx *= ratio;
              e.vy *= ratio;
            }
            break;
          }
          case 'damp': {
            if (f.sourceId !== undefined && e.id === f.sourceId) break;
            const slow = 1 / (1 + Math.max(0.1, s) * 0.85);
            fieldSpeedMult.set(e.id, (fieldSpeedMult.get(e.id) ?? 1) * slow);
            fieldDampExtra.set(e.id, (fieldDampExtra.get(e.id) ?? 0) + Math.max(0.1, s) * 6);
            break;
          }
          case 'weaken': {
            if (f.sourceId !== undefined && e.id === f.sourceId) break;
            e.vulnerability += Math.max(0.1, s) * 0.55 * fall;
            break;
          }
          case 'anchor': {
            if (f.sourceId !== undefined && e.id === f.sourceId) break;
            e.anchored = clamp(e.anchored + Math.max(0.5, s) * fall, 0, 1);
            break;
          }
          case 'cloak': {
            const srcTeam =
              f.team ?? (f.sourceId !== undefined ? this.getEntity(f.sourceId)?.team : undefined);
            if (srcTeam !== undefined && !isFriendlyRpgTeam(srcTeam, e.team)) {
              break;
            }
            e.cloaked = clamp(e.cloaked + Math.max(0.6, s) * fall, 0, 1);
            break;
          }
        }
      }
    }

    // 5. Apply spring tethers
    for (const tether of this.tethers.values()) {
      const ea = tether.aEntityId !== undefined ? this.getEntity(tether.aEntityId) : undefined;
      const eb = tether.bEntityId !== undefined ? this.getEntity(tether.bEntityId) : undefined;
      if (tether.aEntityId !== undefined && (!ea || ea.hp <= 0)) continue;
      if (tether.bEntityId !== undefined && (!eb || eb.hp <= 0)) continue;
      const ax = ea ? ea.x : tether.ax;
      const ay = ea ? ea.y : tether.ay;
      const bx = eb ? eb.x : tether.bx;
      const by = eb ? eb.y : tether.by;
      const dx = bx - ax;
      const dy = by - ay;
      const d = Math.hypot(dx, dy);
      if (d < 1e-6) continue;
      const stretch = d - tether.restLength;
      if (stretch <= 0) continue;
      const nx = dx / d;
      const ny = dy / d;
      const rvx = (eb ? eb.vx : 0) - (ea ? ea.vx : 0);
      const rvy = (eb ? eb.vy : 0) - (ea ? ea.vy : 0);
      const vAlong = rvx * nx + rvy * ny;
      const force = Math.max(0, tether.stiffness * stretch + tether.damping * vAlong);
      if (ea && ea.anchored < 0.9) {
        const accel = (force / Math.max(10, ea.mass)) * (1 - ea.anchored * 0.8);
        ea.vx += nx * accel * h;
        ea.vy += ny * accel * h;
      }
      if (eb && eb.anchored < 0.9) {
        const accel = (force / Math.max(10, eb.mass)) * (1 - eb.anchored * 0.8);
        eb.vx -= nx * accel * h;
        eb.vy -= ny * accel * h;
      }
    }

    // 6. Status DoTs, surface exposure, coatings decay, AI & melee combat, motion
    for (const e of alive) {
      if (e.hp <= 0) continue;

      // Imbue timer
      if (e.imbued) {
        e.imbued.remaining -= h;
        if (e.imbued.remaining <= 0) e.imbued = null;
      }

      // Ground surface effects (skipped while levitating)
      if (!e.levitating) {
        const surf = this.getSurface(e.x, e.y);
        if (surf && surf.amount > 0) {
          switch (surf.kind) {
            case 'water':
              e.wet = clamp(e.wet + 24 * h, 0, 100);
              e.burning = Math.max(0, e.burning - 28 * h);
              break;
            case 'oil':
              e.oiled = clamp(e.oiled + 22 * h, 0, 100);
              if (e.burning > 8) {
                this.igniteOilBurst(e.x, e.y, 1.0);
              }
              break;
            case 'fire':
              e.burning = clamp(e.burning + 24 * h, 0, 100);
              e.frozen = Math.max(0, e.frozen - 25 * h);
              this.applyDamageToEntity(e, 9 * h, { sourceX: e.x, sourceY: e.y });
              if (e.oiled > 12) this.igniteOilBurst(e.x, e.y, 1.0);
              if (e.gunpowdered > 12) {
                e.gunpowdered = 0;
                this.detonateGunpowder(e.x, e.y, 1.0);
              }
              break;
            case 'lava':
              e.burning = clamp(e.burning + 42 * h, 0, 100);
              e.frozen = Math.max(0, e.frozen - 45 * h);
              this.applyDamageToEntity(e, 26 * h, { sourceX: e.x, sourceY: e.y });
              if (e.gunpowdered > 10) {
                e.gunpowdered = 0;
                this.detonateGunpowder(e.x, e.y, 1.1);
              }
              break;
            case 'acid':
              e.corroded = clamp(e.corroded + 22 * h, 0, 100);
              e.armor = Math.max(0, e.armor - 4.5 * h);
              this.applyDamageToEntity(e, 11 * h, { ignoreArmor: true, sourceX: e.x, sourceY: e.y });
              break;
            case 'poison':
              e.poisoned = clamp(e.poisoned + 20 * h, 0, 100);
              break;
            case 'slime':
              e.slimed = clamp(e.slimed + 26 * h, 0, 100);
              break;
            case 'ice':
              e.frozen = clamp(e.frozen + 12 * h, 0, 100);
              break;
            case 'gunpowder':
              e.gunpowdered = clamp(e.gunpowdered + 25 * h, 0, 100);
              if (e.burning > 8 || e.charged > 20) {
                e.gunpowdered = 0;
                this.detonateGunpowder(e.x, e.y, 1.0);
              }
              break;
            case 'blood':
              e.bleeding = clamp(e.bleeding + 10 * h, 0, 100);
              break;
          }
        }
      }

      if (e.hp <= 0) continue;

      // Ongoing status damage & armor strip
      if (e.burning > 1) {
        const oilFactor = e.oiled > 10 ? 1.65 : 1.0;
        this.applyDamageToEntity(e, e.burning * 0.22 * oilFactor * h, { sourceX: e.x, sourceY: e.y });
      }
      if (e.poisoned > 1) {
        this.applyDamageToEntity(e, e.poisoned * 0.18 * h, { ignoreArmor: true, sourceX: e.x, sourceY: e.y });
      }
      if (e.bleeding > 1) {
        this.applyDamageToEntity(e, e.bleeding * 0.14 * h, { ignoreArmor: true, sourceX: e.x, sourceY: e.y });
      }
      if (e.corroded > 1) {
        e.armor = Math.max(0, e.armor - e.corroded * 0.08 * h);
        this.applyDamageToEntity(e, e.corroded * 0.12 * h, { ignoreArmor: true, sourceX: e.x, sourceY: e.y });
      }

      // Status decay
      e.burning *= Math.exp(-0.28 * h);
      e.frozen *= Math.exp(-0.18 * h);
      e.wet *= Math.exp(-0.08 * h);
      e.oiled *= Math.exp(-0.06 * h);
      e.charged *= Math.exp(-0.55 * h);
      e.poisoned *= Math.exp(-0.16 * h);
      e.corroded *= Math.exp(-0.14 * h);
      e.slimed *= Math.exp(-0.20 * h);
      e.bleeding *= Math.exp(-0.18 * h);
      e.gunpowdered *= Math.exp(-0.04 * h);
      e.fear *= Math.exp(-0.42 * h);

      // Update discrete status tag set
      for (const p of this.predicates) {
        const v = e[p.field];
        if (p.above ? v > p.threshold : v < p.threshold) e.statuses.add(p.name);
        else e.statuses.delete(p.name);
      }
      if (e.cloaked >= 0.5) e.statuses.add('cloaked');
      else e.statuses.delete('cloaked');
      if (e.anchored >= 0.5) e.statuses.add('anchored');
      else e.statuses.delete('anchored');
      if (e.vulnerability > 1.15) e.statuses.add('weakened');
      else e.statuses.delete('weakened');
      if (e.barriers.size > 0) e.statuses.add('shielded');
      else e.statuses.delete('shielded');
      if (e.levitating) e.statuses.add('levitating');
      else e.statuses.delete('levitating');

      if (e.hp <= 0) continue;

      // Cooldown tick
      if (e.meleeCooldown > 0) {
        const cdScale = e.statuses.has('frozen') ? 0.35 : 1;
        e.meleeCooldown = Math.max(0, e.meleeCooldown - h * cdScale);
      }

      // AI & Melee Combat
      let wx = 0;
      let wy = 0;
      const fSpeed = this.speedFactor(e) * (fieldSpeedMult.get(e.id) ?? 1);

      if (e.team === 'enemy' && fSpeed > 0) {
        // Enemies search nearest NON-CLOAKED player or ally
        let target: RpgEntity | null = null;
        let bestDist = Infinity;
        for (const cand of alive) {
          if (cand.hp <= 0 || cand.team === 'enemy') continue;
          if (cand.cloaked >= 0.5) continue; // Cloak genuinely hides target from aggro!
          const d = Math.hypot(cand.x - e.x, cand.y - e.y);
          if (d < bestDist) {
            bestDist = d;
            target = cand;
          }
        }
        if (target) {
          const dx = target.x - e.x;
          const dy = target.y - e.y;
          const dirSign = e.statuses.has('afraid') ? -1 : 1;
          const reach = e.radius + target.radius + e.meleeRange;
          if (dirSign > 0 && bestDist <= reach) {
            if (e.meleeCooldown <= 0) {
              this.performMeleeStrike(e, target);
            }
          } else if (bestDist > 0.1) {
            wx = (dirSign * dx * e.speed) / bestDist;
            wy = (dirSign * dy * e.speed) / bestDist;
          }
        } else if (e.goal) {
          const dx = e.goal.x - e.x;
          const dy = e.goal.y - e.y;
          const d = Math.hypot(dx, dy);
          if (d > 0.25) {
            const dirSign = e.statuses.has('afraid') ? -1 : 1;
            wx = (dirSign * dx * e.speed * 0.7) / d;
            wy = (dirSign * dy * e.speed * 0.7) / d;
          }
        }
      } else if (e.team === 'ally' && fSpeed > 0) {
        let target: RpgEntity | null = null;
        let bestDist = Infinity;
        for (const cand of alive) {
          if (cand.hp <= 0 || cand.team !== 'enemy') continue;
          if (cand.cloaked >= 0.5) continue;
          const d = Math.hypot(cand.x - e.x, cand.y - e.y);
          if (d < bestDist) {
            bestDist = d;
            target = cand;
          }
        }
        if (target) {
          const dx = target.x - e.x;
          const dy = target.y - e.y;
          const reach = e.radius + target.radius + e.meleeRange;
          if (bestDist <= reach) {
            if (e.meleeCooldown <= 0) this.performMeleeStrike(e, target);
          } else if (bestDist > 0.1) {
            wx = (dx * e.speed) / bestDist;
            wy = (dy * e.speed) / bestDist;
          }
        } else if (e.goal) {
          const dx = e.goal.x - e.x;
          const dy = e.goal.y - e.y;
          const d = Math.hypot(dx, dy);
          if (d > 0.2) {
            wx = (dx * e.speed) / d;
            wy = (dy * e.speed) / d;
          }
        }
      } else if (e.goal && fSpeed > 0) {
        const dx = e.goal.x - e.x;
        const dy = e.goal.y - e.y;
        const d = Math.hypot(dx, dy);
        if (d > 0.15) {
          const dirSign = e.statuses.has('afraid') ? -1 : 1;
          wx = (dirSign * dx * e.speed) / d;
          wy = (dirSign * dy * e.speed) / d;
        }
      }

      // Anchor suppresses external knockback too
      const knockScale = 1 - e.anchored * 0.9;
      e.walkX = wx * fSpeed;
      e.walkY = wy * fSpeed;
      const nx = e.x + (e.vx * knockScale + e.walkX) * h;
      const ny = e.y + (e.vy * knockScale + e.walkY) * h;

      if (!this.isBlockedForEntity(e, nx, e.y)) {
        e.x = clamp(nx, e.radius, this.w - e.radius);
      } else {
        e.vx = 0;
        e.walkX = 0;
      }
      if (!this.isBlockedForEntity(e, e.x, ny)) {
        e.y = clamp(ny, e.radius, this.h - e.radius);
      } else {
        e.vy = 0;
        e.walkY = 0;
      }

      const onIce = !e.levitating && this.getSurface(e.x, e.y)?.kind === 'ice';
      const baseDamp = e.levitating ? 1.5 : onIce ? 1.1 : 4.5;
      const damp = Math.exp(-(baseDamp + (fieldDampExtra.get(e.id) ?? 0)) * h);
      e.vx *= damp;
      e.vy *= damp;
    }

    // 7. Gentle entity-entity separation
    for (let i = 0; i < alive.length; i++) {
      const a = alive[i]!;
      if (a.hp <= 0) continue;
      for (let j = i + 1; j < alive.length; j++) {
        const b = alive[j]!;
        if (b.hp <= 0) continue;
        const dx = b.x - a.x;
        const dy = b.y - a.y;
        const d = Math.hypot(dx, dy);
        const minD = a.radius + b.radius;
        if (d < minD && d > 1e-6) {
          const push = (minD - d) * 0.35;
          const nx = dx / d;
          const ny = dy / d;
          if (a.anchored < 0.8 && !this.isWall(a.x - nx * push, a.y - ny * push)) {
            a.x = clamp(a.x - nx * push, a.radius, this.w - a.radius);
            a.y = clamp(a.y - ny * push, a.radius, this.h - a.radius);
          }
          if (b.anchored < 0.8 && !this.isWall(b.x + nx * push, b.y + ny * push)) {
            b.x = clamp(b.x + nx * push, b.radius, this.w - b.radius);
            b.y = clamp(b.y + ny * push, b.radius, this.h - b.radius);
          }
        }
      }
    }

    // Re-sync entity-attached barriers and fields after motion so live positions match exactly
    for (const bar of this.barriers.values()) {
      if (bar.entityId !== undefined) {
        const owner = this.getEntity(bar.entityId);
        if (owner && owner.hp > 0) {
          this.syncEntityBarrier(bar, owner);
        }
      }
    }
    for (const f of this.fields.values()) {
      if (f.entityId !== undefined) {
        const owner = this.getEntity(f.entityId);
        if (owner && owner.hp > 0) {
          this.syncEntityField(f, owner);
        }
      }
    }

    this.t += h;
  }

  private performMeleeStrike(attacker: RpgEntity, target: RpgEntity): void {
    attacker.meleeCooldown = 0.9;
    this.meleeHits++;
    this.applyDamageToEntity(target, attacker.meleeDamage, {
      sourceX: attacker.x,
      sourceY: attacker.y,
    });
    // If attacker is imbued with a reagent, apply reagent coating on melee hit!
    if (attacker.imbued) {
      this.applyMeasureAt(target.x, target.y, attacker.imbued.reagent, attacker.imbued.strength, {
        radius: 0.65,
        sourceEntityId: attacker.id,
        sourceTeam: attacker.team,
      });
    }
  }

  private isBlockedForEntity(e: RpgEntity, nx: number, ny: number): boolean {
    if (this.isWall(nx, ny)) return true;
    // Spatial wall barriers and dome/shaped barriers (including caster-bound domes!) block hostile entry
    for (const bar of [...this.barriers.values()]) {
      if (bar.entityId !== undefined && bar.entityId === e.id) continue;
      const barTeam =
        bar.team ??
        (bar.entityId !== undefined ? this.getEntity(bar.entityId)?.team : undefined) ??
        (bar.sourceId !== undefined ? this.getEntity(bar.sourceId)?.team : undefined);
      if (barTeam !== undefined && isFriendlyRpgTeam(barTeam, e.team)) continue;

      if (bar.x2 !== undefined && bar.y2 !== undefined) {
        const wallR = Math.max(0.2, bar.radius);
        const dNow = pointToSegmentDist(e.x, e.y, bar.x, bar.y, bar.x2, bar.y2);
        const dNext = pointToSegmentDist(nx, ny, bar.x, bar.y, bar.x2, bar.y2);
        if (dNext < e.radius + wallR && dNext < dNow) {
          this.damageBarrier(bar.id, Math.max(2, e.meleeDamage * 0.2));
          return true;
        }
      } else if (bar.locus?.shape?.kind === 'cone') {
        const inNow = pointInConeSector(bar, e.x, e.y, 0, 0.05);
        const inNext = pointInConeSector(bar, nx, ny, e.radius * 0.5, 0.08);
        const dNow = Math.hypot(e.x - bar.x, e.y - bar.y);
        const dNext = Math.hypot(nx - bar.x, ny - bar.y);
        if (!inNow && inNext && dNext < dNow) {
          this.damageBarrier(bar.id, Math.max(2, e.meleeDamage * 0.2));
          return true;
        }
      } else if (isNonDiskShape(bar.locus)) {
        const dNow = Math.hypot(e.x - bar.x, e.y - bar.y);
        const dNext = Math.hypot(nx - bar.x, ny - bar.y);
        const inNow = pointInBarrierShape(bar, e.x, e.y, -0.08);
        const inNext = pointInBarrierShape(bar, nx, ny, e.radius * 0.5);
        if (!inNow && inNext && dNext < dNow) {
          this.damageBarrier(bar.id, Math.max(2, e.meleeDamage * 0.2));
          return true;
        }
      } else {
        const dNow = Math.hypot(e.x - bar.x, e.y - bar.y);
        const dNext = Math.hypot(nx - bar.x, ny - bar.y);
        if (dNow >= bar.radius - 0.1 && dNext < bar.radius + e.radius * 0.5 && dNext < dNow) {
          // Hostile melee banging against a standalone or caster-bound dome damages the dome honestly!
          this.damageBarrier(bar.id, Math.max(2, e.meleeDamage * 0.2));
          return true;
        }
      }
    }
    return false;
  }

  private stepSurfaces(dt: number): void {
    const entries = [...this.surfaces.entries()];
    for (const [k, s] of entries) {
      if (!this.surfaces.has(k)) continue;
      s.ttl -= dt;
      if (s.kind === 'fire') s.amount -= 8 * dt;
      else if (s.kind === 'acid') s.amount -= 3.5 * dt;
      else s.amount -= 0.8 * dt;

      if (s.ttl <= 0 || s.amount <= 0.02) {
        this.surfaces.delete(k);
        continue;
      }

      const [tx, ty] = parseTileKey(k);
      if (s.kind === 'acid') {
        // Acid dissolves adjacent walls while consuming itself
        for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
          const nk = tileKey(tx + dx, ty + dy);
          const wall = this.walls.get(nk);
          if (wall && wall.hp > 0) {
            const dissolve = Math.min(wall.hp, 14 * dt);
            wall.hp -= dissolve;
            s.amount -= dissolve * 0.4;
            if (wall.hp <= 0) this.walls.delete(nk);
          }
        }
      } else if (s.kind === 'fire' || s.kind === 'lava') {
        // Adjacent oil/gunpowder/wood/ice/water interactions
        for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]] as const) {
          const nk = tileKey(tx + dx, ty + dy);
          const ns = this.surfaces.get(nk);
          if (ns?.kind === 'oil') {
            this.surfaces.set(nk, { kind: 'fire', amount: 85, ttl: SURFACE_DEFAULT_TTL.fire });
            this.igniteOilBurst(tx + dx + 0.5, ty + dy + 0.5, 0.9);
          } else if (ns?.kind === 'gunpowder') {
            this.surfaces.delete(nk);
            this.detonateGunpowder(tx + dx + 0.5, ty + dy + 0.5, 1.0);
          } else if (s.kind === 'lava' && ns?.kind === 'water') {
            this.surfaces.delete(k);
            this.surfaces.delete(nk);
            this.quenchLavaWaterAt(tx, ty);
            break;
          }
          const wall = this.walls.get(nk);
          if (wall && wall.mat === 'wood') {
            wall.hp -= (s.kind === 'lava' ? 22 : 12) * dt;
            if (wall.hp <= 0) {
              this.walls.delete(nk);
              this.surfaces.set(nk, { kind: 'fire', amount: 75, ttl: SURFACE_DEFAULT_TTL.fire });
            }
          } else if (wall && wall.mat === 'ice') {
            wall.hp -= (s.kind === 'lava' ? 36 : 20) * dt;
            if (wall.hp <= 0) {
              this.walls.delete(nk);
              this.surfaces.set(nk, { kind: 'water', amount: 70, ttl: SURFACE_DEFAULT_TTL.water });
            }
          }
        }
      }
    }
  }

  /* ----------------------------------------------------------------------- */
  /* Adapter Operations (Strictly Honest Absorption)                         */
  /* ----------------------------------------------------------------------- */

  applyMeasureAt(
    x: number,
    y: number,
    measure: string,
    amount: number,
    opts: RpgMeasureOpts = {},
  ): { absorbed: number; hitEntities: number[]; reactions: number } {
    const m = normalizeMeasure(measure);
    if (!(amount > 0) || !Number.isFinite(amount) || !SUPPORTED_MEASURES.has(m)) {
      return { absorbed: 0, hitEntities: [], reactions: 0 };
    }

    const radius = Math.max(0.35, opts.radius ?? 1.5);
    const falloff = Math.max(0, opts.falloff ?? 0.5);
    const hitEntities: number[] = [];
    let reactions = 0;

    const candidates = this.alive()
      .filter((e) => e.id !== opts.ignoreEntityId)
      .map((e) => ({ e, d: Math.hypot(e.x - x, e.y - y) }))
      .filter(({ e, d }) => d <= radius + e.radius)
      .sort((a, b) => a.d - b.d);

    const weightOf = (d: number): number =>
      Math.max(0.15, Math.pow(clamp(1 - d / (radius + 0.5), 0.1, 1), falloff));

    const distributeTo = (list: typeof candidates, budget: number): number[] => {
      if (list.length === 0 || budget <= 0) return [];
      const ws = list.map((c) => weightOf(c.d));
      const sum = ws.reduce((a, b) => a + b, 0) || 1;
      return ws.map((w) => (budget * w) / sum);
    };

    const srcTeam: RpgTeam | undefined =
      opts.sourceTeam ??
      (opts.sourceEntityId !== undefined ? this.getEntity(opts.sourceEntityId)?.team : undefined);
    const rxOpts: RpgCatalyzeOpts | undefined =
      opts.ignoreEntityId !== undefined || opts.locus !== undefined
        ? {
            ...(opts.ignoreEntityId !== undefined ? { ignoreEntityId: opts.ignoreEntityId } : {}),
            ...(opts.locus !== undefined ? { locus: opts.locus } : {}),
          }
        : undefined;

    // 1. Direct Damage
    if (m === 'damage') {
      let absorbed = this.interceptBarriersAt(x, y, radius, amount, opts, 1.0);
      const remAfterBar = Math.max(0, amount - absorbed);
      if (remAfterBar > 0 && candidates.length > 0) {
        const shares = distributeTo(candidates, remAfterBar);
        candidates.forEach(({ e }, idx) => {
          const s = shares[idx]!;
          const used = this.applyDamageToEntity(e, s, { sourceX: x, sourceY: y });
          if (used > 0) {
            absorbed += used;
            hitEntities.push(e.id);
          }
        });
      }
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0) {
        absorbed += this.damageWallsInRadius(x, y, radius, rem, 1.0);
      }
      const rem2 = Math.max(0, amount - absorbed);
      if (rem2 > 0) {
        absorbed += this.damageSpatialBarriersInRadius(x, y, radius, rem2, opts);
      }
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 2. Cohesion (strictly friendly team healing + wall repair)
    if (m === 'cohesion') {
      let absorbed = 0;
      const injured = candidates.filter(({ e }) => {
        if (!(e.hp < e.maxHp || e.armor < e.maxArmor)) return false;
        if (srcTeam !== undefined && !isFriendlyRpgTeam(srcTeam, e.team)) return false;
        return true;
      });
      const shares = distributeTo(injured, amount);
      injured.forEach(({ e }, idx) => {
        const s = shares[idx]!;
        const hpRoom = e.maxHp - e.hp;
        const heal = Math.min(hpRoom, s);
        e.hp += heal;
        let used = heal;
        const left = s - heal;
        if (left > 0 && e.armor < e.maxArmor) {
          const armorMend = Math.min(e.maxArmor - e.armor, left * 0.5);
          e.armor += armorMend;
          used += armorMend * 2;
        }
        if (used > 0) {
          absorbed += used;
          hitEntities.push(e.id);
        }
      });
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0) {
        // Repair damaged walls in radius
        for (const [k, wall] of this.walls) {
          if (absorbed >= amount) break;
          if (wall.hp >= wall.maxHp) continue;
          const [tx, ty] = parseTileKey(k);
          if (Math.hypot(tx + 0.5 - x, ty + 0.5 - y) <= radius + 0.5) {
            const room = wall.maxHp - wall.hp;
            const mend = Math.min(room, amount - absorbed);
            wall.hp += mend;
            absorbed += mend;
          }
        }
      }
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 3. Mana (recharges friendly barriers + mild arcane impact on enemies)
    if (m === 'mana') {
      let absorbed = 0;
      for (const bar of this.barriers.values()) {
        if (absorbed >= amount) break;
        if (bar.hp >= bar.maxHp) continue;
        if (barrierDist(bar, x, y) <= radius + bar.radius) {
          const room = bar.maxHp - bar.hp;
          const addHp = Math.min(room, amount - absorbed);
          bar.hp += addHp;
          if (bar.entityId !== undefined) {
            const eb = this.getEntity(bar.entityId)?.barriers.get(bar.id);
            if (eb) eb.hp = bar.hp;
          }
          absorbed += addHp;
        }
      }
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0 && candidates.length > 0) {
        const shares = distributeTo(candidates, rem);
        candidates.forEach(({ e }, idx) => {
          const s = shares[idx]!;
          const used = this.applyDamageToEntity(e, s * 0.45, { sourceX: x, sourceY: y }) / 0.45;
          if (used > 0) {
            absorbed += Math.min(s, used);
            hitEntities.push(e.id);
          }
        });
      }
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 4. Kinetic (barriers intercept first + real velocity impulse + blunt wall impact)
    if (m === 'kinetic') {
      let absorbed = this.interceptBarriersAt(x, y, radius, amount, opts, 0.85);
      const remAfterBar = Math.max(0, amount - absorbed);
      if (remAfterBar > 0 && candidates.length > 0) {
        const shares = distributeTo(candidates, remAfterBar);
        candidates.forEach(({ e }, idx) => {
          const s = shares[idx]!;
          const dx = opts.dirX !== undefined ? opts.dirX : e.x - x;
          const dy = opts.dirY !== undefined ? opts.dirY : e.y - y;
          const d = Math.hypot(dx, dy);
          const nx = d > 1e-5 ? dx / d : 1;
          const ny = d > 1e-5 ? dy / d : 0;
          const dv = Math.sqrt((2 * s * 14) / Math.max(10, e.mass)) * (1 - e.anchored * 0.85);
          e.vx += nx * dv;
          e.vy += ny * dv;
          const blunt = this.applyDamageToEntity(e, s * 0.2, { sourceX: x, sourceY: y });
          absorbed += Math.max(s * (1 - e.anchored * 0.5), blunt);
          hitEntities.push(e.id);
        });
      }
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0) {
        absorbed += this.damageWallsInRadius(x, y, radius, rem, 0.55);
      }
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 5. Heat (barriers intercept first + thermal burn + surface ignition)
    if (m === 'heat') {
      let absorbed = this.interceptBarriersAt(x, y, radius, amount, opts, 0.9);
      const remAfterBar = Math.max(0, amount - absorbed);
      if (remAfterBar > 0 && candidates.length > 0) {
        const shares = distributeTo(candidates, remAfterBar * 0.75);
        candidates.forEach(({ e }, idx) => {
          const s = shares[idx]!;
          const prevBurn = e.burning;
          const prevFrost = e.frozen;
          e.frozen = Math.max(0, e.frozen - s * 0.6);
          e.burning = clamp(e.burning + s * 0.65, 0, 100);
          const dmgUsed = this.applyDamageToEntity(e, s * 0.45, { sourceX: x, sourceY: y });
          const statusUsed = (e.burning - prevBurn) + (prevFrost - e.frozen) * 0.5;
          const used = Math.min(s, Math.max(dmgUsed, statusUsed));
          if (used > 0) {
            absorbed += used;
            hitEntities.push(e.id);
          }
          if (e.oiled > 10) {
            reactions += this.igniteOilBurst(e.x, e.y, 1.0, rxOpts);
          }
          if (e.gunpowdered > 10) {
            e.gunpowdered = 0;
            reactions += this.detonateGunpowder(e.x, e.y, 1.0, rxOpts);
          }
        });
      }

      // Surface & wall heat interactions (closest tiles first)
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0) {
        const tiles: Array<{ tx: number; ty: number; d: number }> = [];
        const x0 = Math.max(0, Math.floor(x - radius));
        const x1 = Math.min(this.w - 1, Math.floor(x + radius));
        const y0 = Math.max(0, Math.floor(y - radius));
        const y1 = Math.min(this.h - 1, Math.floor(y + radius));
        for (let ty = y0; ty <= y1; ty++) {
          for (let tx = x0; tx <= x1; tx++) {
            const d = Math.hypot(tx + 0.5 - x, ty + 0.5 - y);
            if (d <= radius && this.allowReactionTile(tx, ty, rxOpts)) tiles.push({ tx, ty, d });
          }
        }
        tiles.sort((a, b) => a.d - b.d);
        let budget = rem;
        for (const { tx, ty } of tiles) {
          if (budget <= 1e-4 || (absorbed > 0 && budget <= 0.25)) break;
          const k = tileKey(tx, ty);
          const wall = this.walls.get(k);
          if (wall && (wall.mat === 'ice' || wall.mat === 'wood')) {
            const dmg = Math.min(wall.hp, budget);
            wall.hp -= dmg;
            budget -= dmg;
            absorbed += dmg;
            if (wall.hp <= 0) {
              this.walls.delete(k);
              this.surfaces.set(k, {
                kind: wall.mat === 'ice' ? 'water' : 'fire',
                amount: 70,
                ttl: wall.mat === 'ice' ? SURFACE_DEFAULT_TTL.water : SURFACE_DEFAULT_TTL.fire,
              });
              reactions++;
            }
            continue;
          }
          const surf = this.surfaces.get(k);
          if (surf?.kind === 'oil') {
            this.surfaces.set(k, { kind: 'fire', amount: 90, ttl: SURFACE_DEFAULT_TTL.fire });
            reactions += this.igniteOilBurst(tx + 0.5, ty + 0.5, 1.0, rxOpts);
            const cost = Math.min(budget, 20);
            budget -= cost;
            absorbed += cost;
          } else if (surf?.kind === 'gunpowder') {
            this.surfaces.delete(k);
            reactions += this.detonateGunpowder(tx + 0.5, ty + 0.5, 1.0, rxOpts);
            const cost = Math.min(budget, 20);
            budget -= cost;
            absorbed += cost;
          } else if (surf?.kind === 'ice') {
            surf.kind = 'water';
            const cost = Math.min(budget, 18);
            budget -= cost;
            absorbed += cost;
            reactions++;
          } else if (surf?.kind === 'water') {
            const evap = Math.min(surf.amount, budget * 1.2);
            surf.amount -= evap;
            if (surf.amount <= 1) this.surfaces.delete(k);
            budget -= evap / 1.2;
            absorbed += evap / 1.2;
          } else if (!wall) {
            const added = this.setSurface(tx, ty, 'fire', Math.min(budget, 45));
            budget -= added;
            absorbed += added;
          }
        }
      }
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 6. Frost (barriers intercept first + deep freeze)
    if (m === 'frost') {
      let absorbed = this.interceptBarriersAt(x, y, radius, amount, opts, 0.85);
      const remAfterBar = Math.max(0, amount - absorbed);
      if (remAfterBar > 0 && candidates.length > 0) {
        const shares = distributeTo(candidates, remAfterBar * 0.8);
        candidates.forEach(({ e }, idx) => {
          const s = shares[idx]!;
          const prevF = e.frozen;
          const prevB = e.burning;
          const wetBonus = e.wet > 10 ? 1.85 : 1.0;
          e.burning = Math.max(0, e.burning - s * 0.7);
          e.frozen = clamp(e.frozen + s * 0.75 * wetBonus, 0, 100);
          const dmgUsed = this.applyDamageToEntity(e, s * 0.25, { sourceX: x, sourceY: y });
          const used = Math.min(s, Math.max(dmgUsed, (e.frozen - prevF) + (prevB - e.burning) * 0.5));
          if (used > 0) {
            absorbed += used;
            hitEntities.push(e.id);
          }
          if (e.wet > 10) {
            e.wet = Math.max(0, e.wet - 35);
            this.setSurface(e.x, e.y, 'ice', 75);
            this.recordReaction('deep_freeze', e.x, e.y, s);
            reactions++;
          }
        });
      }

      const rem = Math.max(0, amount - absorbed);
      if (rem > 0) {
        const tiles: Array<{ tx: number; ty: number; d: number }> = [];
        const x0 = Math.max(0, Math.floor(x - radius));
        const x1 = Math.min(this.w - 1, Math.floor(x + radius));
        const y0 = Math.max(0, Math.floor(y - radius));
        const y1 = Math.min(this.h - 1, Math.floor(y + radius));
        for (let ty = y0; ty <= y1; ty++) {
          for (let tx = x0; tx <= x1; tx++) {
            const d = Math.hypot(tx + 0.5 - x, ty + 0.5 - y);
            if (d <= radius) tiles.push({ tx, ty, d });
          }
        }
        tiles.sort((a, b) => a.d - b.d);
        let budget = rem;
        for (const { tx, ty } of tiles) {
          if (budget <= 1e-4 || (absorbed > 0 && budget <= 0.25)) break;
          const k = tileKey(tx, ty);
          const surf = this.surfaces.get(k);
          if (surf?.kind === 'water') {
            surf.kind = 'ice';
            surf.ttl = SURFACE_DEFAULT_TTL.ice;
            const cost = Math.min(budget, 20);
            budget -= cost;
            absorbed += cost;
            reactions++;
          } else if (surf?.kind === 'lava') {
            this.surfaces.delete(k);
            this.quenchLavaWaterAt(tx, ty);
            const cost = Math.min(budget, 25);
            budget -= cost;
            absorbed += cost;
            reactions++;
          } else if (surf?.kind === 'fire') {
            this.surfaces.delete(k);
            const cost = Math.min(budget, 15);
            budget -= cost;
            absorbed += cost;
          }
        }
      }
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 7. Electric (barriers intercept first + 2x vs wet/bloody + chain conduction + gunpowder spark)
    if (m === 'electric') {
      let absorbed = this.interceptBarriersAt(x, y, radius, amount, opts, 1.0);
      const remAfterBar = Math.max(0, amount - absorbed);
      const shocked = new Set<number>();
      if (remAfterBar > 0 && candidates.length > 0) {
        const shares = distributeTo(candidates, remAfterBar);
        candidates.forEach(({ e }, idx) => {
          const s = shares[idx]!;
          const surf = this.getSurface(e.x, e.y);
          const wetMult =
            e.wet > 8 || surf?.kind === 'water'
              ? 2.0
              : e.bleeding > 8 || surf?.kind === 'blood'
                ? 1.5
                : 1.0;
          const dmgUsed = this.applyDamageToEntity(e, s * 0.75 * wetMult, { sourceX: x, sourceY: y }) / (0.75 * wetMult);
          const prevC = e.charged;
          e.charged = clamp(e.charged + s * 0.85, 0, 100);
          const used = Math.min(s, Math.max(dmgUsed, e.charged - prevC));
          if (used > 0) {
            absorbed += used;
            hitEntities.push(e.id);
            shocked.add(e.id);
          }
          if (e.gunpowdered > 10) {
            e.gunpowdered = 0;
            reactions += this.detonateGunpowder(e.x, e.y, 1.0, rxOpts);
          }
        });
      }

      if (remAfterBar > 0) {
        // Chain across puddles / wet neighbors / metal walls
        reactions += this.conductElectricChain(x, y, remAfterBar * 0.55, 1.0, shocked, rxOpts);

        // Ignite gunpowder tiles in radius
        const x0 = Math.max(0, Math.floor(x - radius));
        const x1 = Math.min(this.w - 1, Math.floor(x + radius));
        const y0 = Math.max(0, Math.floor(y - radius));
        const y1 = Math.min(this.h - 1, Math.floor(y + radius));
        for (let ty = y0; ty <= y1; ty++) {
          for (let tx = x0; tx <= x1; tx++) {
            if (Math.hypot(tx + 0.5 - x, ty + 0.5 - y) > radius) continue;
            const k = tileKey(tx, ty);
            if (this.surfaces.get(k)?.kind === 'gunpowder') {
              this.surfaces.delete(k);
              reactions += this.detonateGunpowder(tx + 0.5, ty + 0.5, 1.0, rxOpts);
              absorbed = Math.min(amount, absorbed + 18);
            }
          }
        }
      }
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 8. Radiance (sears hostiles, cleanses & heals friendlies)
    if (m === 'radiance') {
      let absorbed = 0;
      const shares = distributeTo(candidates, amount);
      candidates.forEach(({ e }, idx) => {
        const s = shares[idx]!;
        const isHostile = srcTeam !== undefined ? !isFriendlyRpgTeam(srcTeam, e.team) : e.team === 'enemy';
        if (isHostile) {
          const bonus = e.poisoned > 8 || e.corroded > 8 ? 1.35 : 1.0;
          const used = this.applyDamageToEntity(e, s * 0.65 * bonus, { sourceX: x, sourceY: y }) / (0.65 * bonus);
          const prevB = e.burning;
          e.burning = clamp(e.burning + s * 0.25, 0, 100);
          const taken = Math.min(s, Math.max(used, e.burning - prevB));
          if (taken > 0) {
            absorbed += taken;
            hitEntities.push(e.id);
          }
        } else {
          const heal = Math.min(e.maxHp - e.hp, s * 0.5);
          e.hp += heal;
          const cleansed =
            Math.min(e.poisoned, s * 0.6) + Math.min(e.corroded, s * 0.6) + Math.min(e.fear * 40, s * 0.4);
          e.poisoned = Math.max(0, e.poisoned - s * 0.6);
          e.corroded = Math.max(0, e.corroded - s * 0.6);
          e.fear = Math.max(0, e.fear - s * 0.02);
          const taken = Math.min(s, heal * 2 + cleansed);
          if (taken > 0) {
            absorbed += taken;
            hitEntities.push(e.id);
          }
        }
      });
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 9. Fear (emotional status)
    if (m === 'fear') {
      let absorbed = 0;
      const shares = distributeTo(candidates, amount);
      candidates.forEach(({ e }, idx) => {
        const s = shares[idx]!;
        const prev = e.fear;
        e.fear = clamp(e.fear + s * 0.025, 0, 1);
        const delta = (e.fear - prev) / 0.025;
        if (delta > 0) {
          absorbed += Math.min(s, delta);
          hitEntities.push(e.id);
        }
      });
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 10. Solid wall materials (`stone`, `wood`, `metal`, `ice`)
    if (WALL_SET.has(m)) {
      const wallMat = m as WallMaterial;
      let absorbed = 0;
      const costPerWall = WALL_DEFAULTS[wallMat].hp * 0.22;
      const occupied = new Set(
        this.alive().map((e) => tileKey(Math.floor(e.x), Math.floor(e.y))),
      );
      const tiles: Array<{ tx: number; ty: number; d: number }> = [];
      const x0 = Math.max(0, Math.floor(x - radius));
      const x1 = Math.min(this.w - 1, Math.floor(x + radius));
      const y0 = Math.max(0, Math.floor(y - radius));
      const y1 = Math.min(this.h - 1, Math.floor(y + radius));
      for (let ty = y0; ty <= y1; ty++) {
        for (let tx = x0; tx <= x1; tx++) {
          const d = Math.hypot(tx + 0.5 - x, ty + 0.5 - y);
          if (d > radius) continue;
          const k = tileKey(tx, ty);
          if (occupied.has(k) || this.isWall(tx + 0.5, ty + 0.5)) continue;
          tiles.push({ tx, ty, d });
        }
      }
      tiles.sort((a, b) => a.d - b.d);
      const minWallCost = 4;
      let rem = amount;
      for (const tile of tiles) {
        if (rem < minWallCost) break;
        const spent = Math.min(rem, costPerWall);
        const frac = clamp(spent / costPerWall, 0.12, 1);
        this.buildWall(tile.tx, tile.ty, wallMat, WALL_DEFAULTS[wallMat].hp * frac);
        absorbed += spent;
        rem -= spent;
      }
      // Ice also chills entities; stone/metal deals blunt impact if entities occupy center
      if (rem > 0 && candidates.length > 0) {
        const shares = distributeTo(candidates, rem);
        candidates.forEach(({ e }, idx) => {
          const s = shares[idx]!;
          if (wallMat === 'ice') {
            const prevF = e.frozen;
            e.frozen = clamp(e.frozen + s * 0.65, 0, 100);
            const used = Math.min(s, e.frozen - prevF);
            if (used > 0) {
              absorbed += used;
              hitEntities.push(e.id);
            }
          } else {
            const used = this.applyDamageToEntity(e, s * 0.4, { sourceX: x, sourceY: y }) / 0.4;
            if (used > 0) {
              absorbed += Math.min(s, used);
              hitEntities.push(e.id);
            }
          }
        });
      }
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    // 11. Liquid / powder / alchemical surface materials
    if (SURFACE_SET.has(m)) {
      const sk = m as SurfaceKind;
      let absorbed =
        sk === 'acid' || sk === 'lava'
          ? this.interceptBarriersAt(x, y, radius, amount, opts, 1.0)
          : 0;
      const remAfterBar = Math.max(0, amount - absorbed);
      const entityBudget = candidates.length > 0 && remAfterBar > 0 ? remAfterBar * 0.55 : 0;
      const shares = distributeTo(candidates, entityBudget);
      candidates.forEach(({ e }, idx) => {
        const s = shares[idx]!;
        let used = 0;
        switch (sk) {
          case 'water': {
            const prevW = e.wet;
            const prevB = e.burning;
            e.wet = clamp(e.wet + s * 1.1, 0, 100);
            e.burning = Math.max(0, e.burning - s * 1.2);
            used = Math.min(s, (e.wet - prevW) + (prevB - e.burning) * 0.5);
            break;
          }
          case 'oil': {
            const prev = e.oiled;
            e.oiled = clamp(e.oiled + s * 1.1, 0, 100);
            used = Math.min(s, e.oiled - prev);
            if (e.burning > 8) reactions += this.igniteOilBurst(e.x, e.y, 1.0, rxOpts);
            break;
          }
          case 'lava': {
            const prevB = e.burning;
            e.burning = clamp(e.burning + s * 0.9, 0, 100);
            const dmgUsed = this.applyDamageToEntity(e, s * 0.75, { sourceX: x, sourceY: y });
            used = Math.min(s, Math.max(dmgUsed, e.burning - prevB));
            break;
          }
          case 'acid': {
            const prevC = e.corroded;
            const prevA = e.armor;
            e.corroded = clamp(e.corroded + s * 0.9, 0, 100);
            e.armor = Math.max(0, e.armor - s * 0.28);
            const dmgUsed = this.applyDamageToEntity(e, s * 0.55, { ignoreArmor: true, sourceX: x, sourceY: y });
            used = Math.min(s, Math.max(dmgUsed, (e.corroded - prevC) + (prevA - e.armor) * 2));
            break;
          }
          case 'poison': {
            const prevP = e.poisoned;
            e.poisoned = clamp(e.poisoned + s * 1.0, 0, 100);
            const dmgUsed = this.applyDamageToEntity(e, s * 0.3, { ignoreArmor: true, sourceX: x, sourceY: y });
            used = Math.min(s, Math.max(dmgUsed, e.poisoned - prevP));
            break;
          }
          case 'gunpowder': {
            const prevG = e.gunpowdered;
            e.gunpowdered = clamp(e.gunpowdered + s * 1.1, 0, 100);
            used = Math.min(s, e.gunpowdered - prevG);
            if (e.burning > 8 || e.charged > 20) {
              e.gunpowdered = 0;
              reactions += this.detonateGunpowder(e.x, e.y, 1.0, rxOpts);
            }
            break;
          }
          case 'blood': {
            const prevBl = e.bleeding;
            e.bleeding = clamp(e.bleeding + s * 0.95, 0, 100);
            used = Math.min(s, e.bleeding - prevBl);
            break;
          }
          case 'slime': {
            const prevSl = e.slimed;
            e.slimed = clamp(e.slimed + s * 1.1, 0, 100);
            used = Math.min(s, e.slimed - prevSl);
            break;
          }
          default:
            break;
        }
        if (used > 0) {
          absorbed += used;
          hitEntities.push(e.id);
        }
      });

      // Acid also corrodes walls in radius
      if (sk === 'acid' && amount - absorbed > 0) {
        absorbed += this.damageWallsInRadius(x, y, radius, (amount - absorbed) * 0.5, 1.1);
      }

      // Deposit remaining onto ground tiles
      const rem = Math.max(0, amount - absorbed);
      if (rem > 0) {
        const tiles: Array<{ tx: number; ty: number; d: number }> = [];
        const x0 = Math.max(0, Math.floor(x - radius));
        const x1 = Math.min(this.w - 1, Math.floor(x + radius));
        const y0 = Math.max(0, Math.floor(y - radius));
        const y1 = Math.min(this.h - 1, Math.floor(y + radius));
        for (let ty = y0; ty <= y1; ty++) {
          for (let tx = x0; tx <= x1; tx++) {
            const d = Math.hypot(tx + 0.5 - x, ty + 0.5 - y);
            if (d <= radius && !this.isWall(tx + 0.5, ty + 0.5)) {
              tiles.push({ tx, ty, d });
            }
          }
        }
        tiles.sort((a, b) => a.d - b.d);
        let budget = rem;
        for (const t of tiles) {
          if (budget <= 1e-4 || (absorbed > 0 && budget <= 0.25)) break;
          const share = Math.min(budget, Math.max(15, rem / Math.max(1, tiles.length) * 1.4));
          const added = this.setSurface(t.tx, t.ty, sk, share);
          if (added > 0) {
            absorbed += added;
            budget -= added;
          }
        }
      }
      return { absorbed: Math.min(amount, absorbed), hitEntities, reactions };
    }

    return { absorbed: 0, hitEntities: [], reactions: 0 };
  }

  private damageWallsInRadius(
    x: number,
    y: number,
    radius: number,
    budget: number,
    scale: number,
  ): number {
    if (!(budget > 0)) return 0;
    const targets: Array<{ k: string; wall: RpgWall }> = [];
    for (const [k, wall] of this.walls) {
      if (wall.hp <= 0) continue;
      const [tx, ty] = parseTileKey(k);
      if (Math.hypot(tx + 0.5 - x, ty + 0.5 - y) <= radius + 0.5) {
        targets.push({ k, wall });
      }
    }
    if (targets.length === 0) return 0;
    const share = budget / targets.length;
    let used = 0;
    for (const { k, wall } of targets) {
      const hardness = WALL_DEFAULTS[wall.mat].hardness;
      const maxRaw = (wall.hp * hardness) / Math.max(0.1, scale);
      const spent = Math.min(share, maxRaw);
      wall.hp = Math.max(0, wall.hp - (spent * scale) / hardness);
      used += spent;
      if (wall.hp <= 0) this.walls.delete(k);
    }
    return Math.min(budget, used);
  }

  private shouldBarrierIntercept(
    bar: SpatialBarrier,
    x: number,
    y: number,
    radius: number,
    opts: RpgMeasureOpts,
  ): boolean {
    const casterId = opts.sourceEntityId ?? opts.ignoreEntityId;
    if (bar.entityId !== undefined) {
      if (
        (opts.sourceEntityId !== undefined && bar.entityId === opts.sourceEntityId) ||
        (opts.ignoreEntityId !== undefined && bar.entityId === opts.ignoreEntityId)
      ) {
        return false;
      }
    }
    if (
      casterId !== undefined &&
      bar.sourceId === casterId &&
      (bar.sourceTag === 'projectile' || bar.sourceTag === 'boomerang' || bar.sourceTag === 'orbit')
    ) {
      return false;
    }
    if (bar.x2 !== undefined && bar.y2 !== undefined) {
      const wallR = Math.max(0.2, bar.radius);
      return pointToSegmentDist(x, y, bar.x, bar.y, bar.x2, bar.y2) <= wallR + Math.max(0.55, radius * 0.75);
    }
    if (bar.locus?.shape?.kind === 'cone') {
      return pointInConeSector(bar, x, y, radius + 0.2, 0.12);
    }
    if (isNonDiskShape(bar.locus) && bar.locus) {
      return pointInSpatialLocus([x * TILE, y * TILE, 0], bar.locus, 2, (radius + 0.2) * TILE).inside;
    }
    const d = Math.hypot(bar.x - x, bar.y - y);
    if (bar.entityId !== undefined) {
      // Allow rim & exterior hits on caster-bound domes when attack comes from outside
      return d <= bar.radius + radius + 0.25;
    }
    return d >= bar.radius - 0.5 && d <= bar.radius + radius + 0.25;
  }

  private interceptBarriersAt(
    x: number,
    y: number,
    radius: number,
    budget: number,
    opts: RpgMeasureOpts,
    dmgScale = 1.0,
  ): number {
    if (!(budget > 0) || !(dmgScale > 0)) return 0;
    let used = 0;
    for (const bar of [...this.barriers.values()]) {
      if (used >= budget) break;
      if (!this.shouldBarrierIntercept(bar, x, y, radius, opts)) continue;
      const res = this.damageBarrier(bar.id, (budget - used) * dmgScale);
      used += Math.min(budget - used, res.absorbed / dmgScale);
    }
    return Math.min(budget, used);
  }

  private damageSpatialBarriersInRadius(
    x: number,
    y: number,
    radius: number,
    budget: number,
    opts: RpgMeasureOpts = {},
  ): number {
    if (!(budget > 0)) return 0;
    let used = 0;
    for (const bar of [...this.barriers.values()]) {
      if (used >= budget) break;
      if (bar.entityId !== undefined) {
        if (
          (opts.sourceEntityId !== undefined && bar.entityId === opts.sourceEntityId) ||
          (opts.ignoreEntityId !== undefined && bar.entityId === opts.ignoreEntityId)
        ) {
          continue;
        }
      }
      const hit =
        bar.locus?.shape?.kind === 'cone'
          ? pointInConeSector(bar, x, y, radius + 0.2, 0.12)
          : isNonDiskShape(bar.locus) && bar.locus
            ? pointInSpatialLocus([x * TILE, y * TILE, 0], bar.locus, 2, radius * TILE).inside
            : barrierDist(bar, x, y) <= radius + bar.radius;
      if (hit) {
        const res = this.damageBarrier(bar.id, budget - used);
        used += res.absorbed;
      }
    }
    return Math.min(budget, used);
  }

  transmuteAt(
    x: number,
    y: number,
    radius: number,
    targetMeasure: string,
    budget: number,
  ): { absorbed: number; converted: number } {
    const m = normalizeMeasure(targetMeasure);
    if (!(budget > 0) || !(radius > 0)) return { absorbed: 0, converted: 0 };
    if (m === 'kinetic' || m === 'sand') {
      // Ground-to-sand / kinetic pulverize: crumbles solid masonry walls into loose rubble
      const costPerTile = 22;
      let absorbed = 0;
      let converted = 0;
      const tiles: Array<{ tx: number; ty: number; d: number }> = [];
      const x0 = Math.max(0, Math.floor(x - radius));
      const x1 = Math.min(this.w - 1, Math.floor(x + radius));
      const y0 = Math.max(0, Math.floor(y - radius));
      const y1 = Math.min(this.h - 1, Math.floor(y + radius));
      for (let ty = y0; ty <= y1; ty++) {
        for (let tx = x0; tx <= x1; tx++) {
          const d = Math.hypot(tx + 0.5 - x, ty + 0.5 - y);
          if (d <= radius && this.walls.has(tileKey(tx, ty))) tiles.push({ tx, ty, d });
        }
      }
      tiles.sort((a, b) => a.d - b.d);
      for (const { tx, ty } of tiles) {
        if (absorbed + costPerTile * 0.4 > budget) break;
        const k = tileKey(tx, ty);
        if (!this.walls.has(k)) continue;
        this.walls.delete(k);
        absorbed += Math.min(costPerTile, budget - absorbed);
        converted++;
      }
      return { absorbed: Math.min(budget, absorbed), converted };
    }
    const isWallTarget = WALL_SET.has(m);
    const isSurfaceTarget = SURFACE_SET.has(m);
    if (!isWallTarget && !isSurfaceTarget) return { absorbed: 0, converted: 0 };

    const costPerTile = 24;
    let absorbed = 0;
    let converted = 0;
    const tiles: Array<{ tx: number; ty: number; d: number }> = [];
    const x0 = Math.max(0, Math.floor(x - radius));
    const x1 = Math.min(this.w - 1, Math.floor(x + radius));
    const y0 = Math.max(0, Math.floor(y - radius));
    const y1 = Math.min(this.h - 1, Math.floor(y + radius));
    for (let ty = y0; ty <= y1; ty++) {
      for (let tx = x0; tx <= x1; tx++) {
        const d = Math.hypot(tx + 0.5 - x, ty + 0.5 - y);
        if (d <= radius) tiles.push({ tx, ty, d });
      }
    }
    tiles.sort((a, b) => a.d - b.d);

    for (const { tx, ty } of tiles) {
      if (absorbed + costPerTile * 0.5 > budget) break;
      const k = tileKey(tx, ty);
      const wall = this.walls.get(k);
      const surf = this.surfaces.get(k);

      if (isWallTarget && !isSurfaceTarget) {
        // Convert existing different wall or existing surface into target wall
        if (wall && wall.mat !== m) {
          this.buildWall(tx, ty, m as WallMaterial);
          absorbed += Math.min(costPerTile, budget - absorbed);
          converted++;
        } else if (!wall && surf) {
          const occupied = this.alive().some(
            (e) => Math.hypot(e.x - (tx + 0.5), e.y - (ty + 0.5)) < e.radius + 0.4,
          );
          if (!occupied) {
            this.buildWall(tx, ty, m as WallMaterial);
            absorbed += Math.min(costPerTile, budget - absorbed);
            converted++;
          }
        }
      } else if (isSurfaceTarget) {
        if (wall && wall.mat !== m) {
          this.walls.delete(k);
          this.setSurface(tx, ty, m as SurfaceKind, 75);
          absorbed += Math.min(costPerTile, budget - absorbed);
          converted++;
        } else if (surf && surf.kind !== m) {
          this.surfaces.delete(k);
          this.setSurface(tx, ty, m as SurfaceKind, Math.max(60, surf.amount));
          absorbed += Math.min(costPerTile, budget - absorbed);
          converted++;
        }
      }
    }
    return { absorbed: Math.min(budget, absorbed), converted };
  }

  excavateAt(
    x: number,
    y: number,
    radius: number,
    power: number,
    hardness = 1.0,
  ): { absorbed: number; carved: number; hitPos?: [number, number] } {
    if (!(power > 0) || !(radius > 0)) return { absorbed: 0, carved: 0 };
    const hScale = Math.max(0.1, hardness);
    const candidates: Array<{ k: string; tx: number; ty: number; d: number; wall: RpgWall }> = [];
    for (const [k, wall] of this.walls) {
      if (wall.hp <= 0) continue;
      const [tx, ty] = parseTileKey(k);
      const d = Math.hypot(tx + 0.5 - x, ty + 0.5 - y);
      if (d <= radius + 0.5) candidates.push({ k, tx, ty, d, wall });
    }
    candidates.sort((a, b) => a.d - b.d);
    let rem = power;
    let absorbed = 0;
    let carved = 0;
    let hitPos: [number, number] | undefined;

    for (const c of candidates) {
      if (rem <= 1e-6) break;
      const effHardness = WALL_DEFAULTS[c.wall.mat].hardness * hScale;
      const needed = c.wall.hp * effHardness;
      const spent = Math.min(rem, needed);
      c.wall.hp -= spent / effHardness;
      rem -= spent;
      absorbed += spent;
      if (!hitPos) hitPos = [c.tx + 0.5, c.ty + 0.5];
      if (c.wall.hp <= 1e-6) {
        this.walls.delete(c.k);
        carved++;
      }
    }
    return { absorbed: Math.min(power, absorbed), carved, ...(hitPos ? { hitPos } : {}) };
  }

  dispelAt(
    x: number,
    y: number,
    radius: number,
    strength: number,
    opts: RpgDispelOpts = {},
  ): { absorbed: number; dispelled: number } {
    if (!(strength > 0) || !(radius > 0)) return { absorbed: 0, dispelled: 0 };
    let rem = strength;
    let absorbed = 0;
    let dispelled = 0;

    const srcTeam: RpgTeam | undefined =
      opts.sourceTeam ??
      (opts.sourceId !== undefined ? this.getEntity(opts.sourceId)?.team : undefined) ??
      this.caster?.team;
    const isFriendlyTeam = (team: RpgTeam | undefined): boolean => {
      if (team === undefined || srcTeam === undefined) return false;
      return srcTeam === 'enemy' ? team === 'enemy' : team === 'player' || team === 'ally';
    };

    // 1. Dispel hostile/enemy fields (preserve all fields owned by the dispelling caster / friendly team)
    for (const [fid, f] of [...this.fields.entries()]) {
      if (rem <= 1e-6) break;
      if (Math.hypot(f.x - x, f.y - y) > radius + f.radius) continue;
      const fTeam = f.team ?? (f.sourceId !== undefined ? this.getEntity(f.sourceId)?.team : undefined);
      const isFriendlyOwned =
        (opts.sourceId !== undefined && f.sourceId === opts.sourceId) ||
        isFriendlyTeam(fTeam);
      if (isFriendlyOwned) continue;
      const cost = Math.max(12, Math.abs(f.strength) * 18);
      if (rem >= cost * 0.5) {
        this.fields.delete(fid);
        const spent = Math.min(rem, cost);
        rem -= spent;
        absorbed += spent;
        dispelled++;
      }
    }

    // 2. Dispel hostile/neutral barriers (never shatter friendly caster/ally sanctuary barriers)
    for (const bar of [...this.barriers.values()]) {
      if (rem <= 1e-6) break;
      if (barrierDist(bar, x, y) > radius + bar.radius) continue;
      const barTeam =
        bar.team ??
        (bar.entityId !== undefined ? this.getEntity(bar.entityId)?.team : undefined) ??
        (bar.sourceId !== undefined ? this.getEntity(bar.sourceId)?.team : undefined);
      if (isFriendlyTeam(barTeam)) continue;
      const res = this.damageBarrier(bar.id, rem);
      if (res.absorbed > 0) {
        rem -= res.absorbed;
        absorbed += res.absorbed;
        if (res.broken) dispelled++;
      }
    }

    // 3. Sever hostile or mixed tethers touching radius
    for (const [tid, tether] of [...this.tethers.entries()]) {
      if (rem <= 1e-6) break;
      const ea = tether.aEntityId !== undefined ? this.getEntity(tether.aEntityId) : undefined;
      const eb = tether.bEntityId !== undefined ? this.getEntity(tether.bEntityId) : undefined;
      if (ea && eb && isFriendlyTeam(ea.team) && isFriendlyTeam(eb.team)) continue;
      const ax = ea ? ea.x : tether.ax;
      const ay = ea ? ea.y : tether.ay;
      const bx = eb ? eb.x : tether.bx;
      const by = eb ? eb.y : tether.by;
      if (pointToSegmentDist(x, y, ax, ay, bx, by) <= radius) {
        this.tethers.delete(tid);
        const spent = Math.min(rem, 15);
        rem -= spent;
        absorbed += spent;
        dispelled++;
      }
    }

    // 4. Cleanse negative debuffs on allies; strip positive buffs on enemies
    for (const e of this.alive()) {
      if (rem <= 1e-6) break;
      if (Math.hypot(e.x - x, e.y - y) > radius + e.radius) continue;
      let cleared = 0;
      const drain = (val: number, rate: number): number => {
        const take = Math.min(val, rem * rate);
        cleared += take;
        rem = Math.max(0, rem - take / rate);
        return val - take;
      };

      if (!isFriendlyTeam(e.team) && srcTeam !== undefined) {
        // Hostile target: strip haste & cloak buffs
        if (e.haste.size > 0 && rem >= 5) {
          e.haste.clear();
          cleared += 8;
          rem = Math.max(0, rem - 8);
        }
        if (e.cloaked > 0 && rem > 0) {
          const cTake = Math.min(e.cloaked, rem * 0.08);
          e.cloaked = Math.max(0, e.cloaked - cTake);
          const cost = cTake / 0.08;
          cleared += cost;
          rem = Math.max(0, rem - cost);
        }
      } else {
        // Friendly target (or neutral dispel): cleanse negative debuffs without stripping haste
        e.burning = drain(e.burning, 1.2);
        e.frozen = drain(e.frozen, 1.2);
        e.poisoned = drain(e.poisoned, 1.2);
        e.corroded = drain(e.corroded, 1.2);
        e.charged = drain(e.charged, 1.2);
        e.bleeding = drain(e.bleeding, 1.2);
        e.slimed = drain(e.slimed, 1.2);
        if (e.fear > 0 && rem > 0) {
          const fTake = Math.min(e.fear, rem * 0.04);
          e.fear -= fTake;
          const cost = fTake / 0.04;
          cleared += cost;
          rem = Math.max(0, rem - cost);
        }
        if (e.anchored > 0 && rem > 0) {
          const aTake = Math.min(e.anchored, rem * 0.06);
          e.anchored = Math.max(0, e.anchored - aTake);
          const cost = aTake / 0.06;
          cleared += cost;
          rem = Math.max(0, rem - cost);
        }
        if (e.slow.size > 0 && rem >= 5) {
          e.slow.clear();
          cleared += 8;
          rem = Math.max(0, rem - 8);
        }
      }
      if (cleared > 0) {
        absorbed += cleared;
        dispelled++;
      }
    }

    return { absorbed: Math.min(strength, absorbed), dispelled };
  }

  imbueAt(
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
    const targets = this.alive().filter((e) => Math.hypot(e.x - x, e.y - y) <= radius + e.radius);
    if (targets.length === 0) return { absorbed: 0, count: 0 };
    const share = amount / targets.length;
    let absorbed = 0;
    let count = 0;
    for (const e of targets) {
      const cap = 45;
      const used = Math.min(share, cap);
      e.imbued = {
        reagent: m,
        remaining: Math.max(duration, e.imbued?.reagent === m ? e.imbued.remaining : 0),
        strength: Math.max(used, e.imbued?.reagent === m ? e.imbued.strength : 0),
      };

      // Also increment the matching physical reagent coating so querySubstance & catalyzeAt detect it
      const coatGain = clamp(used * 1.15, 16, 55);
      switch (m) {
        case 'oil':
          e.oiled = clamp(e.oiled + coatGain, 0, 100);
          break;
        case 'water':
          e.wet = clamp(e.wet + coatGain, 0, 100);
          e.burning = Math.max(0, e.burning - coatGain * 0.5);
          break;
        case 'acid':
          e.corroded = clamp(e.corroded + coatGain, 0, 100);
          break;
        case 'poison':
          e.poisoned = clamp(e.poisoned + coatGain, 0, 100);
          break;
        case 'slime':
          e.slimed = clamp(e.slimed + coatGain, 0, 100);
          break;
        case 'blood':
          e.bleeding = clamp(e.bleeding + coatGain, 0, 100);
          break;
        case 'gunpowder':
          e.gunpowdered = clamp(e.gunpowdered + coatGain, 0, 100);
          break;
        case 'lava':
        case 'heat':
          e.burning = clamp(e.burning + coatGain, 0, 100);
          break;
        case 'ice':
        case 'frost':
          e.frozen = clamp(e.frozen + coatGain, 0, 100);
          break;
        case 'electric':
          e.charged = clamp(e.charged + coatGain, 0, 100);
          break;
        default:
          break;
      }

      // Paint a light ground trace beneath imbued target (leaving headroom below 100 for distill)
      if (SURFACE_SET.has(m)) {
        const traceAmt = m === 'lava' ? clamp(used * 0.45, 12, 22) : clamp(used * 0.65, 14, 32);
        const traceTtl = m === 'lava' ? 6 : undefined;
        this.setSurface(e.x, e.y, m as SurfaceKind, traceAmt, traceTtl);
      }

      absorbed += used;
      count++;
    }
    return { absorbed: Math.min(amount, absorbed), count };
  }

  catalyzeAt(
    x: number,
    y: number,
    radius: number,
    boost: number,
    amount: number,
    catalystMeasure?: string,
    opts?: RpgCatalyzeOpts,
  ): { absorbed: number; reactions: number; hitPos?: [number, number] } {
    if (!(amount > 0) || !(radius > 0)) return { absorbed: 0, reactions: 0 };
    const b = clamp(boost, 0.4, 3.0);
    const res = this.runReactionsInRadius(x, y, radius, b, amount, catalystMeasure, opts);
    let reactions = res.reactions;
    let absorbed = res.absorbed;
    let hitPos = res.hitPos;

    // Also amplify active status DoTs on primed entities in radius if budget remains
    for (const e of this.alive()) {
      if (absorbed >= amount) break;
      if (!this.allowReactionEntity(e, opts)) continue;
      if (Math.hypot(e.x - x, e.y - y) > radius + e.radius) continue;
      const primed =
        e.burning + e.poisoned + e.corroded + e.bleeding + e.charged + e.frozen;
      if (primed < 8) continue;
      const burst = Math.min(amount - absorbed, primed * 0.45 * b);
      const dmg = this.applyDamageToEntity(e, burst, { sourceX: x, sourceY: y });
      if (dmg > 0) {
        absorbed += dmg;
        reactions++;
        if (!hitPos) hitPos = [e.x, e.y];
        this.recordReaction('catalyze_flare', e.x, e.y, dmg);
      }
    }

    return {
      absorbed: Math.min(amount, absorbed),
      reactions,
      ...(hitPos ? { hitPos } : {}),
    };
  }

  teleportEntity(
    entityId: number,
    targetX: number,
    targetY: number,
  ): { moved: boolean; dist: number; pos: [number, number] } {
    const e = this.getEntity(entityId);
    if (!e || e.hp <= 0) return { moved: false, dist: 0, pos: [0, 0] };
    if (e.anchored >= 0.5) return { moved: false, dist: 0, pos: [e.x, e.y] };

    const tx = clamp(targetX, e.radius, this.w - e.radius);
    const ty = clamp(targetY, e.radius, this.h - e.radius);
    if (this.isWall(tx, ty)) {
      return { moved: false, dist: 0, pos: [e.x, e.y] };
    }
    const d = Math.hypot(tx - e.x, ty - e.y);
    e.x = tx;
    e.y = ty;
    for (const f of this.fields.values()) {
      if (f.entityId === e.id) {
        this.syncEntityField(f, e);
      }
    }
    for (const bar of this.barriers.values()) {
      if (bar.entityId === e.id) {
        this.syncEntityBarrier(bar, e);
      }
    }
    return { moved: d > 1e-4, dist: d, pos: [e.x, e.y] };
  }

  swapEntities(aId: number, bId: number): { swapped: boolean; dist: number } {
    if (aId === bId) return { swapped: false, dist: 0 };
    const a = this.getEntity(aId);
    const b = this.getEntity(bId);
    if (!a || !b || a.hp <= 0 || b.hp <= 0) return { swapped: false, dist: 0 };
    if (a.anchored >= 0.5 || b.anchored >= 0.5) return { swapped: false, dist: 0 };
    const d = Math.hypot(b.x - a.x, b.y - a.y);
    const ax = a.x;
    const ay = a.y;
    a.x = b.x;
    a.y = b.y;
    b.x = ax;
    b.y = ay;
    for (const f of this.fields.values()) {
      if (f.entityId === a.id) {
        this.syncEntityField(f, a);
      } else if (f.entityId === b.id) {
        this.syncEntityField(f, b);
      }
    }
    for (const bar of this.barriers.values()) {
      if (bar.entityId === a.id) {
        this.syncEntityBarrier(bar, a);
      } else if (bar.entityId === b.id) {
        this.syncEntityBarrier(bar, b);
      }
    }
    return { swapped: true, dist: d };
  }

  raycast(
    ox: number,
    oy: number,
    dx: number,
    dy: number,
    maxRange: number,
    ignoreEntityId?: number,
  ): RpgRaycastHit | null {
    const len = Math.hypot(dx, dy);
    if (len < 1e-9 || !(maxRange > 0)) return null;
    const ux = dx / len;
    const uy = dy / len;
    const stepSize = 0.08;
    const steps = Math.max(1, Math.ceil(maxRange / stepSize));
    const alive = this.alive();

    for (let i = 1; i <= steps; i++) {
      const dist = Math.min(maxRange, (i / steps) * maxRange);
      const px = ox + ux * dist;
      const py = oy + uy * dist;

      // 1. Walls / bounds
      if (this.isWall(px, py)) {
        const fx = px - Math.floor(px);
        const fy = py - Math.floor(py);
        const dMinX = Math.min(fx, 1 - fx);
        const dMinY = Math.min(fy, 1 - fy);
        const nx = dMinX < dMinY ? (fx < 0.5 ? -1 : 1) : 0;
        const ny = dMinX < dMinY ? 0 : fy < 0.5 ? -1 : 1;
        return {
          kind: 'wall',
          x: px,
          y: py,
          nx: nx || -ux,
          ny: ny || -uy,
          dist,
          tile: [Math.floor(px), Math.floor(py)],
        };
      }

      // 2. Spatial barriers (skip caster's own entity-bound or projectile-borne shield barriers; respect exact shapes)
      for (const bar of this.barriers.values()) {
        if (bar.entityId !== undefined && bar.entityId === ignoreEntityId) continue;
        if (
          ignoreEntityId !== undefined &&
          bar.sourceId === ignoreEntityId &&
          (bar.sourceTag === 'projectile' || bar.sourceTag === 'boomerang' || bar.sourceTag === 'orbit')
        ) {
          continue;
        }
        if (bar.x2 !== undefined && bar.y2 !== undefined) {
          const wallR = Math.max(0.16, bar.radius);
          const originDist = pointToSegmentDist(ox, oy, bar.x, bar.y, bar.x2, bar.y2);
          const ptDist = pointToSegmentDist(px, py, bar.x, bar.y, bar.x2, bar.y2);
          const hitsWall =
            originDist > wallR
              ? ptDist <= wallR
              : (ignoreEntityId === undefined || bar.sourceId !== ignoreEntityId) && ptDist <= 0.16;
          if (hitsWall) {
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
          const originOut = !pointInConeSector(bar, ox, oy, 0, 0.02);
          if (originOut && Math.hypot(px - bar.x, py - bar.y) > 0.25 && pointInConeSector(bar, px, py, 0, 0.02)) {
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
          if (originOut && pointInBarrierShape(bar, px, py, 0)) {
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
          const originOut = !pointInBarrierShape(bar, ox, oy, 0);
          if (originOut && pointInBarrierShape(bar, px, py, 0)) {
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

      // 3. Alive entities
      for (const e of alive) {
        if (e.id === ignoreEntityId) continue;
        if (Math.hypot(px - e.x, py - e.y) <= e.radius) {
          const edx = px - e.x;
          const edy = py - e.y;
          const el = Math.hypot(edx, edy) || 1;
          return {
            kind: 'entity',
            x: px,
            y: py,
            nx: edx / el,
            ny: edy / el,
            dist,
            entityId: e.id,
          };
        }
      }
    }
    return null;
  }

  querySubstanceDetail(
    x: number,
    y: number,
    radius: number,
    measure: string,
    preferExcludeId?: number,
  ): { concentration: number; hitPos?: [number, number]; entityId?: number } {
    const m = normalizeMeasure(measure);
    if (!(radius > 0)) return { concentration: 0 };
    let total = 0;

    let bestTilePos: [number, number] | undefined;
    let bestTileScore = 0;
    let bestTileDist = Infinity;

    // Ground surfaces & walls
    const x0 = Math.max(0, Math.floor(x - radius));
    const x1 = Math.min(this.w - 1, Math.floor(x + radius));
    const y0 = Math.max(0, Math.floor(y - radius));
    const y1 = Math.min(this.h - 1, Math.floor(y + radius));
    for (let ty = y0; ty <= y1; ty++) {
      for (let tx = x0; tx <= x1; tx++) {
        const d = Math.hypot(tx + 0.5 - x, ty + 0.5 - y);
        if (d > radius) continue;
        const k = tileKey(tx, ty);
        let tileVal = 0;
        const surf = this.surfaces.get(k);
        if (surf) {
          if (surf.kind === m) tileVal += surf.amount;
          else if (m === 'heat' && (surf.kind === 'fire' || surf.kind === 'lava')) tileVal += surf.amount;
          else if (m === 'frost' && surf.kind === 'ice') tileVal += surf.amount;
        }
        const wall = this.walls.get(k);
        if (wall && wall.hp > 0) {
          if (wall.mat === m) tileVal += wall.hp;
          else if (m === 'frost' && wall.mat === 'ice') tileVal += wall.hp;
          else if (m === 'electric' && wall.mat === 'metal') tileVal += wall.hp * 0.25;
        }
        if (tileVal > 0) {
          total += tileVal;
          if (
            tileVal > bestTileScore ||
            (Math.abs(tileVal - bestTileScore) <= 1e-6 && d < bestTileDist)
          ) {
            bestTileScore = tileVal;
            bestTileDist = d;
            bestTilePos = [tx + 0.5, ty + 0.5];
          }
        }
      }
    }

    // Entity coatings / states (tracking the ACTUAL matching entity, not caster by default!)
    let bestEntity: RpgEntity | undefined;
    let bestEntityVal = 0;
    let bestEntityDist = Infinity;
    let fallbackSourceEntity: RpgEntity | undefined;
    let fallbackSourceVal = 0;

    for (const e of this.alive()) {
      const d = Math.hypot(e.x - x, e.y - y);
      if (d > radius + e.radius) continue;
      let val = 0;
      switch (m) {
        case 'water': val = e.wet; break;
        case 'oil': val = e.oiled; break;
        case 'heat': val = e.burning; break;
        case 'frost':
        case 'ice': val = e.frozen; break;
        case 'electric': val = e.charged; break;
        case 'poison': val = e.poisoned; break;
        case 'acid': val = e.corroded; break;
        case 'slime': val = e.slimed; break;
        case 'blood': val = e.bleeding; break;
        case 'gunpowder': val = e.gunpowdered; break;
        case 'fear': val = e.fear * 100; break;
        case 'kinetic': val = Math.hypot(e.vx + e.walkX, e.vy + e.walkY) * 10; break;
        case 'cohesion': val = e.maxHp - e.hp; break;
        case 'damage': val = e.hp; break;
        case 'mana':
          for (const b of e.barriers.values()) val += b.hp;
          break;
        default: break;
      }
      if (e.imbued && e.imbued.remaining > 0 && e.imbued.reagent === m) {
        val = Math.max(val, e.imbued.strength * 0.5);
      }
      if (val > 0) {
        total += val;
        if (preferExcludeId !== undefined && e.id === preferExcludeId) {
          if (val > fallbackSourceVal) {
            fallbackSourceVal = val;
            fallbackSourceEntity = e;
          }
        } else if (
          val > bestEntityVal ||
          (Math.abs(val - bestEntityVal) <= 1e-6 && d < bestEntityDist)
        ) {
          bestEntityVal = val;
          bestEntityDist = d;
          bestEntity = e;
        }
      }
    }

    const pickedEntity = bestEntity ?? (bestTilePos === undefined ? fallbackSourceEntity : undefined);
    if (pickedEntity) {
      return {
        concentration: total,
        hitPos: [pickedEntity.x, pickedEntity.y],
        entityId: pickedEntity.id,
      };
    }
    if (bestTilePos) {
      return {
        concentration: total,
        hitPos: bestTilePos,
      };
    }
    return { concentration: total };
  }

  querySubstance(x: number, y: number, radius: number, measure: string): number {
    return this.querySubstanceDetail(x, y, radius, measure).concentration;
  }

  metrics(): Record<string, number> {
    const goblins = this.goblins;
    const allies = this.allies;
    const caster = this.caster;
    let barrierHp = 0;
    for (const b of this.barriers.values()) barrierHp += b.hp;
    return {
      casterHp: caster?.hp ?? 0,
      goblinHp: goblins.reduce((s, e) => s + e.hp, 0),
      goblinAlive: goblins.filter((e) => e.hp > 0).length,
      allyHp: allies.reduce((s, e) => s + e.hp, 0),
      totalBurning: this.entities.reduce((s, e) => s + e.burning, 0),
      totalFrozen: this.entities.reduce((s, e) => s + e.frozen, 0),
      totalCorroded: this.entities.reduce((s, e) => s + e.corroded, 0),
      totalBarrierHp: barrierHp,
      activeBarriers: this.barriers.size,
      activeFields: this.fields.size,
      activeTethers: this.tethers.size,
      wallsRemaining: this.walls.size,
      surfaceTiles: this.surfaces.size,
      reactions: this.reactionCount,
      meleeHits: this.meleeHits,
      barriersBroken: this.barriersBrokenCount,
    };
  }
}
