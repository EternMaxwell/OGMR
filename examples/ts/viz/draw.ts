/**
 * World snapshot drawables for `viz/` -- supports ALL 6 spatial worlds (2D/3D) AND the 2 native
 * 0D graph worlds (`social` & `occult`) with full OGMR v1.0.0 material, surface, thermal,
 * barrier, field, tether, institution, sympathetic-tie, and summon visualization.
 */
import type { SpatialLocusData, SpatialShape } from '../kits/locus.ts';
import { polygonVertices } from '../kits/physical-shapes.ts';
import { makeSpatialFrame } from '../kits/spatial.ts';
import { clamp } from '../kits/util.ts';
import type { Vec3 } from '../kits/vec.ts';
import type { KinematicWorld } from '../worlds/kinematic/world.ts';
import type { OccultWorld } from '../worlds/occult/world.ts';
import type { RapierWorld } from '../worlds/rapier/world.ts';
import type { RigidWorld } from '../worlds/rigid2d/world.ts';
import { TILE, type RpgWorld, type SurfaceKind, type WallMaterial } from '../worlds/rpg/world.ts';
import { AMBIENT_TEMP as SAND_AMBIENT, CELL, type SandWorld } from '../worlds/sand/world.ts';
import type { SocialWorld } from '../worlds/social/world.ts';
import {
  ACID as VOX_ACID,
  AIR as VOX_AIR,
  GUNPOWDER as VOX_GUNPOWDER,
  LAVA as VOX_LAVA,
  type VoxelWorld,
} from '../worlds/voxel/world.ts';

/* ========================================================================= */
/* 1. Drawable Snapshot Contracts                                            */
/* ========================================================================= */

export interface Ball {
  k: 'ball';
  id: number;
  p: Vec3;
  r: number;
  c: string;
  hp?: number;
  tags?: string[];
  label?: string;
  ring?: string;
  vel?: Vec3;
  alpha?: number;
  kind?: string;
  mat?: string;
}

export interface Solid {
  k: 'solid';
  id: number;
  pts: Vec3[];
  c: string;
  hp?: number;
  ring?: string;
  tags?: string[];
  kind?: string;
  mat?: string;
}

export interface Link {
  k: 'link';
  id: number;
  a: Vec3;
  b: Vec3;
  c: string;
  dashed?: boolean;
  label?: string;
}

export interface Poly {
  k: 'poly';
  pts: Vec3[];
  holePts?: Vec3[];
  c: string;
  fill?: string;
  label?: string;
  fieldKind?: string;
  hp?: number;
  cid?: number;
  shape?: SpatialShape;
  forward?: Vec3;
  normal?: Vec3;
  center?: Vec3;
  radius?: number;
}

export interface Grid2 {
  k: 'grid2';
  o: [number, number];
  cell: number;
  w: number;
  h: number;
  data: string;
  pal: string[];
  heat?: string;
  cold?: string;
}

export interface Vox {
  k: 'vox';
  o: Vec3;
  cell: number;
  n: [number, number, number];
  data: string;
  pal: string[];
  marks?: string;
}

export interface Zone {
  k: 'zone';
  p: Vec3;
  r: number;
  c: string;
  label: string;
  fieldKind?: string;
  hp?: number;
  cid?: number;
}

export interface Callout {
  k: 'callout';
  p: Vec3;
  text: string;
  c: string;
  age?: number;
  ttl?: number;
  actorId?: string;
}

/** 0D Graph drawable: nodes placed purely via UI layout hints `[0..1, 0..1]`. */
export interface Graph0DNode {
  id: string;
  name: string;
  role: string;
  group: string;
  color: string;
  x: number;
  y: number;
  bars: Array<{ label: string; value: number; max: number; color: string; signed?: boolean }>;
  stats?: Array<{ label: string; value: number; color: string; delta?: number }>;
  halos: Array<{ label: string; strength: number; color: string }>;
  isSummon?: boolean;
}

export interface Graph0DEdge {
  from: string;
  to: string;
  weight: number;
  active: boolean;
  kind: string;
  color: string;
  dashed?: boolean;
}

export interface Graph0DThread {
  id: number;
  from: string;
  to: string;
  progress: number;
  stealth: number;
  kind?: string;
  color?: string;
}

export interface Graph0D {
  k: 'graph0d';
  world: string;
  nodes: Graph0DNode[];
  edges: Graph0DEdge[];
  threads: Graph0DThread[];
}

export type Drawable = Ball | Solid | Link | Poly | Grid2 | Vox | Zone | Callout | Graph0D;

export type ArenaBackdrop =
  | 'rpg'
  | 'rigid2d'
  | 'sand'
  | 'orbital3d'
  | 'tower3d'
  | 'voxel3d'
  | 'social0d'
  | 'occult0d';

export interface Panel {
  name: string;
  u: 0 | 1 | 2;
  v: 0 | 1 | 2;
  bounds: [number, number, number, number];
  isGraph?: boolean;
  is3d?: boolean;
  bounds3d?: [number, number, number, number, number, number];
  backdrop?: ArenaBackdrop;
}

export interface WorldLook {
  panels: Panel[];
  key: Array<[string, string]>;
  draw(): Drawable[];
  /** Optional map from 0D node id -> normalised `[x, y, 0]` coordinate for rendering event ripples on graph nodes. */
  nodeCoords?(): Record<string, [number, number, number]>;
}

/* ========================================================================= */
/* 2. Shared Palettes & Encoding Helpers                                     */
/* ========================================================================= */

const HEAT_LEVELS = '0123456789';

/** Encodes a non-negative intensity into `'0'..'9'` on a log ramp for compact grid overlays. */
const heatChar = (k: number, scale: number): string =>
  HEAT_LEVELS[Math.max(0, Math.min(9, Math.round((9 * Math.log1p(Math.max(0, k) / scale)) / Math.log1p(20))))]!;

/** Encodes material index `0..43` into printable 7-bit ASCII (`'0'..'['`) matching `render.js`. */
const matChar = (mat: number): string =>
  String.fromCharCode(48 + Math.max(0, Math.min(43, mat | 0)));

const FIELD_COLOR: Record<string, string> = {
  attract: '#818cf8',
  repel: '#fb7185',
  vortex: '#c084fc',
  levitate: '#a78bfa',
  accelerate: '#22d3ee',
  damp: '#94a3b8',
  weaken: '#f43f5e',
  anchor: '#f59e0b',
  cloak: '#6366f1',
};

const BARRIER_COLOR: Record<string, string> = {
  mana: '#38bdf8',
  arcane: '#38bdf8',
  kinetic: '#e5e7eb',
  damage: '#ef4444',
  cohesion: '#86efac',
  heat: '#fb923c',
  fire: '#ff5a1f',
  frost: '#7dd3fc',
  electric: '#facc15',
  radiance: '#fef08a',
  solid: '#94a3b8',
  stone: '#9ca3af',
  water: '#3b82f6',
  ice: '#67e8f9',
  wood: '#b45309',
  metal: '#cbd5e1',
  oil: '#b45309',
  lava: '#f97316',
  acid: '#bef264',
  poison: '#22c55e',
  gunpowder: '#a1a1aa',
  blood: '#dc2626',
  slime: '#84cc16',
};

const RIGID_MAT_COLOR: Record<string, string> = {
  wood: '#b7791f',
  stone: '#6b7280',
  metal: '#94a3b8',
  ice: '#67e8f9',
  oil_barrel: '#92400e',
  powder_keg: '#dc2626',
  slime_cube: '#84cc16',
};

const BODY3D_MAT_COLOR: Record<string, string> = {
  stone: '#9ca3af',
  metal: '#cbd5e1',
  ice: '#67e8f9',
  wood: '#b7791f',
  explosive: '#ef4444',
};

function mix(a: string, b: string, t: number): string {
  const f = clamp(t, 0, 1);
  const pa = [1, 3, 5].map((i) => parseInt(a.slice(i, i + 2), 16));
  const pb = [1, 3, 5].map((i) => parseInt(b.slice(i, i + 2), 16));
  return `#${pa.map((x, i) => Math.round(x + (pb[i]! - x) * f).toString(16).padStart(2, '0')).join('')}`;
}

function thermalTint(base: string, temp: number, frost = 0, ambient = 20): string {
  if (temp > ambient + 12) {
    return mix(base, '#ff3b1a', clamp((temp - ambient) / 520, 0, 0.92));
  }
  if (temp < ambient - 12 || frost > 8) {
    const cold = Math.max((ambient - temp) / 140, frost / 100);
    return mix(base, '#38bdf8', clamp(cold, 0, 0.85));
  }
  return base;
}

function wallSegmentPoly(
  x1: number,
  y1: number,
  x2: number,
  y2: number,
  halfThick: number,
  c: string,
  label: string,
  fieldKind = 'barrier',
  extra?: { hp?: number; cid?: number },
): Poly {
  const dx = x2 - x1;
  const dy = y2 - y1;
  const len = Math.hypot(dx, dy) || 1;
  const nx = (-dy / len) * halfThick;
  const ny = (dx / len) * halfThick;
  return {
    k: 'poly',
    pts: [
      [x1 + nx, y1 + ny, 0],
      [x2 + nx, y2 + ny, 0],
      [x2 - nx, y2 - ny, 0],
      [x1 - nx, y1 - ny, 0],
    ],
    c,
    label,
    fieldKind,
    center: [(x1 + x2) * 0.5, (y1 + y2) * 0.5, 0],
    radius: Math.max(halfThick, len * 0.5),
    ...(extra?.hp !== undefined ? { hp: extra.hp } : {}),
    ...(extra?.cid !== undefined ? { cid: extra.cid } : {}),
  };
}

function buildRingLoop(
  center: Vec3,
  forward: Vec3,
  side: Vec3,
  radius: number,
  segments = 28,
): Vec3[] {
  const verts: Vec3[] = [];
  for (let k = 0; k < segments; k++) {
    const theta = (2 * Math.PI * k) / segments;
    const cf = Math.cos(theta) * radius;
    const sf = Math.sin(theta) * radius;
    verts.push([
      center[0] + forward[0] * cf + side[0] * sf,
      center[1] + forward[1] * cf + side[1] * sf,
      center[2] + forward[2] * cf + side[2] * sf,
    ]);
  }
  return verts;
}

function pushShapedDrawable(
  out: Drawable[],
  spec: {
    center: Vec3;
    radius: number;
    c: string;
    label: string;
    fieldKind: string;
    dims: 2 | 3;
    locus?: SpatialLocusData;
    innerRadius?: number;
    hp?: number;
    cid?: number;
  },
): void {
  const { center, radius, c, label, fieldKind, dims, locus, innerRadius, hp, cid } = spec;
  const shape = locus?.shape;

  if (locus && shape && shape.kind !== 'point') {
    const liveLocus: SpatialLocusData = {
      ...locus,
      pos: [center[0], center[1], center[2]],
    };
    if (shape.kind === 'ring') {
      const rOut = Math.max(0.15, shape.outerRadius || radius);
      const rIn = Math.max(0, Math.min(rOut - 0.05, shape.innerRadius));
      const { forward, side } = makeSpatialFrame(liveLocus.forward, liveLocus.normal, dims);
      const pts = buildRingLoop(center, forward, side, rOut, 28);
      const holePts = rIn > 0.05 ? buildRingLoop(center, forward, side, rIn, 24) : undefined;
      out.push({
        k: 'poly',
        pts,
        ...(holePts ? { holePts } : {}),
        c,
        label,
        fieldKind,
        shape,
        forward: [...liveLocus.forward] as Vec3,
        normal: [...liveLocus.normal] as Vec3,
        center: [...center] as Vec3,
        radius: rOut,
        ...(hp !== undefined ? { hp } : {}),
        ...(cid !== undefined ? { cid } : {}),
      });
      return;
    }

    if (shape.kind === 'polygon') {
      const sides = Math.floor(shape.sides);
      if (sides >= 3 && sides < 16) {
        const pts = polygonVertices(liveLocus, dims);
        if (pts.length >= 3) {
          out.push({
            k: 'poly',
            pts,
            c,
            label,
            fieldKind,
            shape,
            forward: [...liveLocus.forward] as Vec3,
            normal: [...liveLocus.normal] as Vec3,
            center: [...center] as Vec3,
            radius: Math.max(0.15, shape.radius || radius),
            ...(hp !== undefined ? { hp } : {}),
            ...(cid !== undefined ? { cid } : {}),
          });
          return;
        }
      }
      // Circular polygon (sides < 3 or >= 16) falls through to Zone cleanly.
    } else if (shape.kind === 'wall' || shape.kind === 'cone') {
      const pts = polygonVertices(liveLocus, dims);
      if (pts.length >= 3) {
        out.push({
          k: 'poly',
          pts,
          c,
          label,
          fieldKind,
          shape,
          forward: [...liveLocus.forward] as Vec3,
          normal: [...liveLocus.normal] as Vec3,
          center: [...center] as Vec3,
          radius: shape.kind === 'cone' ? Math.max(0.15, shape.range || radius) : Math.max(0.15, radius),
          ...(hp !== undefined ? { hp } : {}),
          ...(cid !== undefined ? { cid } : {}),
        });
        return;
      }
    }
  } else if (innerRadius !== undefined && innerRadius > 0.05 && innerRadius < radius - 0.05) {
    const pts = buildRingLoop(center, [1, 0, 0], [0, 1, 0], radius, 28);
    const holePts = buildRingLoop(center, [1, 0, 0], [0, 1, 0], innerRadius, 24);
    out.push({
      k: 'poly',
      pts,
      holePts,
      c,
      label,
      fieldKind,
      shape: { kind: 'ring', innerRadius, outerRadius: radius },
      center: [...center] as Vec3,
      radius,
      ...(hp !== undefined ? { hp } : {}),
      ...(cid !== undefined ? { cid } : {}),
    });
    return;
  }

  out.push({
    k: 'zone',
    p: [...center] as Vec3,
    r: radius,
    c,
    label,
    fieldKind,
    ...(hp !== undefined ? { hp } : {}),
    ...(cid !== undefined ? { cid } : {}),
  });
}

function push3DFieldDrawable(
  out: Drawable[],
  field: {
    channelId?: number;
    kind: string;
    center: Vec3;
    radius: number;
    strength: number;
    locus?: SpatialLocusData;
  },
): void {
  const c = FIELD_COLOR[field.kind] ?? '#a78bfa';
  const label = `${field.kind} ${field.strength.toFixed(1)}`;
  pushShapedDrawable(out, {
    center: [...field.center] as Vec3,
    radius: field.radius,
    c,
    label,
    fieldKind: field.kind,
    dims: 3,
    ...(field.locus ? { locus: field.locus } : {}),
    ...(field.channelId !== undefined ? { cid: field.channelId } : {}),
  });
}

interface WorldCalloutEntry {
  x?: number;
  y?: number;
  z?: number;
  pos?: readonly number[];
  p?: readonly number[];
  actorId?: string;
  entityId?: string;
  nodeId?: string;
  text?: string;
  label?: string;
  color?: string;
  c?: string;
  ttl?: number;
  maxTtl?: number;
  age?: number;
  t?: number;
}

interface WorldWithCalloutLogs {
  reactionLog?: readonly WorldCalloutEntry[];
  eventLog?: readonly WorldCalloutEntry[];
  t?: number;
}

const DEFAULT_CALLOUT_TTL = 1.6;
const MAX_DRAW_CALLOUTS = 18;

function appendCalloutsFromWorld(
  out: Drawable[],
  world: unknown,
  opts?: {
    coordScale?: number;
    nodeCoords?: Record<string, [number, number, number]>;
  },
): void {
  if (!world || typeof world !== 'object') return;
  const w = world as WorldWithCalloutLogs;
  const logs: WorldCalloutEntry[] = [];
  if (Array.isArray(w.reactionLog) && w.reactionLog.length > 0) {
    for (const item of w.reactionLog) logs.push(item);
  }
  if (Array.isArray(w.eventLog) && w.eventLog.length > 0) {
    for (const item of w.eventLog) logs.push(item);
  }
  if (logs.length === 0) return;

  const scale = opts?.coordScale ?? 1;
  const coords = opts?.nodeCoords;
  const worldT = typeof w.t === 'number' && Number.isFinite(w.t) ? w.t : undefined;
  const startIdx = Math.max(0, logs.length - MAX_DRAW_CALLOUTS);

  for (let i = startIdx; i < logs.length; i++) {
    const entry = logs[i];
    if (!entry || typeof entry !== 'object') continue;
    const text = typeof entry.text === 'string' && entry.text.length > 0
      ? entry.text
      : typeof entry.label === 'string' && entry.label.length > 0
        ? entry.label
        : '';
    if (!text) continue;

    let p: Vec3 | null = null;
    const rawPos = entry.pos ?? entry.p;
    if (Array.isArray(rawPos) && rawPos.length >= 2) {
      const px = Number(rawPos[0]);
      const py = Number(rawPos[1]);
      const pz = rawPos.length >= 3 ? Number(rawPos[2]) : 0;
      if (Number.isFinite(px) && Number.isFinite(py) && Number.isFinite(pz)) {
        p = [px * scale, py * scale, pz * scale];
      }
    } else if (typeof entry.x === 'number' && typeof entry.y === 'number') {
      const pz = typeof entry.z === 'number' && Number.isFinite(entry.z) ? entry.z : 0;
      if (Number.isFinite(entry.x) && Number.isFinite(entry.y)) {
        p = [entry.x * scale, entry.y * scale, pz * scale];
      }
    } else if (coords) {
      const id = entry.actorId ?? entry.entityId ?? entry.nodeId;
      if (id && coords[id]) {
        const pt = coords[id]!;
        p = [pt[0], pt[1], pt[2]];
      }
    }
    if (!p) continue;

    let age = 0;
    if (typeof entry.age === 'number' && Number.isFinite(entry.age)) {
      const maxT =
        typeof entry.maxTtl === 'number' && entry.maxTtl > 0
          ? entry.maxTtl
          : typeof entry.ttl === 'number' && entry.ttl > 0 && entry.age > 1
            ? entry.ttl
            : 1;
      age = clamp(entry.age / maxT, 0, 1);
    } else if (typeof entry.ttl === 'number' && Number.isFinite(entry.ttl)) {
      if (entry.ttl <= 0) continue;
      const maxT =
        typeof entry.maxTtl === 'number' && entry.maxTtl > 0
          ? entry.maxTtl
          : Math.max(DEFAULT_CALLOUT_TTL, entry.ttl);
      age = clamp(1 - entry.ttl / maxT, 0, 1);
    } else if (typeof entry.t === 'number' && Number.isFinite(entry.t) && worldT !== undefined) {
      const elapsed = Math.max(0, worldT - entry.t);
      if (elapsed > DEFAULT_CALLOUT_TTL) continue;
      age = clamp(elapsed / DEFAULT_CALLOUT_TTL, 0, 1);
    }

    const c =
      typeof entry.color === 'string' && entry.color.length > 0
        ? entry.color
        : typeof entry.c === 'string' && entry.c.length > 0
          ? entry.c
          : '#fde047';

    const actorId = entry.actorId ?? entry.entityId ?? entry.nodeId;
    out.push({
      k: 'callout',
      p,
      text,
      c,
      age,
      ttl: 1,
      ...(actorId ? { actorId } : {}),
    });
  }
}

/* ========================================================================= */
/* 3. Spatial World Look Builders (6 Worlds: 3x 2D + 3x 3D)                  */
/* ========================================================================= */

const RPG_WALL_IDX: Record<WallMaterial, number> = {
  stone: 1,
  wood: 2,
  metal: 3,
  ice: 4,
};

const RPG_SURFACE_IDX: Record<SurfaceKind, number> = {
  water: 5,
  oil: 6,
  ice: 7,
  fire: 8,
  acid: 9,
  poison: 10,
  lava: 11,
  slime: 12,
  gunpowder: 13,
  blood: 14,
};

const RPG_PAL: string[] = [
  '',        // 0 empty
  '#6b7280', // 1 stone wall
  '#92400e', // 2 wood wall
  '#94a3b8', // 3 metal wall
  '#67e8f9', // 4 ice wall
  '#1d4ed8', // 5 water
  '#78350f', // 6 oil
  '#7dd3fc', // 7 ice surface
  '#ea580c', // 8 fire
  '#a3e635', // 9 acid
  '#16a34a', // 10 poison
  '#f97316', // 11 lava
  '#84cc16', // 12 slime
  '#71717a', // 13 gunpowder
  '#b91c1c', // 14 blood
];

function rpg(w: RpgWorld): WorldLook {
  return {
    panels: [{ name: 'top-down', u: 0, v: 1, bounds: [0, w.w * TILE, 0, w.h * TILE], backdrop: 'rpg' }],
    key: [
      ['#e5e7eb', 'caster'],
      ['#ef4444', 'goblin'],
      ['#84cc16', 'ally / slime'],
      ['#6b7280', 'stone wall'],
      ['#92400e', 'wood wall'],
      ['#94a3b8', 'metal wall'],
      ['#1d4ed8', 'water'],
      ['#78350f', 'oil'],
      ['#7dd3fc', 'ice'],
      ['#ea580c', 'fire / lava'],
      ['#a3e635', 'acid'],
      ['#16a34a', 'poison'],
      ['#71717a', 'gunpowder'],
      ['#b91c1c', 'blood'],
      ['#22d3ee', 'barrier / tether'],
    ],
    draw: () => {
      let data = '';
      let heat = '';
      let cold = '';
      for (let y = 0; y < w.h; y++) {
        for (let x = 0; x < w.w; x++) {
          const k = `${x},${y}`;
          const wall = w.walls.get(k);
          if (wall && wall.hp > 0) {
            data += matChar(RPG_WALL_IDX[wall.mat] ?? 1);
            heat += '0';
            cold += wall.mat === 'ice' ? '5' : '0';
            continue;
          }
          const surf = w.surfaces.get(k);
          if (surf && surf.amount > 0) {
            data += matChar(RPG_SURFACE_IDX[surf.kind] ?? 5);
            heat += surf.kind === 'fire' ? '6' : surf.kind === 'lava' ? '8' : '0';
            cold += surf.kind === 'ice' ? '5' : '0';
          } else {
            data += '0';
            heat += '0';
            cold += '0';
          }
        }
      }

      const out: Drawable[] = [
        { k: 'grid2', o: [0, 0], cell: TILE, w: w.w, h: w.h, data, pal: RPG_PAL, heat, cold },
      ];

      // Active persistent spatial fields
      for (const f of w.fields.values()) {
        const fLocus = (f as typeof f & { locus?: SpatialLocusData }).locus;
        pushShapedDrawable(out, {
          center: [f.x * TILE, f.y * TILE, 0],
          radius: f.radius * TILE,
          c: FIELD_COLOR[f.kind] ?? '#a78bfa',
          label: `${f.kind} ${f.strength.toFixed(1)}`,
          fieldKind: f.kind,
          dims: 2,
          ...(fLocus ? { locus: fLocus } : {}),
          ...(f.innerRadius && f.innerRadius > 0 ? { innerRadius: f.innerRadius * TILE } : {}),
          cid: f.id,
        });
      }

      // Barriers (standalone & entity-bound domes, walls, sectors, polygons) with live radius & HP bar
      for (const bar of w.barriers.values()) {
        if (bar.hp <= 0) continue;
        const c = BARRIER_COLOR[bar.element] ?? '#22d3ee';
        const hpFrac = clamp(bar.hp / Math.max(1, bar.maxHp), 0, 1);
        const owner = bar.entityId !== undefined ? w.getEntity(bar.entityId) : undefined;
        const cx = (owner && owner.hp > 0 ? owner.x : bar.x) * TILE;
        const cy = (owner && owner.hp > 0 ? owner.y : bar.y) * TILE;
        const barLocus = (bar as typeof bar & { locus?: SpatialLocusData }).locus;
        if (barLocus?.shape && barLocus.shape.kind !== 'point') {
          pushShapedDrawable(out, {
            center: [cx, cy, 0],
            radius: bar.radius * TILE,
            c,
            label: `barrier(${bar.element}) ${Math.round(bar.hp)}`,
            fieldKind: 'barrier',
            dims: 2,
            locus: barLocus,
            hp: hpFrac,
            cid: bar.channelId,
          });
        } else if (bar.x2 !== undefined && bar.y2 !== undefined) {
          out.push(
            wallSegmentPoly(
              bar.x * TILE,
              bar.y * TILE,
              bar.x2 * TILE,
              bar.y2 * TILE,
              0.22 * TILE,
              c,
              `barrier ${Math.round(bar.hp)}`,
              'barrier',
              { hp: hpFrac, cid: bar.channelId },
            ),
          );
        } else {
          pushShapedDrawable(out, {
            center: [cx, cy, 0],
            radius: bar.radius * TILE,
            c,
            label: `barrier(${bar.element}) ${Math.round(bar.hp)}`,
            fieldKind: 'barrier',
            dims: 2,
            hp: hpFrac,
            cid: bar.channelId,
          });
        }
      }

      // Active spring tethers
      for (const t of w.tethers.values()) {
        const aEnt = t.aEntityId !== undefined ? w.getEntity(t.aEntityId) : undefined;
        const bEnt = t.bEntityId !== undefined ? w.getEntity(t.bEntityId) : undefined;
        const a: Vec3 = aEnt ? [aEnt.x * TILE, aEnt.y * TILE, 0] : [t.ax * TILE, t.ay * TILE, 0];
        const b: Vec3 = bEnt ? [bEnt.x * TILE, bEnt.y * TILE, 0] : [t.bx * TILE, t.by * TILE, 0];
        out.push({
          k: 'link',
          id: t.id,
          a,
          b,
          c: '#38bdf8',
          dashed: true,
          label: 'tether',
        });
      }

      // Entities with barrier rings, cloak alpha, statuses & velocity vectors
      for (const e of w.entities) {
        const baseC =
          e.team === 'player' ? '#e5e7eb' : e.team === 'ally' ? '#84cc16' : '#ef4444';
        const tags = new Set<string>(e.statuses);
        if (e.wet > 5) tags.add('wet');
        if (e.oiled > 5) tags.add('oiled');
        if (e.burning > 5) tags.add('burning');
        if (e.frozen > 12) tags.add('frozen');
        if (e.charged > 5) tags.add('charged');
        if (e.poisoned > 5) tags.add('poison');
        if (e.corroded > 5) tags.add('acid');
        if (e.slimed > 5) tags.add('slimed');
        if (e.bleeding > 5) tags.add('bleed');
        if (e.gunpowdered > 5) tags.add('powder');
        if (e.cloaked > 0.05) tags.add('cloaked');
        if (e.anchored > 0.1) tags.add('anchored');
        if (e.levitating) tags.add('levitate');
        if (e.vulnerability > 1.08) tags.add(`vuln x${e.vulnerability.toFixed(1)}`);
        if (e.haste.size > 0) {
          const mult = [...e.haste.values()].reduce((a, b) => a * b, 1);
          tags.add(`haste ${mult.toFixed(2)}x`);
        }
        if (e.slow.size > 0) {
          const mult = [...e.slow.values()].reduce((a, b) => a * b, 1);
          tags.add(`slow ${mult.toFixed(2)}x`);
        }
        if (e.imbued && e.imbued.remaining > 0) {
          tags.add(`imbue:${e.imbued.reagent}`);
        }

        let ring: string | undefined;
        let barHp = 0;
        for (const bar of e.barriers.values()) {
          if (bar.hp > 0) {
            barHp += bar.hp;
            if (!ring) ring = BARRIER_COLOR[bar.element] ?? '#22d3ee';
          }
        }
        if (barHp > 0) tags.add(`shield ${Math.round(barHp)}`);

        const ball: Ball = {
          k: 'ball',
          id: e.id,
          p: [e.x * TILE, e.y * TILE, 0],
          r: e.radius * TILE,
          c: e.hp > 0 ? baseC : '#3f3f46',
          hp: e.hp / Math.max(1, e.maxHp),
          tags: [...tags],
          label: e.name,
          kind: e.team === 'player' ? 'caster' : e.team === 'ally' ? 'ally' : 'goblin',
          vel: [(e.vx + e.walkX) * TILE, (e.vy + e.walkY) * TILE, 0],
          ...(ring ? { ring } : {}),
          ...(e.cloaked > 0.05 ? { alpha: clamp(1 - e.cloaked * 0.65, 0.25, 0.85) } : {}),
        };
        out.push(ball);
      }
      appendCalloutsFromWorld(out, w, { coordScale: TILE });
      return out;
    },
  };
}

function rigid(w: RigidWorld): WorldLook {
  return {
    panels: [{ name: 'side', u: 0, v: 1, bounds: [0, w.width, -0.5, 10], backdrop: 'rigid2d' }],
    key: [
      ['#b7791f', 'wood'],
      ['#6b7280', 'stone'],
      ['#94a3b8', 'metal'],
      ['#67e8f9', 'ice / cold'],
      ['#92400e', 'oil barrel'],
      ['#dc2626', 'powder keg'],
      ['#84cc16', 'slime cube'],
      ['#ff3b1a', 'hot / burning'],
      ['#22d3ee', 'barrier / tether'],
      ['#a78bfa', 'force field'],
    ],
    draw: () => {
      const out: Drawable[] = w.zones.map((z) => ({
        k: 'zone',
        p: [z.x, z.y, 0],
        r: z.r,
        c: '#a78bfa',
        label: `gravity ${z.value > 0 ? '+' : ''}${z.value.toFixed(2)}`,
        fieldKind: 'gravity',
      }));

      for (const f of w.fields.values()) {
        const fLocus = (f as typeof f & { locus?: SpatialLocusData }).locus;
        pushShapedDrawable(out, {
          center: [f.x, f.y, 0],
          radius: f.radius,
          c: FIELD_COLOR[f.kind] ?? '#a78bfa',
          label: `${f.kind} ${f.strength.toFixed(1)}`,
          fieldKind: f.kind,
          dims: 2,
          ...(fLocus ? { locus: fLocus } : {}),
          ...(f.innerRadius && f.innerRadius > 0 ? { innerRadius: f.innerRadius } : {}),
          cid: f.id,
        });
      }

      for (const bar of w.barriers.values()) {
        if (bar.hp <= 0) continue;
        const c = BARRIER_COLOR[bar.element] ?? '#22d3ee';
        const hpFrac = clamp(bar.hp / Math.max(1, bar.maxHp), 0, 1);
        const owner = bar.entityId !== undefined ? w.getBody(bar.entityId) : undefined;
        const cx = owner && owner.alive ? owner.x : bar.x;
        const cy = owner && owner.alive ? owner.y : bar.y;
        const barLocus = (bar as typeof bar & { locus?: SpatialLocusData }).locus;
        if (barLocus?.shape && barLocus.shape.kind !== 'point') {
          pushShapedDrawable(out, {
            center: [cx, cy, 0],
            radius: bar.radius,
            c,
            label: `barrier(${bar.element}) ${Math.round(bar.hp)}`,
            fieldKind: 'barrier',
            dims: 2,
            locus: barLocus,
            hp: hpFrac,
            cid: bar.channelId,
          });
        } else if (bar.x2 !== undefined && bar.y2 !== undefined) {
          out.push(
            wallSegmentPoly(
              bar.x,
              bar.y,
              bar.x2,
              bar.y2,
              0.14,
              c,
              `barrier ${Math.round(bar.hp)}`,
              'barrier',
              { hp: hpFrac, cid: bar.channelId },
            ),
          );
        } else {
          pushShapedDrawable(out, {
            center: [cx, cy, 0],
            radius: bar.radius,
            c,
            label: `barrier(${bar.element}) ${Math.round(bar.hp)}`,
            fieldKind: 'barrier',
            dims: 2,
            hp: hpFrac,
            cid: bar.channelId,
          });
        }
      }

      for (const t of w.tethers.values()) {
        const aBody = t.aBodyId !== undefined ? w.getBody(t.aBodyId) : undefined;
        const bBody = t.bBodyId !== undefined ? w.getBody(t.bBodyId) : undefined;
        const a: Vec3 = aBody && aBody.alive ? [aBody.x, aBody.y, 0] : [t.ax, t.ay, 0];
        const b: Vec3 = bBody && bBody.alive ? [bBody.x, bBody.y, 0] : [t.bx, t.by, 0];
        out.push({ k: 'link', id: t.id, a, b, c: '#38bdf8', dashed: true, label: 'tether' });
      }

      for (const b of w.live()) {
        const base = RIGID_MAT_COLOR[b.mat] ?? '#c08457';
        const c = thermalTint(base, b.temp, b.frost, 20);
        const tags: string[] = [];
        if (b.mat === 'powder_keg') tags.push('keg');
        else if (b.mat === 'oil_barrel') tags.push('oil');
        else if (b.mat === 'ice') tags.push('ice');
        else if (b.mat === 'slime_cube') tags.push('slime');
        if (b.burning > 5) tags.push('burn');
        if (b.frost > 25 && b.mat !== 'ice') tags.push('frost');
        if (b.charge > 10) tags.push('charged');
        if (b.acidCoat > 5) tags.push('acid');
        if (b.anchored > 0.2) tags.push('anchored');
        if (b.cloaked > 0.2) tags.push('cloaked');
        if (b.vulnerability > 1.15) tags.push(`vuln x${b.vulnerability.toFixed(1)}`);

        let ring: string | undefined;
        if (b.barrierHp > 0) {
          for (const bar of w.barriers.values()) {
            if (bar.entityId === b.id && bar.hp > 0) {
              ring = BARRIER_COLOR[bar.element] ?? '#22d3ee';
              break;
            }
          }
          if (!ring) ring = '#22d3ee';
          tags.push(`shield ${Math.round(b.barrierHp)}`);
        }

        out.push({
          k: 'ball',
          id: b.id,
          p: [b.x, b.y, 0],
          r: b.r,
          c,
          hp: b.integrity / Math.max(1, b.maxIntegrity),
          vel: [b.vx, b.vy, 0],
          kind:
            b.mat === 'powder_keg'
              ? 'keg'
              : b.mat === 'oil_barrel'
                ? 'barrel'
                : b.mat === 'slime_cube'
                  ? 'slime'
                  : 'crate',
          mat: b.mat,
          ...(tags.length > 0 ? { tags } : {}),
          ...(ring ? { ring } : {}),
          ...(b.cloaked > 0.2 ? { alpha: clamp(1 - b.cloaked * 0.65, 0.25, 0.85) } : {}),
        });
      }
      appendCalloutsFromWorld(out, w);
      return out;
    },
  };
}

const SAND_MAT_NAMES: readonly string[] = [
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
];

const SAND_PAL: string[] = [
  '',        // 0 EMPTY
  '#d6b26b', // 1 SAND
  '#3b82f6', // 2 WATER
  '#6b7280', // 3 STONE
  '#cbd5e1', // 4 STEAM
  '#67e8f9', // 5 ICE
  '#92400e', // 6 WOOD
  '#94a3b8', // 7 METAL
  '#78350f', // 8 OIL
  '#f97316', // 9 LAVA
  '#bef264', // 10 ACID
  '#52525b', // 11 GUNPOWDER
  '#22c55e', // 12 POISON
  '#84cc16', // 13 SLIME
  '#dc2626', // 14 BLOOD
  '#ff4500', // 15 FIRE
];

function sand(w: SandWorld): WorldLook {
  return {
    panels: [{ name: 'side', u: 0, v: 1, bounds: [0, w.w * CELL, 0, w.h * CELL], backdrop: 'sand' }],
    key: [
      ['#d6b26b', 'sand'],
      ['#3b82f6', 'water'],
      ['#6b7280', 'stone'],
      ['#cbd5e1', 'steam'],
      ['#67e8f9', 'ice / cold'],
      ['#92400e', 'wood'],
      ['#94a3b8', 'metal'],
      ['#78350f', 'oil'],
      ['#f97316', 'lava'],
      ['#bef264', 'acid'],
      ['#52525b', 'gunpowder'],
      ['#22c55e', 'poison'],
      ['#84cc16', 'slime'],
      ['#dc2626', 'blood'],
      ['#ff4500', 'fire / heat'],
    ],
    draw: () => {
      let data = '';
      let heat = '';
      let cold = '';
      for (let y = 0; y < w.h; y++) {
        for (let x = 0; x < w.w; x++) {
          const i = w.idx(x, y);
          data += matChar(w.mat[i]!);
          const dT = w.temp[i]! - SAND_AMBIENT;
          heat += dT > 8 ? heatChar(dT, 25) : '0';
          cold += dT < -8 ? heatChar(-dT, 15) : '0';
        }
      }
      const out: Drawable[] = [
        { k: 'grid2', o: [0, 0], cell: CELL, w: w.w, h: w.h, data, pal: SAND_PAL, heat, cold },
      ];
      w.particles.forEach((p, i) =>
        out.push({
          k: 'ball',
          id: -1 - i,
          p: [p.x * CELL, p.y * CELL, 0],
          r: CELL * 0.62,
          c: SAND_PAL[p.mat] || '#d6b26b',
          vel: [p.vx * CELL, p.vy * CELL, 0],
          kind: 'particle',
          mat: SAND_MAT_NAMES[p.mat] ?? 'sand',
        }),
      );
      for (const z of w.zones) {
        out.push({
          k: 'zone',
          p: [z.x * CELL, z.y * CELL, 0],
          r: z.r * CELL,
          c: '#a78bfa',
          label: `gravity ${z.value > 0 ? '+' : ''}${z.value.toFixed(2)}`,
          fieldKind: 'gravity',
        });
      }
      for (const f of w.fields.values()) {
        const fLocus = (f as typeof f & { locus?: SpatialLocusData }).locus;
        pushShapedDrawable(out, {
          center: [f.x * CELL, f.y * CELL, 0],
          radius: f.radius * CELL,
          c: FIELD_COLOR[f.kind] ?? '#a78bfa',
          label: `${f.kind} ${f.strength.toFixed(1)}`,
          fieldKind: f.kind,
          dims: 2,
          ...(fLocus ? { locus: fLocus } : {}),
          ...(f.innerRadius && f.innerRadius > 0 ? { innerRadius: f.innerRadius * CELL } : {}),
          cid: f.id,
        });
      }
      for (const bar of w.barriers.values()) {
        if (bar.hp <= 0) continue;
        const c = BARRIER_COLOR[bar.element] ?? '#22d3ee';
        const hpFrac = clamp(bar.hp / Math.max(1, bar.maxHp), 0, 1);
        const barLocus = (bar as typeof bar & { locus?: SpatialLocusData }).locus;
        if (barLocus?.shape && barLocus.shape.kind !== 'point') {
          pushShapedDrawable(out, {
            center: [bar.x * CELL, bar.y * CELL, 0],
            radius: bar.radius * CELL,
            c,
            label: `barrier(${bar.element}) ${Math.round(bar.hp)}`,
            fieldKind: 'barrier',
            dims: 2,
            locus: barLocus,
            hp: hpFrac,
            cid: bar.channelId,
          });
        } else if (bar.x2 !== undefined && bar.y2 !== undefined) {
          out.push(
            wallSegmentPoly(
              bar.x * CELL,
              bar.y * CELL,
              bar.x2 * CELL,
              bar.y2 * CELL,
              CELL * 0.6,
              c,
              `barrier ${Math.round(bar.hp)}`,
              'barrier',
              { hp: hpFrac, cid: bar.channelId },
            ),
          );
        } else {
          pushShapedDrawable(out, {
            center: [bar.x * CELL, bar.y * CELL, 0],
            radius: bar.radius * CELL,
            c,
            label: `barrier(${bar.element}) ${Math.round(bar.hp)}`,
            fieldKind: 'barrier',
            dims: 2,
            hp: hpFrac,
            cid: bar.channelId,
          });
        }
      }
      for (const t of w.tethers.values()) {
        out.push({
          k: 'link',
          id: t.id,
          a: [t.ax * CELL, t.ay * CELL, 0],
          b: [t.bx * CELL, t.by * CELL, 0],
          c: '#38bdf8',
          dashed: true,
          label: 'tether',
        });
      }
      appendCalloutsFromWorld(out, w);
      return out;
    },
  };
}

function kinematic(w: KinematicWorld): WorldLook {
  return {
    panels: [
      {
        name: '3D Perspective (drag to orbit)',
        u: 0,
        v: 2,
        bounds: [0, 20, 0, 8],
        is3d: true,
        bounds3d: [0, 20, -6, 6, 0, 8],
        backdrop: 'orbital3d',
      },
    ],
    key: [
      ['#9ca3af', 'stone'],
      ['#cbd5e1', 'metal'],
      ['#67e8f9', 'ice'],
      ['#b7791f', 'wood'],
      ['#ef4444', 'explosive'],
      ['#22d3ee', 'barrier / tether'],
      ['#a78bfa', '3D field'],
    ],
    draw: () => {
      const out: Drawable[] = [];
      for (const f of w.fields.values()) {
        push3DFieldDrawable(out, f);
      }
      for (const bar of w.barriers.values()) {
        if (!bar.alive || bar.hp <= 0) continue;
        const owner = bar.ownerId !== undefined ? w.pointById(bar.ownerId) : undefined;
        const center: Vec3 = owner ? [...owner.pos] : [...bar.center];
        const barLocus = (bar as typeof bar & { locus?: SpatialLocusData }).locus;
        pushShapedDrawable(out, {
          center,
          radius: bar.radius,
          c: BARRIER_COLOR[bar.measure] ?? '#22d3ee',
          label: `barrier(${bar.measure}) ${Math.round(bar.hp)}`,
          fieldKind: 'barrier',
          dims: 3,
          ...(barLocus ? { locus: barLocus } : {}),
          hp: clamp(bar.hp / Math.max(1, bar.maxHp), 0, 1),
          cid: bar.channelId,
        });
      }
      for (const t of w.tethers.values()) {
        const a = w.pointById(t.aId);
        if (!a) continue;
        const b = t.bId !== undefined ? w.pointById(t.bId) : undefined;
        const bPos = b ? b.pos : t.anchor;
        if (!bPos) continue;
        out.push({
          k: 'link',
          id: t.channelId,
          a: [...a.pos] as Vec3,
          b: [...bPos] as Vec3,
          c: '#38bdf8',
          dashed: true,
          label: 'tether',
        });
      }
      for (const p of w.alive()) {
        const base = BODY3D_MAT_COLOR[p.mat] ?? '#c08457';
        const c = thermalTint(base, p.temp, p.frost, 20);
        const tags: string[] = [];
        if (p.mat === 'explosive') tags.push('explosive');
        else if (p.mat === 'ice') tags.push('ice');
        if (p.burning > 5) tags.push('burn');
        if (p.frost > 25 && p.mat !== 'ice') tags.push('frost');
        if (p.charge > 8) tags.push('charged');
        if (p.acidCoat > 5) tags.push('acid');
        if (p.oiled > 8) tags.push('oiled');
        if (p.anchored) tags.push('anchored');
        if (p.cloaked) tags.push('cloaked');
        if (p.vulnerability > 0.15) tags.push(`vuln +${Math.round(p.vulnerability * 100)}%`);

        let ring: string | undefined;
        if (p.barrierHp > 0) {
          for (const bar of w.barriers.values()) {
            if (bar.alive && bar.hp > 0 && bar.ownerId === p.id) {
              ring = BARRIER_COLOR[bar.measure] ?? '#22d3ee';
              break;
            }
          }
          if (!ring) ring = '#22d3ee';
          tags.push(`shield ${Math.round(p.barrierHp)}`);
        }

        out.push({
          k: 'ball',
          id: p.id,
          p: [...p.pos] as Vec3,
          r: p.r,
          c,
          hp: p.hp / Math.max(1, p.maxHp),
          vel: [...p.vel] as Vec3,
          label: p.name,
          kind: p.name === 'orbital_core' ? 'core' : 'orb',
          mat: p.mat,
          ...(tags.length > 0 ? { tags } : {}),
          ...(ring ? { ring } : {}),
          ...(p.cloaked ? { alpha: 0.35 } : {}),
        });
      }
      appendCalloutsFromWorld(out, w);
      return out;
    },
  };
}

function qrot(q: { x: number; y: number; z: number; w: number }, v: Vec3): Vec3 {
  const { x, y, z, w } = q;
  const ix = w * v[0] + y * v[2] - z * v[1];
  const iy = w * v[1] + z * v[0] - x * v[2];
  const iz = w * v[2] + x * v[1] - y * v[0];
  const iw = -x * v[0] - y * v[1] - z * v[2];
  return [
    ix * w + iw * -x + iy * -z - iz * -y,
    iy * w + iw * -y + iz * -x - ix * -z,
    iz * w + iw * -z + ix * -y - iy * -x,
  ];
}

function rapier(w: RapierWorld): WorldLook {
  return {
    panels: [
      {
        name: '3D Perspective (drag to orbit)',
        u: 0,
        v: 2,
        bounds: [0, 20, 0, 7.5],
        is3d: true,
        bounds3d: [0, 20, -5, 5, 0, 7.5],
        backdrop: 'tower3d',
      },
    ],
    key: [
      ['#b7791f', 'wood crate'],
      ['#9ca3af', 'stone'],
      ['#cbd5e1', 'metal ball'],
      ['#67e8f9', 'ice'],
      ['#ef4444', 'explosive'],
      ['#fbbf24', 'native projectile'],
      ['#22d3ee', 'barrier / tether'],
      ['#a78bfa', '3D field / zone'],
    ],
    draw: () => {
      const out: Drawable[] = [];
      for (const z of w.zones) {
        out.push({
          k: 'zone',
          p: [...z.center] as Vec3,
          r: z.radius,
          c: '#a78bfa',
          label: `gravity x${z.factor.toFixed(2)}`,
          fieldKind: 'gravity',
        });
      }
      for (const f of w.fields.values()) {
        push3DFieldDrawable(out, f);
      }
      for (const bar of w.barriers.values()) {
        if (!bar.alive || bar.hp <= 0) continue;
        const owner = bar.ownerId !== undefined ? w.bodyById(bar.ownerId) : undefined;
        const center: Vec3 = owner ? w.pos(owner) : [...bar.center];
        const barLocus = (bar as typeof bar & { locus?: SpatialLocusData }).locus;
        pushShapedDrawable(out, {
          center,
          radius: bar.radius,
          c: BARRIER_COLOR[bar.measure] ?? '#22d3ee',
          label: `barrier(${bar.measure}) ${Math.round(bar.hp)}`,
          fieldKind: 'barrier',
          dims: 3,
          ...(barLocus ? { locus: barLocus } : {}),
          hp: clamp(bar.hp / Math.max(1, bar.maxHp), 0, 1),
          cid: bar.channelId,
        });
      }
      for (const t of w.tethers.values()) {
        const a = w.bodyById(t.aId);
        if (!a) continue;
        const b = t.bId !== undefined ? w.bodyById(t.bId) : undefined;
        const bPos = b ? w.pos(b) : t.anchor;
        if (!bPos) continue;
        out.push({
          k: 'link',
          id: t.channelId,
          a: w.pos(a),
          b: [...bPos] as Vec3,
          c: '#38bdf8',
          dashed: true,
          label: 'tether',
        });
      }

      for (const b of w.live()) {
        const p = w.pos(b);
        const base = BODY3D_MAT_COLOR[b.mat] ?? (b.shape === 'ball' ? '#94a3b8' : '#b7791f');
        const c = thermalTint(base, b.temp, b.frost, 20);
        const hp = clamp(b.integrity / Math.max(1, b.maxIntegrity), 0, 1);
        const tags: string[] = [];
        if (b.mat === 'explosive') tags.push('explosive');
        else if (b.mat === 'ice') tags.push('ice');
        if (b.burning > 5) tags.push('burn');
        if (b.charge > 8) tags.push('charged');
        if (b.acidCoat > 5) tags.push('acid');
        if (b.anchored) tags.push('anchored');
        if (b.cloaked) tags.push('cloaked');

        let ring: string | undefined;
        if (b.barrierHp > 0) {
          for (const bar of w.barriers.values()) {
            if (bar.alive && bar.hp > 0 && bar.ownerId === b.id) {
              ring = BARRIER_COLOR[bar.measure] ?? '#22d3ee';
              break;
            }
          }
          if (!ring) ring = '#22d3ee';
          tags.push(`shield ${Math.round(b.barrierHp)}`);
        }

        if (b.shape === 'ball') {
          out.push({
            k: 'ball',
            id: b.id,
            p,
            r: b.size,
            c,
            hp,
            vel: w.vel(b),
            kind: b.mat === 'explosive' ? 'keg' : 'sphere',
            mat: b.mat,
            ...(tags.length > 0 ? { tags } : {}),
            ...(ring ? { ring } : {}),
            ...(b.cloaked ? { alpha: 0.35 } : {}),
          });
          continue;
        }
        const q = b.rb.rotation();
        const s = b.size;
        const pts: Vec3[] = [];
        for (const dx of [-s, s]) {
          for (const dy of [-s, s]) {
            for (const dz of [-s, s]) {
              const r = qrot(q, [dx, dy, dz]);
              pts.push([p[0] + r[0], p[1] + r[1], p[2] + r[2]]);
            }
          }
        }
        out.push({
          k: 'solid',
          id: b.id,
          pts,
          c,
          hp,
          kind: b.mat === 'explosive' ? 'keg' : 'crate',
          mat: b.mat,
          ...(ring ? { ring } : {}),
          ...(tags.length > 0 ? { tags } : {}),
        });
      }
      for (const pr of w.projectiles.values()) {
        const t = pr.rb.translation();
        out.push({
          k: 'ball',
          id: 100000 + pr.id,
          p: [t.x, t.y, t.z],
          r: pr.radius,
          c: '#fbbf24',
          label: 'native',
          kind: 'projectile',
          mat: 'mana',
        });
      }
      appendCalloutsFromWorld(out, w);
      return out;
    },
  };
}

const VOXEL_PAL: string[] = [
  '',        // 0 AIR
  '#6b7280', // 1 STONE
  '#8b5e34', // 2 DIRT
  '#b7791f', // 3 WOOD
  '#3b82f6', // 4 WATER
  '#67e8f9', // 5 ICE
  '#f97316', // 6 LAVA
  '#94a3b8', // 7 METAL
  '#78350f', // 8 OIL
  '#bef264', // 9 ACID
  '#52525b', // 10 GUNPOWDER
  '#84cc16', // 11 SLIME
  '#dc2626', // 12 BLOOD
  '#22c55e', // 13 POISON
];

function voxel(w: VoxelWorld): WorldLook {
  return {
    panels: [
      {
        name: '3D Perspective (drag to orbit)',
        u: 0,
        v: 2,
        bounds: [0, w.nx, 0, w.nz + 1],
        is3d: true,
        bounds3d: [0, w.nx, 0, w.ny, 0, w.nz + 1],
        backdrop: 'voxel3d',
      },
    ],
    key: [
      ['#6b7280', 'stone'],
      ['#8b5e34', 'dirt'],
      ['#b7791f', 'wood'],
      ['#3b82f6', 'water'],
      ['#67e8f9', 'ice / frozen'],
      ['#f97316', 'lava / heated'],
      ['#94a3b8', 'metal'],
      ['#78350f', 'oil'],
      ['#bef264', 'acid / primed'],
      ['#52525b', 'gunpowder'],
      ['#84cc16', 'slime'],
      ['#dc2626', 'blood'],
      ['#22c55e', 'poison'],
      ['#ef4444', 'mob'],
    ],
    draw: () => {
      let data = '';
      let marks = '';
      for (let i = 0; i < w.cells.length; i++) {
        const cell = w.cells[i]!;
        const dmg = w.damage[i]!;
        const ht = w.heat[i]!;
        data += matChar(cell);
        if (cell === VOX_AIR) {
          marks += '0';
        } else if (cell === VOX_ACID || (cell === VOX_GUNPOWDER && ht > 60)) {
          marks += '3';
        } else if (ht < -80) {
          marks += '2';
        } else if (dmg > 0 || (cell !== VOX_LAVA && ht > 120)) {
          marks += '1';
        } else {
          marks += '0';
        }
      }
      const out: Drawable[] = [
        { k: 'vox', o: [0, 0, 0], cell: 1, n: [w.nx, w.ny, w.nz], data, pal: VOXEL_PAL, marks },
      ];

      for (const f of w.fields.values()) {
        push3DFieldDrawable(out, f);
      }
      for (const bar of w.barriers.values()) {
        if (!bar.alive || bar.hp <= 0) continue;
        const owner = bar.ownerId !== undefined ? w.mobById(bar.ownerId) : undefined;
        const center: Vec3 = owner ? [...owner.pos] : [...bar.center];
        const barLocus = (bar as typeof bar & { locus?: SpatialLocusData }).locus;
        pushShapedDrawable(out, {
          center,
          radius: bar.radius,
          c: BARRIER_COLOR[bar.measure] ?? '#22d3ee',
          label: `barrier(${bar.measure}) ${Math.round(bar.hp)}`,
          fieldKind: 'barrier',
          dims: 3,
          ...(barLocus ? { locus: barLocus } : {}),
          hp: clamp(bar.hp / Math.max(1, bar.maxHp), 0, 1),
          cid: bar.channelId,
        });
      }
      for (const t of w.tethers.values()) {
        const a = w.mobById(t.aId);
        if (!a) continue;
        const b = t.bId !== undefined ? w.mobById(t.bId) : undefined;
        const bPos = b ? b.pos : t.anchor;
        if (!bPos) continue;
        out.push({
          k: 'link',
          id: t.channelId,
          a: [...a.pos] as Vec3,
          b: [...bPos] as Vec3,
          c: '#38bdf8',
          dashed: true,
          label: 'tether',
        });
      }

      for (const m of w.mobs) {
        const tags: string[] = [];
        if (m.burn > 5) tags.push('burn');
        if (m.frost > 15) tags.push('frost');
        if (m.wet > 10) tags.push('wet');
        if (m.oiled > 10) tags.push('oiled');
        if (m.charge > 8) tags.push('charged');
        if (m.poison > 5) tags.push('poison');
        if ((m as typeof m & { acidCoat?: number }).acidCoat && (m as typeof m & { acidCoat?: number }).acidCoat! > 5) tags.push('acid');
        if ((m as typeof m & { blood?: number }).blood && (m as typeof m & { blood?: number }).blood! > 5) tags.push('bleed');
        if (m.anchored) tags.push('anchored');
        if (m.cloaked) tags.push('cloaked');
        if (m.lift !== 0) tags.push(`lift ${m.lift.toFixed(1)}`);
        if (m.vulnerability > 0.15) tags.push(`vuln +${Math.round(m.vulnerability * 100)}%`);

        let ring: string | undefined;
        if (m.barrierHp > 0) {
          for (const bar of w.barriers.values()) {
            if (bar.alive && bar.hp > 0 && bar.ownerId === m.id) {
              ring = BARRIER_COLOR[bar.measure] ?? '#22d3ee';
              break;
            }
          }
          if (!ring) ring = '#22d3ee';
          tags.push(`shield ${Math.round(m.barrierHp)}`);
        }

        out.push({
          k: 'ball',
          id: m.id,
          p: [...m.pos] as Vec3,
          r: 0.4,
          c: m.hp > 0 ? '#ef4444' : '#3f3f46',
          hp: m.hp / Math.max(1, m.maxHp),
          vel: [...m.vel] as Vec3,
          label: m.name,
          kind: 'goblin',
          ...(tags.length > 0 ? { tags } : {}),
          ...(ring ? { ring } : {}),
          ...(m.cloaked ? { alpha: 0.35 } : {}),
        });
      }
      appendCalloutsFromWorld(out, w);
      return out;
    },
  };
}

/* ========================================================================= */
/* 4. Native 0D Graph World Look Builders (`social` & `occult`)              */
/* ========================================================================= */

const FACTION_COLOR: Record<string, string> = {
  guild: '#f59e0b',
  court: '#60a5fa',
  watch: '#ef4444',
  shadow: '#c084fc',
};

const SOCIAL_EDGE_COLOR: Record<string, string> = {
  trust: '#64748b',
  faction: '#475569',
  pact: '#22c55e',
  bridge: '#22d3ee',
};

const SOCIAL_STAT_COLOR: Record<string, string> = {
  attention: '#fde047',
  trust: '#34d399',
  distrust: '#fb7185',
  rumor: '#f97316',
  reputation: '#38bdf8',
  scandal: '#f43f5e',
  influence: '#f472b6',
  fear: '#c084fc',
  morale: '#22d3ee',
  legitimacy: '#facc15',
  solidarity: '#4ade80',
  grievance: '#fb923c',
};

const SOCIAL_DEFAULT_BARS = ['trust', 'rumor', 'fear', 'morale', 'legitimacy'] as const;
const SOCIAL_EXTRA_PROMOTE_THRESHOLD: Record<string, number> = {
  scandal: 15,
  distrust: 35,
  grievance: 35,
  reputation: 75,
  solidarity: 75,
};

const OCCULT_STAT_COLOR: Record<string, string> = {
  spirit: '#38bdf8',
  vitality: '#4ade80',
  blood: '#dc2626',
  resonance: '#c084fc',
  omen: '#facc15',
  corruption: '#f43f5e',
  faith: '#fef08a',
  aether: '#818cf8',
  hex: '#ec4899',
  dread: '#a855f7',
  memory: '#67e8f9',
  vow: '#60a5fa',
};

const OCCULT_DEFAULT_BARS = ['spirit', 'blood', 'corruption', 'faith', 'omen'] as const;
const OCCULT_EXTRA_PROMOTE_THRESHOLD: Record<string, number> = {
  hex: 12,
  dread: 15,
  vow: 25,
  resonance: 65,
  aether: 65,
  memory: 65,
};

function selectPromotedBarsAndStats(
  id: string,
  statsObj: Record<string, number>,
  baselineMap: Map<string, Record<string, number>>,
  defaultKeys: readonly string[],
  colorMap: Record<string, string>,
  promoteThresholds: Record<string, number>,
): {
  bars: Graph0DNode['bars'];
  stats: NonNullable<Graph0DNode['stats']>;
} {
  let base = baselineMap.get(id);
  if (!base) {
    base = { ...statsObj };
    baselineMap.set(id, base);
  }
  const defaultSet = new Set(defaultKeys);
  const deltaOf = (k: string): number => (statsObj[k] ?? 0) - (base![k] ?? statsObj[k] ?? 0);

  const candidates: Array<{ key: string; score: number }> = [];
  for (const key of Object.keys(colorMap)) {
    if (defaultSet.has(key)) continue;
    const val = statsObj[key] ?? 0;
    const absDelta = Math.abs(deltaOf(key));
    const thresh = promoteThresholds[key];
    if (absDelta >= 1.5) {
      candidates.push({ key, score: 1000 + absDelta * 10 + val * 0.1 });
    } else if (thresh !== undefined && val >= thresh) {
      candidates.push({ key, score: 100 + (val - thresh) });
    }
  }
  candidates.sort((a, b) => b.score - a.score);

  const chosen = [...defaultKeys];
  if (candidates.length > 0) {
    const maxReplace = Math.min(3, candidates.length);
    const replaceableSlots = chosen
      .map((k, idx) => ({ idx, absDelta: Math.abs(deltaOf(k)) }))
      .sort((a, b) => (a.absDelta !== b.absDelta ? a.absDelta - b.absDelta : b.idx - a.idx));
    for (let r = 0; r < maxReplace; r++) {
      const slot = replaceableSlots[r];
      const cand = candidates[r];
      if (!slot || !cand) break;
      if (slot.absDelta >= 1.5 && Math.abs(deltaOf(cand.key)) <= slot.absDelta) continue;
      chosen[slot.idx] = cand.key;
    }
  }

  const bars: Graph0DNode['bars'] = chosen.map((k) => ({
    label: k,
    value: statsObj[k] ?? 0,
    max: 100,
    color: colorMap[k] ?? '#94a3b8',
  }));

  const chosenSet = new Set(chosen);
  const extraStats = Object.keys(colorMap)
    .filter((k) => !chosenSet.has(k))
    .map((k) => ({
      label: k,
      value: statsObj[k] ?? 0,
      color: colorMap[k] ?? '#94a3b8',
      delta: deltaOf(k),
    }))
    .filter((s) => Math.abs(s.delta) >= 0.2 || s.value >= 1)
    .sort((a, b) => Math.abs(b.delta) - Math.abs(a.delta) || b.value - a.value);

  const stats: NonNullable<Graph0DNode['stats']> = [
    ...chosen.map((k) => ({
      label: k,
      value: statsObj[k] ?? 0,
      color: colorMap[k] ?? '#94a3b8',
      delta: deltaOf(k),
    })),
    ...extraStats,
  ];

  return { bars, stats };
}

function socialLook(w: SocialWorld): WorldLook {
  const baseline = new Map<string, Record<string, number>>();
  const coords = (): Record<string, [number, number, number]> =>
    Object.fromEntries(w.actorList().map((a) => [a.id, [a.hint[0], 1 - a.hint[1], 0]]));
  return {
    panels: [{ name: '0D Social Network', u: 0, v: 1, bounds: [0, 1, 0, 1], isGraph: true, backdrop: 'social0d' }],
    key: [
      ['#f59e0b', 'guild'],
      ['#60a5fa', 'court'],
      ['#ef4444', 'watch'],
      ['#c084fc', 'shadow'],
      ['#22c55e', 'pact tie'],
      ['#22d3ee', 'bridge tie'],
      ['#34d399', 'trust bar'],
      ['#f97316', 'rumor bar'],
      ['#c084fc', 'fear bar'],
      ['#38bdf8', 'morale bar'],
      ['#f43f5e', 'scandal / ostracize'],
      ['#94a3b8', 'censor halo'],
      ['#facc15', 'amplify / legitimacy'],
    ],
    nodeCoords: coords,
    draw: () => {
      const nodes: Graph0DNode[] = w.actorList().map((a) => {
        const censor = Math.max(a.censored, w.silenceOf(a));
        const amp = Math.max(a.amplified, w.amplifyOf(a));
        const halos: Graph0DNode['halos'] = [];
        if (censor > 0.05) {
          halos.push({ label: `censor ${Math.round(censor * 100)}%`, strength: censor, color: '#94a3b8' });
        }
        if (amp > 1.05) {
          halos.push({
            label: `amp x${amp.toFixed(1)}`,
            strength: Math.min(1, (amp - 1) / 2),
            color: '#facc15',
          });
        }
        if (a.ostracized > 0.05) {
          halos.push({
            label: `ostracize ${Math.round(a.ostracized * 100)}%`,
            strength: a.ostracized,
            color: '#f43f5e',
          });
        }
        if (a.polarized > 0.05) {
          halos.push({
            label: `polarize ${Math.round(a.polarized * 100)}%`,
            strength: a.polarized,
            color: '#fb923c',
          });
        }

        const roleText =
          a.faction !== a.originalFaction ? `${a.role} [-> ${a.faction}]` : a.role;
        const { bars, stats } = selectPromotedBarsAndStats(
          a.id,
          a.stats,
          baseline,
          SOCIAL_DEFAULT_BARS,
          SOCIAL_STAT_COLOR,
          SOCIAL_EXTRA_PROMOTE_THRESHOLD,
        );

        return {
          id: a.id,
          name: a.name,
          role: roleText,
          group: a.faction,
          color: FACTION_COLOR[a.faction] ?? '#e5e7eb',
          x: a.hint[0],
          y: 1 - a.hint[1],
          bars,
          stats,
          halos,
        };
      });

      const seen = new Set<string>();
      const edges: Graph0DEdge[] = [];
      for (const e of w.edges) {
        const key = e.from < e.to ? `${e.from}|${e.to}|${e.kind}` : `${e.to}|${e.from}|${e.kind}`;
        if (seen.has(key)) continue;
        seen.add(key);
        edges.push({
          from: e.from,
          to: e.to,
          weight: e.trust,
          active: e.active,
          kind: e.kind,
          color: SOCIAL_EDGE_COLOR[e.kind] ?? '#475569',
        });
      }

      const rawThreads = w.activeThreads.size > 0 ? [...w.activeThreads.values()] : w.threads;
      const threads: Graph0DThread[] = rawThreads.map((t) => ({
        id: t.id,
        from: t.fromId,
        to: t.toId,
        progress: t.progress,
        stealth: t.stealth,
        ...(t.measure ? { kind: t.measure } : {}),
      }));

      const out: Drawable[] = [{ k: 'graph0d', world: 'social', nodes, edges, threads }];
      appendCalloutsFromWorld(out, w, { nodeCoords: coords() });
      return out;
    },
  };
}

const OCCULT_KIND_COLOR: Record<string, string> = {
  altar: '#facc15',
  relic: '#f472b6',
  person: '#38bdf8',
  sanctum: '#a78bfa',
  summon: '#2dd4bf',
};

const TIE_COLOR: Record<string, string> = {
  bloodline: '#dc2626',
  covenant: '#3b82f6',
  resonance: '#a855f7',
  curse: '#ec4899',
};

function occultLook(w: OccultWorld): WorldLook {
  const baseline = new Map<string, Record<string, number>>();
  const coords = (): Record<string, [number, number, number]> =>
    Object.fromEntries(w.entityList().map((e) => [e.id, [e.hint[0], 1 - e.hint[1], 0]]));
  return {
    panels: [{ name: '0D Sympathetic Sanctum', u: 0, v: 1, bounds: [0, 1, 0, 1], isGraph: true, backdrop: 'occult0d' }],
    key: [
      ['#facc15', 'altar / faith / consecrate'],
      ['#f472b6', 'relic / true-name'],
      ['#38bdf8', 'person / spirit'],
      ['#2dd4bf', 'summon spirit'],
      ['#dc2626', 'bloodline tie / blood'],
      ['#3b82f6', 'covenant tie'],
      ['#a855f7', 'resonance tie / omen'],
      ['#ec4899', 'curse tie / hex'],
      ['#22d3ee', 'ward ring'],
      ['#818cf8', 'veil shroud'],
    ],
    nodeCoords: coords,
    draw: () => {
      const nodes: Graph0DNode[] = w.entityList().map((e) => {
        const ward = w.wardOf(e);
        const veil = w.concealOf(e);
        const consec = w.sympathyOf(e);
        const halos: Graph0DNode['halos'] = [];
        if (ward > 0.05) {
          halos.push({ label: `ward ${Math.round(ward * 100)}%`, strength: ward, color: '#22d3ee' });
        }
        if (veil > 0.05) {
          halos.push({ label: `veil ${Math.round(veil * 100)}%`, strength: veil, color: '#818cf8' });
        }
        if (consec > 1.05) {
          halos.push({
            label: `consecrate x${consec.toFixed(1)}`,
            strength: Math.min(1, (consec - 1) / 2),
            color: '#facc15',
          });
        }
        if (e.trueNameMark > 5) {
          halos.push({
            label: `true-name ${Math.round(e.trueNameMark)}`,
            strength: clamp(e.trueNameMark / 100, 0.2, 1),
            color: '#f472b6',
          });
        }
        const { bars, stats } = selectPromotedBarsAndStats(
          e.id,
          e.stats,
          baseline,
          OCCULT_DEFAULT_BARS,
          OCCULT_STAT_COLOR,
          OCCULT_EXTRA_PROMOTE_THRESHOLD,
        );
        return {
          id: e.id,
          name: e.name,
          role: `${e.kind} | C${e.circle}`,
          group: e.kind,
          color: OCCULT_KIND_COLOR[e.kind] ?? '#e5e7eb',
          x: e.hint[0],
          y: 1 - e.hint[1],
          isSummon: e.kind === 'summon' || Boolean(e.isSummon),
          bars,
          stats,
          halos,
        };
      });

      const seen = new Set<string>();
      const edges: Graph0DEdge[] = [];
      for (const t of w.ties) {
        const key = t.from < t.to ? `${t.from}|${t.to}|${t.kind}` : `${t.to}|${t.from}|${t.kind}`;
        if (seen.has(key)) continue;
        seen.add(key);
        edges.push({
          from: t.from,
          to: t.to,
          weight: t.weight,
          active: t.active,
          kind: t.kind,
          color: TIE_COLOR[t.kind] ?? '#64748b',
          ...(t.kind === 'curse' ? { dashed: true } : {}),
        });
      }

      const rawThreads = w.activeThreads.size > 0 ? [...w.activeThreads.values()] : w.threads;
      const threads: Graph0DThread[] = rawThreads.map((t) => ({
        id: t.id,
        from: t.fromId,
        to: t.toId,
        progress: t.progress,
        stealth: t.concealed,
        ...(t.tieKind ? { kind: t.tieKind, color: TIE_COLOR[t.tieKind] } : {}),
      }));

      const out: Drawable[] = [{ k: 'graph0d', world: 'occult', nodes, edges, threads }];
      appendCalloutsFromWorld(out, w, { nodeCoords: coords() });
      return out;
    },
  };
}

/* ========================================================================= */
/* 5. Unified WorldLook Dispatcher                                           */
/* ========================================================================= */

export interface SceneLike {
  readonly name: string;
  readonly world: unknown;
}

export function lookOf(scene: SceneLike): WorldLook {
  switch (scene.name) {
    case 'rpg': return rpg(scene.world as RpgWorld);
    case 'rigid2d': return rigid(scene.world as RigidWorld);
    case 'sand': return sand(scene.world as SandWorld);
    case 'kinematic3d': return kinematic(scene.world as KinematicWorld);
    case 'rapier3d': return rapier(scene.world as RapierWorld);
    case 'voxel3d': return voxel(scene.world as VoxelWorld);
    case 'social': return socialLook(scene.world as SocialWorld);
    case 'occult': return occultLook(scene.world as OccultWorld);
    default:
      return {
        panels: [{ name: 'side', u: 0, v: 1, bounds: [-2, 20, -6, 6] }],
        key: [],
        draw: () => [],
      };
  }
}
