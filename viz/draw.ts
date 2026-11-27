/**
 * What each test world looks like: a world-specific snapshot turned into plain drawables in world
 * metres (the Performer's frame). The viewer projects them onto one or two panels per world.
 * This file only *reads* world state; it never changes it.
 */
import type { Vec3 } from '../src/util/vec.ts';
import type { Scene } from '../worlds/scenes.ts';
import type { RapierWorld } from '../worlds/rapier/world.ts';
import { TILE, type RpgWorld } from '../worlds/rpg/world.ts';
import type { RigidWorld } from '../worlds/rigid2d/world.ts';
import { CELL, type SandWorld } from '../worlds/sand/world.ts';
import type { KinematicWorld } from '../worlds/kinematic/world.ts';
import type { VoxelWorld } from '../worlds/voxel/world.ts';

/** A body: an entity, a rigid body, a mob. `hp` is health or integrity as a fraction, `tags` are statuses. */
export interface Ball { k: 'ball'; id: number; p: Vec3; r: number; c: string; hp?: number; tags?: string[]; label?: string }
/** A convex solid given by its corners (an oriented crate), or an axis-aligned box when `h` is set. */
export interface Solid { k: 'solid'; id: number; pts: Vec3[]; c: string; hp?: number }
/** A 2D cell grid in the x-y plane: one palette index per cell (as a character), row-major from the bottom. */
export interface Grid2 { k: 'grid2'; o: [number, number]; cell: number; w: number; h: number; data: string; pal: string[]; heat?: string }
/** A 3D voxel grid; x fastest, then y, then z. */
export interface Vox { k: 'vox'; o: Vec3; cell: number; n: [number, number, number]; data: string; pal: string[]; marks?: string }
/** A field the world holds, such as a gravity zone. */
export interface Zone { k: 'zone'; p: Vec3; r: number; c: string; label: string }
export type Drawable = Ball | Solid | Grid2 | Vox | Zone;

/** How a panel projects world metres: horizontal axis u, vertical axis v (both pointing right / up). */
export interface Panel { name: string; u: 0 | 1 | 2; v: 0 | 1 | 2; bounds: [number, number, number, number] }

export interface WorldLook {
  panels: Panel[];
  /** A legend of what the world's own colours mean. */
  key: Array<[string, string]>;
  draw(): Drawable[];
}

const HEAT_LEVELS = '0123456789';
const heatChar = (k: number, scale: number): string => HEAT_LEVELS[Math.max(0, Math.min(9, Math.round((9 * Math.log1p(Math.max(0, k) / scale)) / Math.log1p(20))))]!;

function rpg(w: RpgWorld): WorldLook {
  const pal = ['', '#6b7280', '#4b5563', '#1d4ed8'];
  return {
    panels: [{ name: 'top-down', u: 0, v: 1, bounds: [0, w.w * TILE, 0, w.h * TILE] }],
    key: [['#e5e7eb', 'caster'], ['#ef4444', 'goblin'], ['#84cc16', 'ally'], ['#6b7280', 'wall'], ['#1d4ed8', 'puddle']],
    draw: () => {
      let data = '';
      for (let y = 0; y < w.h; y++) for (let x = 0; x < w.w; x++) {
        const hp = w.walls.get(`${x},${y}`) ?? 0;
        data += hp > 100 ? '1' : hp > 0 ? '2' : w.water.has(`${x},${y}`) ? '3' : '0';
      }
      const out: Drawable[] = [{ k: 'grid2', o: [0, 0], cell: TILE, w: w.w, h: w.h, data, pal }];
      for (const e of w.entities) {
        const c = e.name === 'caster' ? '#e5e7eb' : e.name === 'ally' ? '#84cc16' : '#ef4444';
        out.push({ k: 'ball', id: e.id, p: [e.x * TILE, e.y * TILE, 0], r: e.radius * TILE, c: e.hp > 0 ? c : '#3f3f46', hp: e.hp / e.maxHp, tags: [...e.statuses, ...(e.wet > 1 ? ['wet'] : []), ...(e.haste.size ? [`haste ${[...e.haste.values()].reduce((a, b) => a * b, 1).toFixed(2)}x`] : [])], label: e.name });
      }
      return out;
    },
  };
}

function rigid(w: RigidWorld): WorldLook {
  return {
    panels: [{ name: 'side', u: 0, v: 1, bounds: [0, w.width, -0.5, 9] }],
    key: [['#c08457', 'body (redder = hotter)'], ['#a78bfa', 'gravity zone']],
    draw: () => {
      const out: Drawable[] = w.zones.map((z) => ({ k: 'zone', p: [z.x, z.y, 0], r: z.r, c: '#a78bfa', label: `gravity ${z.value > 0 ? '+' : ''}${z.value.toFixed(2)}` }));
      for (const b of w.live()) {
        const hot = Math.min(1, b.temp / 600);
        out.push({ k: 'ball', id: b.id, p: [b.x, b.y, 0], r: b.r, c: mix('#c08457', '#ff3b1a', hot), hp: b.integrity / b.maxIntegrity });
      }
      return out;
    },
  };
}

function sand(w: SandWorld): WorldLook {
  // air, sand, water, stone, steam
  const pal = ['', '#d6b26b', '#3b82f6', '#6b7280', '#cbd5e1'];
  return {
    panels: [{ name: 'side', u: 0, v: 1, bounds: [0, w.w * CELL, 0, w.h * CELL] }],
    key: [['#d6b26b', 'sand'], ['#3b82f6', 'water'], ['#6b7280', 'stone'], ['#cbd5e1', 'steam'], ['#ff5a1a', 'heat']],
    draw: () => {
      let data = '';
      let heat = '';
      for (let y = 0; y < w.h; y++) for (let x = 0; x < w.w; x++) {
        const i = w.idx(x, y);
        data += String(w.mat[i]);
        heat += heatChar(w.temp[i]!, 20);
      }
      const out: Drawable[] = [{ k: 'grid2', o: [0, 0], cell: CELL, w: w.w, h: w.h, data, pal, heat }];
      w.particles.forEach((p, i) => out.push({ k: 'ball', id: -1 - i, p: [p.x * CELL, p.y * CELL, 0], r: CELL * 0.6, c: pal[p.mat] || '#d6b26b' }));
      for (const z of w.zones) out.push({ k: 'zone', p: [z.x * CELL, z.y * CELL, 0], r: z.r * CELL, c: '#a78bfa', label: `gravity ${z.value > 0 ? '+' : ''}${z.value.toFixed(2)}` });
      return out;
    },
  };
}

function kinematic(w: KinematicWorld): WorldLook {
  return {
    panels: [
      { name: 'side (x, z)', u: 0, v: 2, bounds: [-3, 24, -0.5, 7] },
      { name: 'top (x, y)', u: 0, v: 1, bounds: [-3, 24, -6, 6] },
    ],
    key: [['#c08457', 'point mass']],
    draw: () => w.points.map((p) => ({ k: 'ball', id: p.id, p: [...p.pos] as Vec3, r: p.r, c: '#c08457' })),
  };
}

/** Rotate v by unit quaternion q. */
function qrot(q: { x: number; y: number; z: number; w: number }, v: Vec3): Vec3 {
  const { x, y, z, w } = q;
  const ix = w * v[0] + y * v[2] - z * v[1];
  const iy = w * v[1] + z * v[0] - x * v[2];
  const iz = w * v[2] + x * v[1] - y * v[0];
  const iw = -x * v[0] - y * v[1] - z * v[2];
  return [ix * w + iw * -x + iy * -z - iz * -y, iy * w + iw * -y + iz * -x - ix * -z, iz * w + iw * -z + ix * -y - iy * -x];
}

function rapier(w: RapierWorld): WorldLook {
  return {
    panels: [
      { name: 'side (x, z)', u: 0, v: 2, bounds: [-3, 24, -0.5, 7] },
      { name: 'top (x, y)', u: 0, v: 1, bounds: [-3, 24, -6, 6] },
    ],
    key: [['#b7791f', 'crate'], ['#94a3b8', 'ball'], ['#fbbf24', 'native projectile (engine body)'], ['#a78bfa', 'gravity zone']],
    draw: () => {
      const out: Drawable[] = [];
      for (const z of w.zones) out.push({ k: 'zone', p: z.region.center, r: z.region.radius, c: '#a78bfa', label: `gravity x${z.factor.toFixed(2)}` });
      const full = (b: RapierWorld['bodies'][number]): number => (b.shape === 'box' ? 2e4 * (2 * b.size) ** 3 : 2e4 * (4 / 3) * Math.PI * b.size ** 3);
      for (const b of w.live()) {
        const p = w.pos(b);
        if (b.shape === 'ball') {
          out.push({ k: 'ball', id: b.id, p, r: b.size, c: '#94a3b8', hp: Math.min(1, b.integrity / full(b)) });
          continue;
        }
        const q = b.rb.rotation();
        const s = b.size;
        const pts: Vec3[] = [];
        for (const dx of [-s, s]) for (const dy of [-s, s]) for (const dz of [-s, s]) {
          const r = qrot(q, [dx, dy, dz]);
          pts.push([p[0] + r[0], p[1] + r[1], p[2] + r[2]]);
        }
        out.push({ k: 'solid', id: b.id, pts, c: '#b7791f', hp: Math.min(1, b.integrity / full(b)) });
      }
      for (const pr of w.projectiles.values()) {
        const t = pr.rb.translation();
        out.push({ k: 'ball', id: 100000 + pr.id, p: [t.x, t.y, t.z], r: pr.radius, c: '#fbbf24', label: 'native' });
      }
      return out;
    },
  };
}

function voxel(w: VoxelWorld): WorldLook {
  // air, stone, dirt, wood, water
  const pal = ['', '#6b7280', '#8b5e34', '#c08457', '#3b82f6'];
  return {
    panels: [
      { name: 'side (x, z), nearest block', u: 0, v: 2, bounds: [0, w.nx, 0, w.nz + 1] },
      { name: 'top (x, y), highest block', u: 0, v: 1, bounds: [0, w.nx, 0, w.ny] },
    ],
    key: [['#6b7280', 'stone'], ['#8b5e34', 'dirt'], ['#c08457', 'wood'], ['#3b82f6', 'water'], ['#ef4444', 'mob'], ['#f97316', 'damaged / heated block']],
    draw: () => {
      let data = '';
      let marks = '';
      for (let i = 0; i < w.cells.length; i++) {
        data += String(w.cells[i]);
        marks += w.damage[i]! > 0 || w.heat[i]! > 0 ? '1' : '0';
      }
      const out: Drawable[] = [{ k: 'vox', o: [0, 0, 0], cell: 1, n: [w.nx, w.ny, w.nz], data, pal, marks }];
      for (const m of w.mobs) out.push({ k: 'ball', id: m.id, p: [...m.pos] as Vec3, r: 0.4, c: m.hp > 0 ? '#ef4444' : '#3f3f46', hp: m.hp / 200, tags: m.lift !== 0 ? [`lift ${m.lift.toFixed(2)}`] : [] });
      return out;
    },
  };
}

function mix(a: string, b: string, t: number): string {
  const pa = [1, 3, 5].map((i) => parseInt(a.slice(i, i + 2), 16));
  const pb = [1, 3, 5].map((i) => parseInt(b.slice(i, i + 2), 16));
  return `#${pa.map((x, i) => Math.round(x + (pb[i]! - x) * t).toString(16).padStart(2, '0')).join('')}`;
}

/** The look of a standard scene, by scene name. */
export function lookOf(scene: Scene): WorldLook {
  switch (scene.name) {
    case 'rpg':
      return rpg(scene.world as RpgWorld);
    case 'rigid2d':
      return rigid(scene.world as RigidWorld);
    case 'sand':
      return sand(scene.world as SandWorld);
    case 'kinematic3d':
      return kinematic(scene.world as KinematicWorld);
    case 'rapier3d':
      return rapier(scene.world as RapierWorld);
    case 'voxel3d':
      return voxel(scene.world as VoxelWorld);
    default:
      return { panels: [{ name: 'side', u: 0, v: 1, bounds: [-2, 20, -6, 6] }], key: [], draw: () => [] };
  }
}
