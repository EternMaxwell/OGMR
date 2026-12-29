/**
 * World snapshot drawables for `viz/` — supports ALL 6 spatial worlds (2D/3D) AND the 2 native
 * 0D graph worlds (`social` & `occult`) via the `graph0d` drawable type!
 */
import type { Vec3 } from '../kits/vec.ts';
import type { KinematicWorld } from '../worlds/kinematic/world.ts';
import type { OccultWorld } from '../worlds/occult/world.ts';
import type { RapierWorld } from '../worlds/rapier/world.ts';
import type { RigidWorld } from '../worlds/rigid2d/world.ts';
import { TILE, type RpgWorld } from '../worlds/rpg/world.ts';
import { CELL, type SandWorld } from '../worlds/sand/world.ts';
import type { SocialWorld } from '../worlds/social/world.ts';
import type { VoxelWorld } from '../worlds/voxel/world.ts';

export interface Ball { k: 'ball'; id: number; p: Vec3; r: number; c: string; hp?: number; tags?: string[]; label?: string }
export interface Solid { k: 'solid'; id: number; pts: Vec3[]; c: string; hp?: number }
export interface Grid2 { k: 'grid2'; o: [number, number]; cell: number; w: number; h: number; data: string; pal: string[]; heat?: string }
export interface Vox { k: 'vox'; o: Vec3; cell: number; n: [number, number, number]; data: string; pal: string[]; marks?: string }
export interface Zone { k: 'zone'; p: Vec3; r: number; c: string; label: string }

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
  halos: Array<{ label: string; strength: number; color: string }>;
}
export interface Graph0DEdge {
  from: string;
  to: string;
  weight: number;
  active: boolean;
  kind: string;
  color: string;
}
export interface Graph0DThread {
  id: number;
  from: string;
  to: string;
  progress: number;
  stealth: number;
}
export interface Graph0D {
  k: 'graph0d';
  world: string;
  nodes: Graph0DNode[];
  edges: Graph0DEdge[];
  threads: Graph0DThread[];
}

export type Drawable = Ball | Solid | Grid2 | Vox | Zone | Graph0D;

export interface Panel {
  name: string;
  u: 0 | 1 | 2;
  v: 0 | 1 | 2;
  bounds: [number, number, number, number];
  isGraph?: boolean;
}

export interface WorldLook {
  panels: Panel[];
  key: Array<[string, string]>;
  draw(): Drawable[];
  /** Optional map from 0D node id -> normalised `[x, y, 0]` coordinate for rendering event ripples on graph nodes. */
  nodeCoords?(): Record<string, [number, number, number]>;
}

const HEAT_LEVELS = '0123456789';
const heatChar = (k: number, scale: number): string =>
  HEAT_LEVELS[Math.max(0, Math.min(9, Math.round((9 * Math.log1p(Math.max(0, k) / scale)) / Math.log1p(20))))]!;

function rpg(w: RpgWorld): WorldLook {
  const pal = ['', '#6b7280', '#4b5563', '#1d4ed8'];
  return {
    panels: [{ name: 'top-down', u: 0, v: 1, bounds: [0, w.w * TILE, 0, w.h * TILE] }],
    key: [['#e5e7eb', 'caster'], ['#ef4444', 'goblin'], ['#84cc16', 'ally'], ['#6b7280', 'wall'], ['#1d4ed8', 'puddle']],
    draw: () => {
      let data = '';
      for (let y = 0; y < w.h; y++)
        for (let x = 0; x < w.w; x++) {
          const hp = w.walls.get(`${x},${y}`) ?? 0;
          data += hp > 100 ? '1' : hp > 0 ? '2' : w.water.has(`${x},${y}`) ? '3' : '0';
        }
      const out: Drawable[] = [{ k: 'grid2', o: [0, 0], cell: TILE, w: w.w, h: w.h, data, pal }];
      for (const e of w.entities) {
        const c = e.name === 'caster' ? '#e5e7eb' : e.name === 'ally' ? '#84cc16' : '#ef4444';
        out.push({
          k: 'ball', id: e.id, p: [e.x * TILE, e.y * TILE, 0], r: e.radius * TILE,
          c: e.hp > 0 ? c : '#3f3f46', hp: e.hp / e.maxHp,
          tags: [
            ...e.statuses,
            ...(e.wet > 1 ? ['wet'] : []),
            ...(e.haste.size ? [`haste ${[...e.haste.values()].reduce((a, b) => a * b, 1).toFixed(2)}x`] : []),
          ],
          label: e.name,
        });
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
      const out: Drawable[] = w.zones.map((z) => ({
        k: 'zone', p: [z.x, z.y, 0], r: z.r, c: '#a78bfa', label: `gravity ${z.value > 0 ? '+' : ''}${z.value.toFixed(2)}`,
      }));
      for (const b of w.live()) {
        const hot = Math.min(1, b.temp / 600);
        out.push({ k: 'ball', id: b.id, p: [b.x, b.y, 0], r: b.r, c: mix('#c08457', '#ff3b1a', hot), hp: b.integrity / b.maxIntegrity });
      }
      return out;
    },
  };
}

function sand(w: SandWorld): WorldLook {
  const pal = ['', '#d6b26b', '#3b82f6', '#6b7280', '#cbd5e1'];
  return {
    panels: [{ name: 'side', u: 0, v: 1, bounds: [0, w.w * CELL, 0, w.h * CELL] }],
    key: [['#d6b26b', 'sand'], ['#3b82f6', 'water'], ['#6b7280', 'stone'], ['#cbd5e1', 'steam'], ['#ff5a1a', 'heat']],
    draw: () => {
      let data = '';
      let heat = '';
      for (let y = 0; y < w.h; y++)
        for (let x = 0; x < w.w; x++) {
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
      { name: 'side (x, z)', u: 0, v: 2, bounds: [-3, 24, -0.5, 7] },
      { name: 'top (x, y)', u: 0, v: 1, bounds: [-3, 24, -6, 6] },
    ],
    key: [['#b7791f', 'crate'], ['#94a3b8', 'ball'], ['#fbbf24', 'native projectile'], ['#a78bfa', 'gravity zone']],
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
        for (const dx of [-s, s])
          for (const dy of [-s, s])
            for (const dz of [-s, s]) {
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
  const pal = ['', '#6b7280', '#8b5e34', '#c08457', '#3b82f6'];
  return {
    panels: [
      { name: 'side (x, z), nearest block', u: 0, v: 2, bounds: [0, w.nx, 0, w.nz + 1] },
      { name: 'top (x, y), highest block', u: 0, v: 1, bounds: [0, w.nx, 0, w.ny] },
    ],
    key: [['#6b7280', 'stone'], ['#8b5e34', 'dirt'], ['#c08457', 'wood'], ['#3b82f6', 'water'], ['#ef4444', 'mob'], ['#f97316', 'damaged / heated']],
    draw: () => {
      let data = '';
      let marks = '';
      for (let i = 0; i < w.cells.length; i++) {
        data += String(w.cells[i]);
        marks += w.damage[i]! > 0 || w.heat[i]! > 0 ? '1' : '0';
      }
      const out: Drawable[] = [{ k: 'vox', o: [0, 0, 0], cell: 1, n: [w.nx, w.ny, w.nz], data, pal, marks }];
      for (const m of w.mobs) {
        out.push({
          k: 'ball', id: m.id, p: [...m.pos] as Vec3, r: 0.4, c: m.hp > 0 ? '#ef4444' : '#3f3f46',
          hp: m.hp / 200, tags: m.lift !== 0 ? [`lift ${m.lift.toFixed(2)}`] : [],
        });
      }
      return out;
    },
  };
}

const FACTION_COLOR: Record<string, string> = {
  guild: '#f59e0b',
  court: '#60a5fa',
  watch: '#ef4444',
  shadow: '#c084fc',
};

function socialLook(w: SocialWorld): WorldLook {
  return {
    panels: [{ name: '0D Social Network', u: 0, v: 1, bounds: [0, 1, 0, 1], isGraph: true }],
    key: [
      ['#f59e0b', 'guild'], ['#60a5fa', 'court'], ['#ef4444', 'watch'], ['#c084fc', 'shadow'],
      ['#f97316', 'rumor bar'], ['#a855f7', 'fear bar'], ['#34d399', 'trust bar'], ['#64748b', 'silenced ring'],
    ],
    nodeCoords: () => Object.fromEntries(w.actorList().map((a) => [a.id, [a.hint[0], 1 - a.hint[1], 0]])),
    draw: () => {
      const nodes: Graph0DNode[] = w.actorList().map((a) => {
        const sil = w.silenceOf(a);
        const amp = w.amplifyOf(a);
        const halos: Graph0DNode['halos'] = [];
        if (sil > 0.05) halos.push({ label: `silence ${Math.round(sil * 100)}%`, strength: sil, color: '#94a3b8' });
        if (Math.abs(amp - 1) > 0.05) halos.push({ label: `amp ×${amp.toFixed(1)}`, strength: Math.min(1, Math.abs(amp - 1)), color: '#facc15' });
        return {
          id: a.id,
          name: a.name,
          role: a.role,
          group: a.faction,
          color: FACTION_COLOR[a.faction] ?? '#e5e7eb',
          x: a.hint[0],
          y: 1 - a.hint[1],
          bars: [
            { label: 'rumor', value: a.rumor, max: 120, color: '#f97316' },
            { label: 'fear', value: a.fear, max: 100, color: '#c084fc' },
            { label: 'trust', value: Math.max(0, a.trust + 50), max: 150, color: a.trust >= 0 ? '#34d399' : '#f43f5e' },
          ],
          halos,
        };
      });
      const edges: Graph0DEdge[] = w.edges
        .filter((e) => e.from < e.to)
        .map((e) => ({ from: e.from, to: e.to, weight: e.trust, active: e.active, kind: 'trust', color: '#475569' }));
      const threads: Graph0DThread[] = [...w.activeThreads.values()].map((t) => ({
        id: t.id, from: t.fromId, to: t.toId, progress: t.progress, stealth: t.stealth,
      }));
      return [{ k: 'graph0d', world: 'social', nodes, edges, threads }];
    },
  };
}

const OCCULT_KIND_COLOR: Record<string, string> = {
  altar: '#facc15',
  relic: '#f472b6',
  person: '#38bdf8',
};
const TIE_COLOR: Record<string, string> = {
  bloodline: '#ef4444',
  covenant: '#facc15',
  sympathy: '#c084fc',
};

function occultLook(w: OccultWorld): WorldLook {
  return {
    panels: [{ name: '0D Sympathetic Sanctum', u: 0, v: 1, bounds: [0, 1, 0, 1], isGraph: true }],
    key: [
      ['#facc15', 'altar / covenant tie'], ['#f472b6', 'relic'], ['#38bdf8', 'person / spirit bar'],
      ['#ef4444', 'bloodline tie'], ['#c084fc', 'sympathy tie'], ['#f43f5e', 'corrupt bar'], ['#22d3ee', 'ward-seal'],
    ],
    nodeCoords: () => Object.fromEntries(w.entityList().map((e) => [e.id, [e.hint[0], 1 - e.hint[1], 0]])),
    draw: () => {
      const nodes: Graph0DNode[] = w.entityList().map((e) => {
        const ward = w.wardOf(e);
        const conceal = w.concealOf(e);
        const symp = w.sympathyOf(e);
        const halos: Graph0DNode['halos'] = [];
        if (ward > 0.05) halos.push({ label: `ward ${Math.round(ward * 100)}%`, strength: ward, color: '#22d3ee' });
        if (conceal > 0.05) halos.push({ label: `veil ${Math.round(conceal * 100)}%`, strength: conceal, color: '#a78bfa' });
        if (Math.abs(symp - 1) > 0.05) halos.push({ label: `symp ×${symp.toFixed(1)}`, strength: Math.min(1, Math.abs(symp - 1)), color: '#f472b6' });
        return {
          id: e.id,
          name: e.name,
          role: `${e.kind} · C${e.circle}`,
          group: e.kind,
          color: OCCULT_KIND_COLOR[e.kind] ?? '#e5e7eb',
          x: e.hint[0],
          y: 1 - e.hint[1],
          bars: [
            { label: 'spirit', value: e.spirit, max: 180, color: '#38bdf8' },
            { label: 'corrupt', value: e.corruption, max: 100, color: '#f43f5e' },
            { label: 'omen', value: e.omen, max: 80, color: '#facc15' },
          ],
          halos,
        };
      });
      const edges: Graph0DEdge[] = w.ties
        .filter((t) => t.from < t.to)
        .map((t) => ({ from: t.from, to: t.to, weight: t.resonance, active: t.active, kind: t.kind, color: TIE_COLOR[t.kind] ?? '#64748b' }));
      const threads: Graph0DThread[] = [...w.activeThreads.values()].map((t) => ({
        id: t.id, from: t.fromId, to: t.toId, progress: t.progress, stealth: t.concealed,
      }));
      return [{ k: 'graph0d', world: 'occult', nodes, edges, threads }];
    },
  };
}

function mix(a: string, b: string, t: number): string {
  const pa = [1, 3, 5].map((i) => parseInt(a.slice(i, i + 2), 16));
  const pb = [1, 3, 5].map((i) => parseInt(b.slice(i, i + 2), 16));
  return `#${pa.map((x, i) => Math.round(x + (pb[i]! - x) * t).toString(16).padStart(2, '0')).join('')}`;
}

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
    default: return { panels: [{ name: 'side', u: 0, v: 1, bounds: [-2, 20, -6, 6] }], key: [], draw: () => [] };
  }
}
