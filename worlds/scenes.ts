/**
 * Interactive Domain Scenarios & Factory Registry (`worlds/scenes.ts`).
 *
 * Every world — 6 spatial worlds (`rpg`, `rigid2d`, `sand`, `kinematic3d`, `rapier3d`, `voxel3d`),
 * 2 native 0D graph worlds (`social`, `occult`), and the contact-free `ideal` world — implements
 * the design-decoupled `DomainScenario` contract (`harness/types.ts`) with presets, interactive
 * world actions, serializable snapshots, scalar metrics, and conformance probes.
 */
import type { CastPreset, DomainKind, DomainScenario, InteractiveActionSpec, ScenarioFactory } from '../harness/types.ts';
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Cast } from '../src/format/types.ts';
import type { ConformanceProbe } from '../src/performer/conformance.ts';
import { Performer, type MagicRun, type PerformerEvent } from '../src/performer/performer.ts';
import type { Adapter } from '../src/performer/port.ts';
import { add, norm, rejectFrom, rotate, scale, type Vec3 } from '../src/util/vec.ts';
import { frostfire } from '../fixtures/lexicons.ts';
import type { CarrierWorldProbe, PhysicalCarriers } from '../kits/physical-carriers.ts';
import { makeSpatialLocus, type SpatialLocus } from '../kits/spatial.ts';
import { IdealAdapter } from './ideal/adapter.ts';
import { KinematicAdapter } from './kinematic/adapter.ts';
import { KinematicWorld } from './kinematic/world.ts';
import { OccultAdapter, type OccultLocus } from './occult/adapter.ts';
import { OccultWorld } from './occult/world.ts';
import { RapierAdapter } from './rapier/adapter.ts';
import { RapierWorld } from './rapier/world.ts';
import { RigidAdapter } from './rigid2d/adapter.ts';
import { RigidWorld } from './rigid2d/world.ts';
import { RpgAdapter } from './rpg/adapter.ts';
import { RpgWorld, TILE } from './rpg/world.ts';
import { SandAdapter } from './sand/adapter.ts';
import { SAND, SandWorld, STONE, WATER } from './sand/world.ts';
import { SocialAdapter, type SocialLocus } from './social/adapter.ts';
import { SocialWorld } from './social/world.ts';
import { VoxelAdapter } from './voxel/adapter.ts';
import { AIR as VOXEL_AIR, DIRT as VOXEL_DIRT, STONE as VOXEL_STONE, VoxelWorld, WATER as VOXEL_WATER, WOOD as VOXEL_WOOD } from './voxel/world.ts';

function withCarriers<A extends Adapter<SpatialLocus> & { carriers: PhysicalCarriers }>(
  world: { step(dt: number): void },
  adapter: A,
): { adapter: A; step: (dt: number) => void } {
  return {
    adapter,
    step: (dt) => {
      world.step(dt);
      adapter.carriers.step(dt);
    },
  };
}

/** Spatial aim presets. */
export type Aim = 'ahead' | 'open' | 'floor' | 'off-target';
export const AIMS: readonly Aim[] = ['ahead', 'open', 'floor', 'off-target'];

const SPATIAL_PRESETS: readonly CastPreset[] = [
  { id: 'ahead', label: 'Ahead', description: 'Aim directly at primary targets' },
  { id: 'open', label: 'Open space', description: 'Aim into open space so projectiles fly full duration' },
  { id: 'floor', label: 'Floor / Wall', description: 'Aim at a nearby surface to test bounces & reflections' },
  { id: 'off-target', label: 'Off-target', description: 'Aim past targets so homing/seeking carriers must turn' },
];

export interface SceneOptions {
  stage?: boolean;
  seed?: number;
}

/** Unified Scene type (extends DomainScenario so harness, tests, benches, and viz share one contract). */
export interface Scene<L = SpatialLocus, W = unknown, Snap = unknown> extends DomainScenario<L, W, Snap> {
  /** Spatial worlds also provide carrier probe segments alongside the generic ConformanceProbe. */
  carrierProbe?: CarrierWorldProbe;
}

const PLANE: Vec3 = [0, 0, 1];

/** Turn a spatial locus's aim by yaw (about normal) and pitch (toward up), in radians. */
function aimedLocus(
  origin: Vec3,
  forward: Vec3,
  normal: Vec3,
  dims: 2 | 3,
  turn: { yaw?: number; pitch?: number } | undefined,
  up: Vec3,
  override?: Record<string, unknown>,
): SpatialLocus {
  const o: Vec3 = Array.isArray(override?.origin) && override.origin.length === 3
    ? [Number(override.origin[0]), Number(override.origin[1]), Number(override.origin[2])]
    : origin;
  let f = Array.isArray(override?.forward) && override.forward.length === 3
    ? norm([Number(override.forward[0]), Number(override.forward[1]), Number(override.forward[2])])
    : norm(forward);
  const yaw = (turn?.yaw ?? 0) + (typeof override?.yaw === 'number' ? override.yaw : 0);
  const pitch = (turn?.pitch ?? 0) + (typeof override?.pitch === 'number' ? override.pitch : 0);
  if (yaw) f = rotate(f, norm(normal), yaw);
  if (pitch) f = norm(add(scale(f, Math.cos(pitch)), scale(norm(rejectFrom(up, f)), Math.sin(pitch))));
  return makeSpatialLocus(o, f, normal, dims);
}

const SIDE_TURNS: Record<Aim, { pitch?: number }> = { ahead: {}, open: { pitch: 0.3 }, floor: { pitch: -0.35 }, 'off-target': { pitch: 0.25 } };
const TURNS_3D: Record<Aim, { yaw?: number; pitch?: number }> = { ahead: {}, open: { pitch: 0.22 }, floor: { pitch: -0.2 }, 'off-target': { yaw: 0.35 } };
const VOXEL_TURNS: Record<Aim, { yaw?: number; pitch?: number }> = { ahead: {}, open: { yaw: 0.2 }, floor: { pitch: -0.3 }, 'off-target': { yaw: 0.4 } };

const asAim = (preset?: string): Aim => (AIMS.includes(preset as Aim) ? (preset as Aim) : 'ahead');

// ---- 1. RPG (top-down 2D, demo.frostfire) --------------------------------------------------

export function rpgScene(opts: SceneOptions = {}): Scene<SpatialLocus, RpgWorld> {
  const world = opts.stage ? new RpgWorld(30, 16, frostfire) : new RpgWorld(24, 12, frostfire);
  const caster = world.addEntity('caster', 2, 6, 100);
  if (opts.stage) {
    world.addEntity('ally', 2.5, 7.5, 100).hp = 45;
    world.addWater(8, 6);
    world.addEntity('goblin', 8.5, 6, 300, { x: 2, y: 6 }).wet = 5;
  }
  for (const [x, y] of [[10, 6], [10.6, 6.8], [10.6, 5.2]] as const) world.addEntity('goblin', x, y, 300, { x: 2, y: 6 });
  for (let y = 3; y <= 9; y++) world.addWall(13, y);
  const turns: Record<Aim, { yaw?: number }> = { ahead: {}, open: { yaw: 0.45 }, floor: { yaw: -0.26 }, 'off-target': { yaw: 0.35 } };
  const { adapter, step } = withCarriers(world, new RpgAdapter(world));
  const probeLocus = makeSpatialLocus([15, 9, 0], [1, 0, 0], PLANE, 2);
  const actions: InteractiveActionSpec[] = [
    { id: 'spawn-goblin', label: 'Spawn Goblin', description: 'Add a goblin raiding toward the caster' },
    { id: 'add-puddle', label: 'Splash Puddle', description: 'Place a conductive water puddle mid-field' },
    { id: 'heal-ally', label: 'Rally Ally', description: 'Spawn or injure a nearby ally to test healing' },
  ];
  return {
    id: 'rpg',
    name: 'rpg',
    domain: 'spatial-2d',
    lexicon: 'demo.frostfire',
    description: 'Top-down 2D RPG skirmish with goblins, statuses (burn/frost/fear), puddles and destructible walls.',
    world,
    adapter,
    step,
    cast: (budget, preset, override) => ({
      locus: aimedLocus(opts.stage ? [3.9, 9, 0] : [3, 9, 0], [1, 0, 0], PLANE, 2, turns[asAim(preset)], [0, 1, 0], override),
      budget,
      source: caster.id,
    }),
    presets: () => SPATIAL_PRESETS,
    actions: () => actions,
    act: (action, payload) => {
      if (action === 'spawn-goblin') {
        const x = typeof payload?.x === 'number' ? payload.x : 9 + (world.entities.length % 4) * 0.8;
        const y = typeof payload?.y === 'number' ? payload.y : 4.5 + (world.entities.length % 5) * 0.9;
        world.addEntity('goblin', x, y, 250, { x: 2, y: 6 });
      } else if (action === 'add-puddle') {
        world.addWater(7, 5);
        world.addWater(7, 6);
        world.addWater(7, 7);
      } else if (action === 'heal-ally') {
        const ally = world.entities.find((e) => e.name === 'ally') ?? world.addEntity('ally', 3, 7.5, 100);
        ally.hp = Math.min(ally.hp, 40);
      }
    },
    snapshot: () => ({
      kind: 'rpg',
      w: world.w,
      h: world.h,
      tile: TILE,
      entities: world.entities.map((e) => ({
        id: e.id, name: e.name, team: e.team, x: e.x, y: e.y, hp: e.hp, maxHp: e.maxHp,
        burn: e.burn, frost: e.frost, fear: e.fear, wet: e.wet, statuses: [...e.statuses],
      })),
      walls: [...world.walls.entries()].filter(([, hp]) => hp > 0),
      water: [...world.water],
    }),
    metrics: () => {
      const goblins = world.entities.filter((e) => e.team === 2);
      const allies = world.entities.filter((e) => e.team === 1);
      return {
        goblinHp: goblins.reduce((s, e) => s + e.hp, 0),
        goblinAlive: goblins.filter((e) => e.hp > 0).length,
        allyHp: allies.reduce((s, e) => s + e.hp, 0),
        totalBurn: goblins.reduce((s, e) => s + e.burn, 0),
        totalFrost: goblins.reduce((s, e) => s + e.frost, 0),
        totalFear: goblins.reduce((s, e) => s + e.fear, 0),
        wallsRemaining: [...world.walls.values()].filter((hp) => hp > 0).length,
      };
    },
    probe: { locus: probeLocus, scope: { concept: 'ogmr.physical:sphere', args: { radius: 3, falloff: 1 } } },
    carrierProbe: {
      region: { center: [15, 9, 0], radius: 3, coneCos: -1, falloff: 1, forward: [1, 0, 0], normal: PLANE, dir: [0, 0, 0] },
      hitSegment: [[3, 9, 0], [30, 9, 0]],
      missSegment: [[3, 3, 0], [6, 3, 0]],
    },
  };
}

// ---- 2. Rigid 2D (side-view 2D, ogmr.physical) ---------------------------------------------

export function rigidScene(opts: SceneOptions = {}): Scene<SpatialLocus, RigidWorld> {
  const world = new RigidWorld(30);
  for (let row = 0; row < 4; row++) for (let col = 0; col < 2; col++) world.addBody(12 + col * 0.5, 0.25 + row * 0.5, 0.25, 20);
  world.addBody(6, 0.3, 0.3, 5);
  if (opts.stage) world.addBody(0.8, 0.3, 0.3, 10).integrity *= 0.4;
  const { adapter, step } = withCarriers(world, new RigidAdapter(world));
  const probeLocus = makeSpatialLocus([12.25, 1, 0], [1, 0, 0], PLANE, 2);
  const actions: InteractiveActionSpec[] = [
    { id: 'add-tower', label: 'Add Crate Stack', description: 'Stack extra bricks at x=16' },
    { id: 'crack-crate', label: 'Crack Crate', description: 'Spawn a damaged crate near caster for repair tests' },
  ];
  return {
    id: 'rigid2d',
    name: 'rigid2d',
    domain: 'spatial-2d',
    lexicon: 'ogmr.physical',
    description: 'Side-view 2D rigid-body physics tower with gravity zones, impulses, heating and fracture.',
    world,
    adapter,
    step,
    cast: (budget, preset, override) => ({
      locus: aimedLocus([2, 1, 0], [1, 0, 0], PLANE, 2, SIDE_TURNS[asAim(preset)], [0, 1, 0], override),
      budget,
    }),
    presets: () => SPATIAL_PRESETS,
    actions: () => actions,
    act: (action) => {
      if (action === 'add-tower') {
        for (let row = 0; row < 3; row++) world.addBody(16, 0.25 + row * 0.5, 0.25, 18);
      } else if (action === 'crack-crate') {
        world.addBody(4.2, 0.3, 0.3, 10).integrity *= 0.35;
      }
    },
    snapshot: () => ({
      kind: 'rigid2d',
      bodies: world.bodies.map((b) => ({ id: b.id, x: b.x, y: b.y, vx: b.vx, vy: b.vy, r: b.r, temp: b.temp, integrity: b.integrity, alive: b.alive })),
      zones: world.zones.length,
    }),
    metrics: () => {
      const intact = world.live();
      return {
        bodiesIntact: intact.length,
        totalIntegrity: intact.reduce((s, b) => s + b.integrity, 0),
        totalKinetic: intact.reduce((s, b) => s + 0.5 * b.m * (b.vx * b.vx + b.vy * b.vy), 0),
        meanTemp: intact.length ? intact.reduce((s, b) => s + b.temp, 0) / intact.length : 0,
      };
    },
    probe: { locus: probeLocus, scope: { concept: 'ogmr.physical:sphere', args: { radius: 2, falloff: 1 } } },
    carrierProbe: {
      region: { center: [12.25, 1, 0], radius: 2, coneCos: -1, falloff: 1, forward: [1, 0, 0], normal: PLANE, dir: [0, 0, 0] },
      hitSegment: [[2, 1, 0], [20, 1, 0]],
      missSegment: [[2, 8, 0], [5, 8, 0]],
    },
  };
}

// ---- 3. Sand (falling-sand 2D cellular automaton, ogmr.physical) ---------------------------

export function sandScene(_opts: SceneOptions = {}): Scene<SpatialLocus, SandWorld> {
  const world = new SandWorld(80, 48);
  world.fill(0, 0, 79, 3, STONE);
  world.fill(20, 4, 34, 8, SAND);
  world.fill(38, 4, 39, 7, STONE);
  world.fill(50, 4, 51, 7, STONE);
  world.fill(40, 4, 49, 6, WATER);
  world.fill(56, 4, 60, 22, STONE);
  const { adapter, step } = withCarriers(world, new SandAdapter(world));
  const probeLocus = makeSpatialLocus([14.5, 3, 0], [1, 0, 0], PLANE, 2);
  const actions: InteractiveActionSpec[] = [
    { id: 'pour-water', label: 'Fill Basin', description: 'Pour extra water into the central pool' },
    { id: 'drop-dune', label: 'Drop Sand Dune', description: 'Pour granular sand onto the left terrace' },
  ];
  return {
    id: 'sand',
    name: 'sand',
    domain: 'spatial-2d',
    lexicon: 'ogmr.physical',
    description: '2D falling-sand cellular automaton: stone, sand, water, steam, melting and blasting.',
    world,
    adapter,
    step,
    cast: (budget, preset, override) => ({
      locus: aimedLocus([1, 3, 0], [1, 0, 0], PLANE, 2, SIDE_TURNS[asAim(preset)], [0, 1, 0], override),
      budget,
    }),
    presets: () => SPATIAL_PRESETS,
    actions: () => actions,
    act: (action) => {
      if (action === 'pour-water') world.fill(40, 7, 49, 10, WATER);
      else if (action === 'drop-dune') world.fill(18, 12, 30, 18, SAND);
    },
    snapshot: () => ({
      kind: 'sand',
      w: world.w,
      h: world.h,
      counts: {
        stone: world.count(STONE),
        sand: world.count(SAND),
        water: world.count(WATER),
      },
    }),
    metrics: () => ({
      stoneCells: world.count(STONE),
      sandCells: world.count(SAND),
      waterCells: world.count(WATER),
      totalHeat: world.temp.reduce((s, t) => s + Math.max(0, t), 0),
    }),
    probe: { locus: probeLocus, scope: { concept: 'ogmr.physical:sphere', args: { radius: 1.5, falloff: 1 } } },
    carrierProbe: {
      region: { center: [14.5, 3, 0], radius: 1.5, coneCos: -1, falloff: 1, forward: [1, 0, 0], normal: PLANE, dir: [0, 0, 0] },
      hitSegment: [[1, 3, 0], [19, 3, 0]],
      missSegment: [[1, 10, 0], [4, 10, 0]],
    },
  };
}

// ---- 4. Kinematic 3D (point masses, ogmr.physical) -----------------------------------------

export function kinematicScene(_opts: SceneOptions = {}): Scene<SpatialLocus, KinematicWorld> {
  const world = new KinematicWorld();
  for (const [x, y] of [[12, 0], [12.6, 0.8], [12.6, -0.8], [13.2, 0]] as const) world.add([x, y, 0.3]);
  const { adapter, step } = withCarriers(world, new KinematicAdapter(world));
  const probeLocus = makeSpatialLocus([12.5, 0, 0.3], [1, 0, 0], [0, 0, 1], 3);
  const actions: InteractiveActionSpec[] = [
    { id: 'add-cluster', label: 'Spawn Mass Cluster', description: 'Add 3 point masses mid-range' },
  ];
  return {
    id: 'kinematic3d',
    name: 'kinematic3d',
    domain: 'spatial-3d',
    lexicon: 'ogmr.physical',
    description: '3D point-mass kinematics with gravity zones, kinetic impulses and thermal heating.',
    world,
    adapter,
    step,
    cast: (budget, preset, override) => ({
      locus: aimedLocus([0, 0, 0.6], [1, 0, 0], [0, 0, 1], 3, TURNS_3D[asAim(preset)], [0, 0, 1], override),
      budget,
    }),
    presets: () => SPATIAL_PRESETS,
    actions: () => actions,
    act: (action) => {
      if (action === 'add-cluster') {
        for (const [x, y] of [[8, -1], [8.5, 0], [8, 1]] as const) world.add([x, y, 0.3]);
      }
    },
    snapshot: () => ({
      kind: 'kinematic3d',
      points: world.points.map((b) => ({ id: b.id, pos: b.pos, vel: b.vel })),
    }),
    metrics: () => ({
      bodyCount: world.points.length,
      totalKinetic: world.points.reduce((s, b) => s + 0.5 * b.m * (b.vel[0] ** 2 + b.vel[1] ** 2 + b.vel[2] ** 2), 0),
    }),
    probe: { locus: probeLocus, scope: { concept: 'ogmr.physical:sphere', args: { radius: 2, falloff: 1 } } },
    carrierProbe: {
      region: { center: [12.5, 0, 0.3], radius: 2, coneCos: -1, falloff: 1, forward: [1, 0, 0], normal: [0, 0, 1], dir: [0, 0, 0] },
      hitSegment: [[0, 0, 0.3], [20, 0, 0.3]],
      missSegment: [[0, 0, 5], [3, 0, 5]],
    },
  };
}

// ---- 5. Rapier 3D (third-party WASM rigid-body engine, ogmr.physical) ----------------------

export function rapierScene(opts: SceneOptions = {}): Scene<SpatialLocus, RapierWorld> {
  const world = new RapierWorld();
  for (const y of [-0.5, 0, 0.5]) for (const z of [0.25, 0.75, 1.25]) world.addBox([12, y, z], 0.25);
  world.addBall([7, 2, 0.3], 0.3);
  if (opts.stage) world.addBox([-1, 2, 0.25], 0.25).integrity *= 0.4;
  const adapter = new RapierAdapter(world);
  const probeLocus = makeSpatialLocus([12, 0, 0.75], [1, 0, 0], [0, 0, 1], 3);
  const actions: InteractiveActionSpec[] = [
    { id: 'drop-crate', label: 'Drop Crate', description: 'Drop a fresh wooden crate onto the target pile' },
  ];
  return {
    id: 'rapier3d',
    name: 'rapier3d',
    domain: 'spatial-3d',
    lexicon: 'ogmr.physical',
    description: '3D Rapier WASM rigid-body engine: shattering crate wall, rolling sphere, and gravity zones.',
    world,
    adapter,
    step: (dt) => world.step(dt),
    dispose: () => world.dispose(),
    cast: (budget, preset, override) => ({
      locus: aimedLocus([0, 0, 0.75], [1, 0, 0], [0, 0, 1], 3, TURNS_3D[asAim(preset)], [0, 0, 1], override),
      budget,
    }),
    presets: () => SPATIAL_PRESETS,
    actions: () => actions,
    act: (action) => {
      if (action === 'drop-crate') world.addBox([11.5, 0, 2.5], 0.25);
    },
    snapshot: () => ({
      kind: 'rapier3d',
      shattered: world.shattered,
      crumbled: world.crumbled,
      bodies: world.live().map((b) => ({ id: b.id, shape: b.shape, size: b.size, pos: world.pos(b), integrity: b.integrity })),
    }),
    metrics: () => {
      const live = world.live();
      return {
        liveBodies: live.length,
        shattered: world.shattered,
        crumbled: world.crumbled,
        totalKinetic: live.reduce((s, b) => {
          const v = world.vel(b);
          return s + 0.5 * b.rb.mass() * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2);
        }, 0),
      };
    },
    probe: { locus: probeLocus, scope: { concept: 'ogmr.physical:sphere', args: { radius: 2, falloff: 1 } } },
    carrierProbe: {
      region: { center: [12, 0, 0.75], radius: 2, coneCos: -1, falloff: 1, forward: [1, 0, 0], normal: [0, 0, 1], dir: [0, 0, 0] },
      hitSegment: [[0, 0, 0.75], [20, 0, 0.75]],
      missSegment: [[0, 0, 5], [3, 0, 5]],
    },
  };
}

// ---- 6. Voxel 3D (unrelated lexicon family demo.voxel) -------------------------------------

export function voxelScene(opts: SceneOptions = {}): Scene<SpatialLocus, VoxelWorld> {
  const world = new VoxelWorld(30, 12, 8);
  world.fill(0, 0, 0, 29, 11, 1, VOXEL_STONE);
  world.fill(10, 3, 2, 14, 8, 3, VOXEL_DIRT);
  world.fill(18, 4, 2, 21, 7, 4, VOXEL_WOOD);
  world.fill(19, 5, 2, 20, 6, 3, VOXEL_AIR);
  world.fill(5, 4, 2, 7, 7, 2, VOXEL_WATER);
  for (const p of [[12, 6, 4.5], [13, 5, 4.5], [16, 7, 2.5]] as const) world.addMob(p);
  if (opts.stage) world.addMob([2, 7.5, 2.5]).hp = 80;
  const { adapter, step } = withCarriers(world, new VoxelAdapter(world));
  const probeLocus = makeSpatialLocus([12, 6, 3], [1, 0, 0], [0, 0, 1], 3);
  const actions: InteractiveActionSpec[] = [
    { id: 'spawn-mob', label: 'Spawn Mob', description: 'Place another mob atop the dirt mound' },
    { id: 'rebuild-hut', label: 'Rebuild Hut', description: 'Restore the wooden voxel hut' },
  ];
  return {
    id: 'voxel3d',
    name: 'voxel3d',
    domain: 'spatial-3d',
    lexicon: 'demo.voxel',
    description: '3D voxel sandbox grounded in unrelated `demo.voxel` family (bridges to `ogmr.physical`).',
    world,
    adapter,
    step,
    cast: (budget, preset, override) => ({
      locus: aimedLocus([1, 6, 4.5], [1, 0, 0], [0, 0, 1], 3, VOXEL_TURNS[asAim(preset)], [0, 0, 1], override),
      budget,
    }),
    presets: () => SPATIAL_PRESETS,
    actions: () => actions,
    act: (action) => {
      if (action === 'spawn-mob') world.addMob([14, 6, 4.5]);
      else if (action === 'rebuild-hut') {
        world.fill(18, 4, 2, 21, 7, 4, VOXEL_WOOD);
        world.fill(19, 5, 2, 20, 6, 3, VOXEL_AIR);
      }
    },
    snapshot: () => ({
      kind: 'voxel3d',
      mobs: world.mobs.map((m) => ({ id: m.id, pos: m.pos, hp: m.hp, lift: m.lift })),
      broken: world.broken,
      burned: world.burned,
    }),
    metrics: () => ({
      mobHp: world.mobs.reduce((s, m) => s + m.hp, 0),
      mobsAlive: world.alive().length,
      blocksBroken: world.broken,
      blocksBurned: world.burned,
    }),
    probe: { locus: probeLocus, scope: { concept: 'ogmr.physical:sphere', args: { radius: 3, falloff: 1 } } },
    carrierProbe: {
      region: { center: [12, 6, 3], radius: 3, coneCos: -1, falloff: 1, forward: [1, 0, 0], normal: [0, 0, 1], dir: [0, 0, 0] },
      hitSegment: [[1, 6, 3], [25, 6, 3]],
      missSegment: [[1, 6, 7.5], [4, 6, 7.5]],
    },
  };
}

// ---- 7. Social 0D (native 0D information network, ogmr.social) -----------------------------

const SOCIAL_PRESETS: readonly CastPreset[] = [
  { id: 'tavern', label: 'Tavern Keeper (Guild)', description: 'Start rumour/effect at the Harbour gossip hub' },
  { id: 'herald', label: 'Town Herald (Court)', description: 'Broadcast from the Court public crier' },
  { id: 'captain', label: 'Watch Captain (Watch)', description: 'Act from the City Watch command centre' },
  { id: 'whisper', label: 'Whisper Broker (Shadow)', description: 'Leak covert threads from the underground' },
  { id: 'magistrate', label: 'Magistrate (Court)', description: 'Target high-influence Court leadership' },
];

export function socialScene(opts: SceneOptions = {}): Scene<SocialLocus, SocialWorld> {
  const world = new SocialWorld(Boolean(opts.stage));
  const adapter = new SocialAdapter(world, opts.seed ?? 1);
  const actions: InteractiveActionSpec[] = [
    { id: 'toggle-censorship', label: 'Toggle Watch Censorship', description: 'Silence/unsilence Captain, Censor & Herald' },
    { id: 'spark-scandal', label: 'Spark Tavern Scandal', description: 'Inject fresh rumours and panic at the Tavern & Shadow hub' },
    { id: 'calm-square', label: 'Calm Public Square', description: 'Reduce fear citywide and rebuild trust' },
    { id: 'toggle-bridge', label: 'Sever/Restore Court Ties', description: 'Cut or restore Guild <-> Court trust links' },
    { id: 'recruit-informant', label: 'Recruit Informant', description: 'Add a new double-agent node linking Shadow, Guild & Watch' },
  ];
  return {
    id: 'social',
    name: 'social',
    domain: 'graph-0d',
    lexicon: 'ogmr.social',
    description: '0D Harbour City social graph: 12 actors across 4 factions, trust edges, rumours, censorship and stealth propagation.',
    world,
    adapter,
    step: (dt) => {
      world.step(dt);
      adapter.step(dt);
    },
    cast: (budget, preset, override) => {
      const requested = typeof override?.actorId === 'string' ? override.actorId : preset;
      const actorId = requested && world.actor(requested) ? requested : 'tavern';
      const topic = typeof override?.topic === 'string' ? override.topic : 'harbour-whisper';
      return { locus: { actorId, topic }, budget, source: actorId };
    },
    presets: () => SOCIAL_PRESETS,
    actions: () => actions,
    act: (action) => {
      if (action === 'toggle-censorship') world.toggleCensorship();
      else if (action === 'spark-scandal') world.sparkScandal();
      else if (action === 'calm-square') world.calmSquare();
      else if (action === 'toggle-bridge') world.toggleGuildCourtBridge();
      else if (action === 'recruit-informant') world.recruitInformant();
    },
    snapshot: () => ({
      kind: 'graph-0d',
      world: 'social',
      nodes: world.actorList().map((a) => ({
        id: a.id,
        name: a.name,
        role: a.role,
        group: a.faction,
        x: a.hint[0],
        y: a.hint[1],
        signals: {
          rumor: a.rumor,
          fear: a.fear,
          trust: a.trust,
          attention: a.attention,
          reputation: a.reputation,
          influence: a.influence,
        },
        mods: {
          silence: world.silenceOf(a),
          amplify: world.amplifyOf(a),
        },
      })),
      edges: world.edges
        .filter((e) => e.from < e.to)
        .map((e) => ({ from: e.from, to: e.to, weight: e.trust, active: e.active, kind: 'trust' })),
      threads: [...world.activeThreads.values()].map((t) => ({
        id: t.id, from: t.fromId, to: t.toId, progress: t.progress, stealth: t.stealth,
      })),
    }),
    metrics: () => {
      const list = world.actorList();
      return {
        actors: list.length,
        totalRumor: list.reduce((s, a) => s + a.rumor, 0),
        totalFear: list.reduce((s, a) => s + a.fear, 0),
        totalTrust: list.reduce((s, a) => s + a.trust, 0),
        totalAttention: list.reduce((s, a) => s + a.attention, 0),
        totalReputation: list.reduce((s, a) => s + a.reputation, 0),
        silencedActors: list.filter((a) => world.silenceOf(a) > 0.1).length,
      };
    },
    probe: { locus: { actorId: 'tavern' }, scope: { concept: 'ogmr.social:hops', args: { depth: 1, decay: 0.6 } } },
  };
}

// ---- 8. Occult 0D (native 0D sympathetic-causality graph, ogmr.occult) ---------------------

const OCCULT_PRESETS: readonly CastPreset[] = [
  { id: 'chalice', label: 'Blood Chalice (Relic)', description: 'Channel through House Ashford’s bloodline relic' },
  { id: 'altar', label: 'Covenant Altar (Circle 1)', description: 'Invoke from the central covenant nexus' },
  { id: 'mirror', label: 'Mirror of Ash (Relic)', description: 'Divination & omen relay to Archivist and Bell Tower' },
  { id: 'matriarch', label: 'Lady Ashford (Bloodline)', description: 'Cast along direct bloodline ties to Heir & Portrait' },
  { id: 'archivist', label: 'Archivist (Keeper)', description: 'Cast from the Vesper keeper of seals' },
];

export function occultScene(opts: SceneOptions = {}): Scene<OccultLocus, OccultWorld> {
  const world = new OccultWorld(Boolean(opts.stage));
  const adapter = new OccultAdapter(world, opts.seed ?? 1);
  const actions: InteractiveActionSpec[] = [
    { id: 'toggle-wards', label: 'Raise/Lower Ward Seals', description: 'Toggle protective wards on Covenant Altar & Heir' },
    { id: 'awaken-relics', label: 'Awaken Relics', description: 'Surge spirit, resonance & omens in all relics' },
    { id: 'purify-altar', label: 'Purify Inner Circles', description: 'Cleanse corruption across Circles 1 & 2' },
    { id: 'toggle-bloodline', label: 'Sever/Bind Bloodline', description: 'Cut or restore Ashford bloodline ties to Heir' },
    { id: 'inscribe-sigil', label: 'Inscribe Bound Sigil', description: 'Bind a new sympathetic relic to the Altar' },
  ];
  return {
    id: 'occult',
    name: 'occult',
    domain: 'graph-0d',
    lexicon: 'ogmr.occult',
    description: '0D Sympathetic Sanctum: entities, relics, altars linked by bloodline, covenant and sympathy ties.',
    world,
    adapter,
    step: (dt) => {
      world.step(dt);
      adapter.step(dt);
    },
    cast: (budget, preset, override) => {
      const requested = typeof override?.entityId === 'string' ? override.entityId : typeof override?.actorId === 'string' ? override.actorId : preset;
      const entityId = requested && world.entity(requested) ? requested : 'chalice';
      return { locus: { entityId, rite: 'invocation' }, budget, source: entityId };
    },
    presets: () => OCCULT_PRESETS,
    actions: () => actions,
    act: (action) => {
      if (action === 'toggle-wards') world.toggleWards();
      else if (action === 'awaken-relics') world.awakenRelics();
      else if (action === 'purify-altar') world.purifyAltar();
      else if (action === 'toggle-bloodline') world.toggleBloodline();
      else if (action === 'inscribe-sigil') world.inscribeSigil();
    },
    snapshot: () => ({
      kind: 'graph-0d',
      world: 'occult',
      nodes: world.entityList().map((e) => ({
        id: e.id,
        name: e.name,
        role: `${e.kind} · C${e.circle}`,
        group: e.kind,
        x: e.hint[0],
        y: e.hint[1],
        signals: {
          spirit: e.spirit,
          corruption: e.corruption,
          resonance: e.resonance,
          omen: e.omen,
          vitality: e.vitality,
        },
        mods: {
          ward: world.wardOf(e),
          conceal: world.concealOf(e),
          sympathy: world.sympathyOf(e),
        },
      })),
      edges: world.ties
        .filter((t) => t.from < t.to)
        .map((t) => ({ from: t.from, to: t.to, weight: t.resonance, active: t.active, kind: t.kind })),
      threads: [...world.activeThreads.values()].map((t) => ({
        id: t.id, from: t.fromId, to: t.toId, progress: t.progress, stealth: t.concealed,
      })),
    }),
    metrics: () => {
      const list = world.entityList();
      return {
        entities: list.length,
        totalSpirit: list.reduce((s, e) => s + e.spirit, 0),
        totalCorruption: list.reduce((s, e) => s + e.corruption, 0),
        totalResonance: list.reduce((s, e) => s + e.resonance, 0),
        totalOmen: list.reduce((s, e) => s + e.omen, 0),
        totalVitality: list.reduce((s, e) => s + e.vitality, 0),
        wardedEntities: list.filter((e) => world.wardOf(e) > 0.1).length,
      };
    },
    probe: { locus: { entityId: 'chalice' }, scope: { concept: 'ogmr.occult:bloodline', args: { generations: 1 } } },
  };
}

// ---- 9. Ideal reference world (contact-free, any lexicon) ----------------------------------

export function idealScene(reg: LexiconRegistry, lexicon = 'ogmr.physical'): Scene<SpatialLocus, null> {
  const adapter = new IdealAdapter(reg, lexicon);
  const locus = makeSpatialLocus([0, 0, 0], [1, 0, 0], [0, 0, 1], 3);
  let elapsed = 0;
  return {
    id: 'ideal',
    name: 'ideal',
    domain: 'spatial-3d',
    lexicon,
    description: 'Contact-free reference world grounding every concept of a lexicon (for codec measurements).',
    world: null,
    adapter,
    step: (dt) => {
      elapsed += dt;
      adapter.step(dt);
    },
    cast: (budget) => ({ locus, budget }),
    presets: () => [{ id: 'default', label: 'Default' }],
    snapshot: () => ({ kind: 'ideal', t: elapsed }),
    metrics: () => ({ t: elapsed }),
    probe: { locus },
  };
}

// ---- Factory Registry & Legacy Scene Lists -------------------------------------------------

export function spatialScenes(opts: SceneOptions = {}): Scene<SpatialLocus>[] {
  return [rpgScene(opts), rigidScene(opts), sandScene(opts), kinematicScene(opts), rapierScene(opts), voxelScene(opts)];
}

export const allScenes = (opts: SceneOptions = {}): Scene<any, any>[] => [
  ...spatialScenes(opts),
  socialScene(opts),
  occultScene(opts),
];

function makeFactory<L, W>(
  id: string,
  name: string,
  domain: DomainKind,
  lexicon: string,
  description: string,
  create: (opts?: SceneOptions) => Scene<L, W>,
): ScenarioFactory<L, W> {
  return { id, name, domain, lexicon, description, create };
}

export const SCENARIO_FACTORIES: readonly ScenarioFactory<any, any>[] = [
  makeFactory('rpg', 'RPG Skirmish (2D)', 'spatial-2d', 'demo.frostfire', 'Top-down 2D RPG grid with goblins, statuses, puddles & walls.', rpgScene),
  makeFactory('rigid2d', 'Rigid Tower (2D)', 'spatial-2d', 'ogmr.physical', 'Side-view 2D rigid bodies, gravity zones & fracture.', rigidScene),
  makeFactory('sand', 'Falling Sand (2D)', 'spatial-2d', 'ogmr.physical', '2D cellular automaton with stone, sand, water & heat.', sandScene),
  makeFactory('kinematic3d', 'Kinematic Masses (3D)', 'spatial-3d', 'ogmr.physical', '3D point masses with impulses, gravity & thermal transfer.', kinematicScene),
  makeFactory('rapier3d', 'Rapier Engine (3D)', 'spatial-3d', 'ogmr.physical', 'Real WASM 3D physics engine with shattering crates.', rapierScene),
  makeFactory('voxel3d', 'Voxel Sandbox (3D)', 'spatial-3d', 'demo.voxel', '3D voxel sandbox in unrelated `demo.voxel` lexicon family.', voxelScene),
  makeFactory('social', 'Harbour Intrigue (0D)', 'graph-0d', 'ogmr.social', '0D social graph of 12 actors, factions, rumours & censorship.', socialScene),
  makeFactory('occult', 'Sympathetic Sanctum (0D)', 'graph-0d', 'ogmr.occult', '0D occult web of relics, bloodlines, covenants & ward seals.', occultScene),
];

export function scenarioFactory(id: string): ScenarioFactory<any, any> | undefined {
  return SCENARIO_FACTORIES.find((f) => f.id === id);
}

// ---- Host Loop Helper ----------------------------------------------------------------------

export interface RunResult<L = unknown> {
  run: MagicRun<L>;
  events: PerformerEvent<L>[];
  performer: Performer<L>;
}

/** Host loop: Performer ticks, then the world steps. Runs until the magic finishes (plus settle time). */
export function runMagic<L>(
  scene: Pick<DomainScenario<L, unknown, unknown>, 'adapter' | 'step' | 'cast'>,
  reg: LexiconRegistry,
  magicInput: unknown,
  opts: { budget?: number; preset?: string; aim?: Aim; seconds?: number; dt?: number; settle?: number; onTick?: (t: number, run: MagicRun<L>, p: Performer<L>) => void } = {},
): RunResult<L> {
  const events: PerformerEvent<L>[] = [];
  const performer = new Performer<L>({ registry: reg, adapter: scene.adapter, onEvent: (e) => events.push(e) });
  const run = performer.perform(magicInput, scene.cast(opts.budget ?? 400, opts.preset ?? opts.aim));
  const dt = opts.dt ?? 1 / 30;
  const seconds = opts.seconds ?? 30;
  let settle = opts.settle ?? 0.5;
  for (let t = 0; t < seconds; t += dt) {
    performer.tick(dt);
    scene.step(dt);
    opts.onTick?.(run.t, run, performer);
    if (run.done && (settle -= dt) <= 0) break;
  }
  return { run, events, performer };
}

export { SAND, STONE };
