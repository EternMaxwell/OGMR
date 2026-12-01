/**
 * Standard headless scenes for the six test worlds, plus a host loop.
 * A scene = a world, its thin adapter, and how a caster in that world aims (the cast frame).
 */
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Cast } from '../src/format/types.ts';
import type { ConformanceProbe } from '../src/performer/conformance.ts';
import { Performer, type MagicRun, type PerformerEvent } from '../src/performer/performer.ts';
import type { Adapter } from '../src/performer/port.ts';
import { add, norm, rejectFrom, rotate, scale, type Vec3 } from '../src/util/vec.ts';
import { frostfire } from '../fixtures/lexicons.ts';
import type { CarrierWorldProbe, PhysicalCarriers } from '../lexicons/physical-carriers.ts';
import { IdealAdapter } from './ideal/adapter.ts';
import { KinematicAdapter } from './kinematic/adapter.ts';
import { KinematicWorld } from './kinematic/world.ts';
import { RigidAdapter } from './rigid2d/adapter.ts';
import { RigidWorld } from './rigid2d/world.ts';
import { RapierAdapter } from './rapier/adapter.ts';
import { RapierWorld } from './rapier/world.ts';
import { RpgAdapter } from './rpg/adapter.ts';
import { VoxelAdapter } from './voxel/adapter.ts';
import { AIR as VOXEL_AIR, DIRT as VOXEL_DIRT, STONE as VOXEL_STONE, VoxelWorld, WATER as VOXEL_WATER, WOOD as VOXEL_WOOD } from './voxel/world.ts';
import { RpgWorld } from './rpg/world.ts';
import { SandAdapter } from './sand/adapter.ts';
import { SandWorld, STONE, SAND, WATER } from './sand/world.ts';

/**
 * A plain world moves carriers with the root lexicon's kit, stepped together with the world.
 */
function withCarriers<A extends Adapter & { carriers: PhysicalCarriers }>(world: { step(dt: number): void }, adapter: A): { adapter: A; step: (dt: number) => void } {
  return {
    adapter,
    step: (dt) => {
      world.step(dt);
      adapter.carriers.step(dt);
    },
  };
}

/**
 * Where the caster aims. `ahead` is straight at the scene's targets; `open` into open space (a
 * projectile can fly its whole life); `floor` at a surface to bounce off before any body;
 * `off-target` past the targets, so a seeking carrier has to turn to find them.
 */
export type Aim = 'ahead' | 'open' | 'floor' | 'off-target';
export const AIMS: readonly Aim[] = ['ahead', 'open', 'floor', 'off-target'];

export interface SceneOptions {
  /**
   * Stage the scene for showing magic: the cast leaves from the caster's hand (not from inside the
   * caster), and the scene gains what the examples act on: a wounded ally beside the caster, damaged
   * structures to repair, a goblin standing in a puddle. The plain scenes stay the regression baseline.
   */
  stage?: boolean;
}

export interface Scene<W = unknown> {
  name: string;
  world: W;
  adapter: Adapter;
  step(dt: number): void;
  cast(budget: number, aim?: Aim): Cast;
  /** Where the conformance checks act, and the probe segments the carrier kit's checks use. */
  probe: ConformanceProbe & CarrierWorldProbe;
  /** Release engine resources (WASM memory), for worlds that hold any. */
  dispose?(): void;
}

const PLANE: Cast['normal'] = [0, 0, 1];

/** Turn a cast's aim by yaw (about the cast normal) and pitch (toward `up`), in radians. */
function aimed(cast: Cast, turn: { yaw?: number; pitch?: number } | undefined, up: Vec3): Cast {
  if (!turn) return cast;
  let f = rotate(norm(cast.forward), norm(cast.normal), turn.yaw ?? 0);
  if (turn.pitch) f = norm(add(scale(f, Math.cos(turn.pitch)), scale(norm(rejectFrom(up, f)), Math.sin(turn.pitch))));
  return { ...cast, forward: f };
}

/** Goblins clustered in front of a wall; the caster stands to the left. */
export function rpgScene(opts: SceneOptions = {}): Scene<RpgWorld> {
  // Staged, the map is larger, so a long-range projectile aimed into open space can expire in it.
  const world = opts.stage ? new RpgWorld(30, 16, frostfire) : new RpgWorld(24, 12, frostfire);
  const caster = world.addEntity('caster', 2, 6, 100);
  if (opts.stage) {
    world.addEntity('ally', 2.5, 7.5, 100).hp = 45; // wounded, beside the caster
    world.addWater(8, 6); // a puddle, and a goblin standing in it
    world.addEntity('goblin', 8.5, 6, 300, { x: 2, y: 6 }).wet = 5;
  }
  for (const [x, y] of [[10, 6], [10.6, 6.8], [10.6, 5.2]] as const) world.addEntity('goblin', x, y, 300, { x: 2, y: 6 });
  for (let y = 3; y <= 9; y++) world.addWall(13, y);
  // Top-down: no up. Open space and the off-target aim pass over the goblins and the wall's end;
  // the floor aim strikes the wall's lower end, under the goblins.
  const turns: Record<Aim, { yaw?: number }> = { ahead: {}, open: { yaw: 0.45 }, floor: { yaw: -0.26 }, 'off-target': { yaw: 0.35 } };
  return {
    name: 'rpg', world, ...withCarriers(world, new RpgAdapter(world)),
    cast: (budget, aim = 'ahead') => aimed({ origin: opts.stage ? [3.9, 9, 0] : [3, 9, 0], forward: [1, 0, 0], normal: PLANE, budget, source: caster.id }, turns[aim], [0, 1, 0]),
    probe: { region: { center: [15, 9, 0], radius: 3, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[3, 9, 0], [30, 9, 0]], missSegment: [[3, 3, 0], [6, 3, 0]] },
  };
}

/** A brick tower on the ground plus a loose ball. */
export function rigidScene(opts: SceneOptions = {}): Scene<RigidWorld> {
  const world = new RigidWorld(30);
  for (let row = 0; row < 4; row++) for (let col = 0; col < 2; col++) world.addBody(12 + col * 0.5, 0.25 + row * 0.5, 0.25, 20);
  world.addBody(6, 0.3, 0.3, 5);
  if (opts.stage) world.addBody(0.8, 0.3, 0.3, 10).integrity *= 0.4; // a cracked crate behind the caster
  return {
    name: 'rigid2d', world, ...withCarriers(world, new RigidAdapter(world)),
    cast: (budget, aim = 'ahead') => aimed({ origin: [2, 1, 0], forward: [1, 0, 0], normal: PLANE, budget }, SIDE_TURNS[aim], [0, 1, 0]),
    probe: { region: { center: [12.25, 1, 0], radius: 2, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[2, 1, 0], [20, 1, 0]], missSegment: [[2, 8, 0], [5, 8, 0]] },
  };
}

/** Stone floor, a sand dune, a water pool and a stone wall. */
export function sandScene(_opts: SceneOptions = {}): Scene<SandWorld> {
  const world = new SandWorld(80, 48);
  world.fill(0, 0, 79, 3, STONE);
  world.fill(20, 4, 34, 8, SAND);
  world.fill(38, 4, 39, 7, STONE);
  world.fill(50, 4, 51, 7, STONE);
  world.fill(40, 4, 49, 6, WATER);
  world.fill(56, 4, 60, 22, STONE);
  return {
    name: 'sand', world, ...withCarriers(world, new SandAdapter(world)),
    cast: (budget, aim = 'ahead') => aimed({ origin: [1, 3, 0], forward: [1, 0, 0], normal: PLANE, budget }, SIDE_TURNS[aim], [0, 1, 0]),
    probe: { region: { center: [14.5, 3, 0], radius: 1.5, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[1, 3, 0], [19, 3, 0]], missSegment: [[1, 10, 0], [4, 10, 0]] },
  };
}

/** Point masses on a plane in 3D; z is up. */
export function kinematicScene(_opts: SceneOptions = {}): Scene<KinematicWorld> {
  const world = new KinematicWorld();
  for (const [x, y] of [[12, 0], [12.6, 0.8], [12.6, -0.8], [13.2, 0]] as const) world.add([x, y, 0.3]);
  return {
    name: 'kinematic3d', world, ...withCarriers(world, new KinematicAdapter(world)),
    cast: (budget, aim = 'ahead') => aimed({ origin: [0, 0, 0.6], forward: [1, 0, 0], normal: [0, 0, 1], budget }, TURNS_3D[aim], [0, 0, 1]),
    probe: { region: { center: [12.5, 0, 0.3], radius: 2, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[0, 0, 0.3], [20, 0, 0.3]], missSegment: [[0, 0, 5], [3, 0, 5]] },
  };
}

/** A wall of crates and a ball in a real third-party 3D physics engine (Rapier); z is up. */
export function rapierScene(opts: SceneOptions = {}): Scene<RapierWorld> {
  const world = new RapierWorld();
  for (const y of [-0.5, 0, 0.5]) for (const z of [0.25, 0.75, 1.25]) world.addBox([12, y, z], 0.25);
  world.addBall([7, 2, 0.3], 0.3);
  if (opts.stage) world.addBox([-1, 2, 0.25], 0.25).integrity *= 0.4; // a cracked crate behind the caster
  return {
    name: 'rapier3d', world, adapter: new RapierAdapter(world), step: (dt) => world.step(dt), dispose: () => world.dispose(),
    cast: (budget, aim = 'ahead') => aimed({ origin: [0, 0, 0.75], forward: [1, 0, 0], normal: [0, 0, 1], budget }, TURNS_3D[aim], [0, 0, 1]),
    probe: { region: { center: [12, 0, 0.75], radius: 2, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[0, 0, 0.75], [20, 0, 0.75]], missSegment: [[0, 0, 5], [3, 0, 5]] },
  };
}

/** A voxel sandbox grounded in the demo.voxel family: stone floor, a dirt mound, a wooden hut, a pool and three mobs. */
export function voxelScene(opts: SceneOptions = {}): Scene<VoxelWorld> {
  const world = new VoxelWorld(30, 12, 8);
  world.fill(0, 0, 0, 29, 11, 1, VOXEL_STONE);
  world.fill(10, 3, 2, 14, 8, 3, VOXEL_DIRT);
  world.fill(18, 4, 2, 21, 7, 4, VOXEL_WOOD);
  world.fill(19, 5, 2, 20, 6, 3, VOXEL_AIR);
  world.fill(5, 4, 2, 7, 7, 2, VOXEL_WATER);
  for (const p of [[12, 6, 4.5], [13, 5, 4.5], [16, 7, 2.5]] as const) world.addMob(p);
  if (opts.stage) world.addMob([2, 7.5, 2.5]).hp = 80; // a wounded mob beside the caster
  return {
    name: 'voxel3d', world, ...withCarriers(world, new VoxelAdapter(world)),
    cast: (budget, aim = 'ahead') => aimed({ origin: [1, 6, 4.5], forward: [1, 0, 0], normal: [0, 0, 1], budget }, VOXEL_TURNS[aim], [0, 0, 1]),
    probe: { region: { center: [12, 6, 3], radius: 3, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[1, 6, 3], [25, 6, 3]], missSegment: [[1, 6, 7.5], [4, 6, 7.5]] },
  };
}

/** Side-view 2D aims: pitch turns against gravity, up the screen. */
const SIDE_TURNS: Record<Aim, { pitch?: number }> = { ahead: {}, open: { pitch: 0.3 }, floor: { pitch: -0.35 }, 'off-target': { pitch: 0.25 } };
/** 3D aims: open space is up, the floor is the ground ahead, off-target passes beside the targets. */
const TURNS_3D: Record<Aim, { yaw?: number; pitch?: number }> = { ahead: {}, open: { pitch: 0.22 }, floor: { pitch: -0.2 }, 'off-target': { yaw: 0.35 } };
const VOXEL_TURNS: Record<Aim, { yaw?: number; pitch?: number }> = { ahead: {}, open: { yaw: 0.2 }, floor: { pitch: -0.3 }, 'off-target': { yaw: 0.4 } };

export const allScenes = (opts: SceneOptions = {}): Scene[] => [rpgScene(opts), rigidScene(opts), sandScene(opts), kinematicScene(opts), rapierScene(opts), voxelScene(opts)];

/** Contact-free reference world grounding every energetic concept of a lexicon (for codec measurements). */
export function idealScene(reg: LexiconRegistry, lexicon = 'ogmr.physical'): Scene<null> {
  const adapter = new IdealAdapter(reg, lexicon);
  return {
    name: 'ideal', world: null, adapter, step: (dt) => adapter.step(dt),
    cast: (budget) => ({ origin: [0, 0, 0], forward: [1, 0, 0], normal: [0, 0, 1], budget }),
    probe: { region: { center: [0, 0, 0], radius: 1, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[0, 0, 0], [1, 0, 0]], missSegment: [[0, 0, 0], [1, 0, 0]] },
  };
}

export interface RunResult {
  run: MagicRun;
  events: PerformerEvent[];
  performer: Performer;
}

/** Host loop: Performer ticks, then the world steps. Runs until the magic finishes (plus settle time). */
export function runMagic(
  scene: Scene,
  reg: LexiconRegistry,
  magic: unknown,
  opts: { budget?: number; seconds?: number; dt?: number; settle?: number; onTick?: (t: number, run: MagicRun, p: Performer) => void } = {},
): RunResult {
  const events: PerformerEvent[] = [];
  const performer = new Performer({ registry: reg, adapter: scene.adapter, onEvent: (e) => events.push(e) });
  const run = performer.perform(magic, scene.cast(opts.budget ?? 400));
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
