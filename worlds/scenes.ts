/**
 * Standard headless scenes for the six test worlds, plus a host loop.
 * A scene = a world, its thin adapter, and how a caster in that world aims (the cast frame).
 */
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Cast } from '../src/format/types.ts';
import type { ConformanceProbe } from '../src/performer/conformance.ts';
import { Performer, type MagicRun, type PerformerEvent } from '../src/performer/performer.ts';
import type { Adapter } from '../src/performer/port.ts';
import { frostfire } from '../fixtures/lexicons.ts';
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

export interface Scene<W = unknown> {
  name: string;
  world: W;
  adapter: Adapter;
  step(dt: number): void;
  cast(budget: number): Cast;
  probe: ConformanceProbe;
  /** Release engine resources (WASM memory), for worlds that hold any. */
  dispose?(): void;
}

const PLANE: Cast['normal'] = [0, 0, 1];

/** Goblins clustered in front of a wall; the caster stands to the left. */
export function rpgScene(): Scene<RpgWorld> {
  const world = new RpgWorld(24, 12, frostfire);
  const caster = world.addEntity('caster', 2, 6, 100);
  for (const [x, y] of [[10, 6], [10.6, 6.8], [10.6, 5.2]] as const) world.addEntity('goblin', x, y, 300, { x: 2, y: 6 });
  for (let y = 3; y <= 9; y++) world.addWall(13, y);
  return {
    name: 'rpg', world, adapter: new RpgAdapter(world), step: (dt) => world.step(dt),
    cast: (budget) => ({ origin: [3, 9, 0], forward: [1, 0, 0], normal: PLANE, budget, source: caster.id }),
    probe: { region: { center: [15, 9, 0], radius: 3, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[3, 9, 0], [30, 9, 0]], missSegment: [[3, 3, 0], [6, 3, 0]] },
  };
}

/** A brick tower on the ground plus a loose ball. */
export function rigidScene(): Scene<RigidWorld> {
  const world = new RigidWorld(30);
  for (let row = 0; row < 4; row++) for (let col = 0; col < 2; col++) world.addBody(12 + col * 0.5, 0.25 + row * 0.5, 0.25, 20);
  world.addBody(6, 0.3, 0.3, 5);
  return {
    name: 'rigid2d', world, adapter: new RigidAdapter(world), step: (dt) => world.step(dt),
    cast: (budget) => ({ origin: [2, 1, 0], forward: [1, 0, 0], normal: PLANE, budget }),
    probe: { region: { center: [12.25, 1, 0], radius: 2, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[2, 1, 0], [20, 1, 0]], missSegment: [[2, 8, 0], [5, 8, 0]] },
  };
}

/** Stone floor, a sand dune, a water pool and a stone wall. */
export function sandScene(): Scene<SandWorld> {
  const world = new SandWorld(80, 48);
  world.fill(0, 0, 79, 3, STONE);
  world.fill(20, 4, 34, 8, SAND);
  world.fill(38, 4, 39, 7, STONE);
  world.fill(50, 4, 51, 7, STONE);
  world.fill(40, 4, 49, 6, WATER);
  world.fill(56, 4, 60, 22, STONE);
  return {
    name: 'sand', world, adapter: new SandAdapter(world), step: (dt) => world.step(dt),
    cast: (budget) => ({ origin: [1, 3, 0], forward: [1, 0, 0], normal: PLANE, budget }),
    probe: { region: { center: [14.5, 3, 0], radius: 1.5, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[1, 3, 0], [19, 3, 0]], missSegment: [[1, 10, 0], [4, 10, 0]] },
  };
}

/** Point masses on a plane in 3D; z is up. */
export function kinematicScene(): Scene<KinematicWorld> {
  const world = new KinematicWorld();
  for (const [x, y] of [[12, 0], [12.6, 0.8], [12.6, -0.8], [13.2, 0]] as const) world.add([x, y, 0.3]);
  return {
    name: 'kinematic3d', world, adapter: new KinematicAdapter(world), step: (dt) => world.step(dt),
    cast: (budget) => ({ origin: [0, 0, 0.6], forward: [1, 0, 0], normal: [0, 0, 1], budget }),
    probe: { region: { center: [12.5, 0, 0.3], radius: 2, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[0, 0, 0.3], [20, 0, 0.3]], missSegment: [[0, 0, 5], [3, 0, 5]] },
  };
}

/** A wall of crates and a ball in a real third-party 3D physics engine (Rapier); z is up. */
export function rapierScene(): Scene<RapierWorld> {
  const world = new RapierWorld();
  for (const y of [-0.5, 0, 0.5]) for (const z of [0.25, 0.75, 1.25]) world.addBox([12, y, z], 0.25);
  world.addBall([7, 2, 0.3], 0.3);
  return {
    name: 'rapier3d', world, adapter: new RapierAdapter(world), step: (dt) => world.step(dt), dispose: () => world.dispose(),
    cast: (budget) => ({ origin: [0, 0, 0.75], forward: [1, 0, 0], normal: [0, 0, 1], budget }),
    probe: { region: { center: [12, 0, 0.75], radius: 2, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[0, 0, 0.75], [20, 0, 0.75]], missSegment: [[0, 0, 5], [3, 0, 5]] },
  };
}

/** A voxel sandbox grounded in the demo.voxel family: stone floor, a dirt mound, a wooden hut, a pool and three mobs. */
export function voxelScene(): Scene<VoxelWorld> {
  const world = new VoxelWorld(30, 12, 8);
  world.fill(0, 0, 0, 29, 11, 1, VOXEL_STONE);
  world.fill(10, 3, 2, 14, 8, 3, VOXEL_DIRT);
  world.fill(18, 4, 2, 21, 7, 4, VOXEL_WOOD);
  world.fill(19, 5, 2, 20, 6, 3, VOXEL_AIR);
  world.fill(5, 4, 2, 7, 7, 2, VOXEL_WATER);
  for (const p of [[12, 6, 4.5], [13, 5, 4.5], [16, 7, 2.5]] as const) world.addMob(p);
  return {
    name: 'voxel3d', world, adapter: new VoxelAdapter(world), step: (dt) => world.step(dt),
    cast: (budget) => ({ origin: [1, 6, 4.5], forward: [1, 0, 0], normal: [0, 0, 1], budget }),
    probe: { region: { center: [12, 6, 3], radius: 3, coneCos: -1, forward: [1, 0, 0] }, hitSegment: [[1, 6, 3], [25, 6, 3]], missSegment: [[1, 6, 7.5], [4, 6, 7.5]] },
  };
}

export const allScenes = (): Scene[] => [rpgScene(), rigidScene(), sandScene(), kinematicScene(), rapierScene(), voxelScene()];

/** Contact-free reference world grounding every energetic concept of a lexicon (for codec measurements). */
export function idealScene(reg: LexiconRegistry, lexicon = 'ogmr.physical'): Scene<null> {
  return {
    name: 'ideal', world: null, adapter: new IdealAdapter(reg, lexicon), step: () => {},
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
