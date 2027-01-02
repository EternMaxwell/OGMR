/**
 * Unified OGMR v1.0.0 8-World Scene & Session Registry (`worlds/scenes.ts`).
 *
 * Self-contained factory & execution harness covering all 8 simulation worlds across
 * the layered multi-lexicon registry (`ogmr.alchemy.v1`, `ogmr.social.v1`, `ogmr.occult.v1`):
 * - 6 Spatial Worlds (2D/3D, `ogmr.alchemy.v1`): `rpg`, `rigid2d`, `sand`, `kinematic3d`, `rapier3d`, `voxel3d`
 * - 2 Pure 0D Graph Worlds (`ogmr.social.v1`, `ogmr.occult.v1`): `social`, `occult`
 *
 * Each `Scene` manages live world physics, overlapping `Execution` runs backed by
 * the native OGMR runtime, interactive actions, spawning, scalar metrics, and unified
 * telemetry (`getView`, `getRipples`, `getEvents`, `getPulses`, `getWirePulses`, `getLedger`).
 */
import {
  Adapter,
  Context,
  Execution,
  ExecutionState,
  Graph,
  StepMode,
  type ExecutionHandle,
  type ValidationError,
} from '@ogmr/node';
import {
  ALCHEMY_LEXICON_ID,
  OCCULT_LEXICON_ID,
  SOCIAL_LEXICON_ID,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
} from '../presets/lexicon.ts';
import type { LexiconId } from '../presets/types.ts';
import {
  encodeLocus,
  makeOccultLocusData,
  makeSocialLocusData,
  makeSpatialLocusData,
  type OccultLocusData,
  type OccultScope,
  type SandboxLocus,
  type SocialLocusData,
  type SocialScope,
  type SpatialLocusData,
} from '../kits/locus.ts';
import { clamp } from '../kits/util.ts';
import { add, norm, rejectFrom, rotate, scale, type Vec3 } from '../kits/vec.ts';
import { createKinematicDriver } from './kinematic/adapter.ts';
import { KinematicWorld } from './kinematic/world.ts';
import {
  createOccultAdapter,
  createOccultSession,
  OccultSession,
} from './occult/adapter.ts';
import { OccultWorld } from './occult/world.ts';
import { createRapierDriver } from './rapier/adapter.ts';
import { RapierWorld } from './rapier/world.ts';
import { createRigidDriver } from './rigid2d/adapter.ts';
import { RigidWorld } from './rigid2d/world.ts';
import { createRpgDriver } from './rpg/adapter.ts';
import { RpgWorld, TILE } from './rpg/world.ts';
import { createSandDriver } from './sand/adapter.ts';
import {
  ACID as SAND_ACID,
  AMBIENT_TEMP as SAND_AMBIENT_TEMP,
  CELL,
  EMPTY as SAND_EMPTY,
  GUNPOWDER as SAND_GUNPOWDER,
  ICE as SAND_ICE,
  LAVA as SAND_LAVA,
  OIL as SAND_OIL,
  SAND,
  SandWorld,
  STONE,
  WATER,
  WOOD as SAND_WOOD,
} from './sand/world.ts';
import {
  createSocialAdapter,
  createSocialSession,
  SocialSession,
} from './social/adapter.ts';
import { SocialWorld } from './social/world.ts';
import {
  createSpatialAdapter,
  SpatialWorldSession,
  type ChannelPulse,
  type LedgerTotals,
  type LiveWorldView,
  type SandboxLexiconBundle,
  type SpatialWorldDriver,
  type ViewBeam,
  type ViewCarrier,
  type ViewEmitter,
  type ViewGate,
  type ViewJoin,
  type ViewModifier,
  type ViewTether,
  type ViewWave,
  type WorldEvent,
  type WorldRipple,
} from './spatial-adapter.ts';
import { createVoxelDriver } from './voxel/adapter.ts';
import {
  ACID as VOXEL_ACID,
  AIR as VOXEL_AIR,
  DIRT as VOXEL_DIRT,
  GUNPOWDER as VOXEL_GUNPOWDER,
  ICE as VOXEL_ICE,
  LAVA as VOXEL_LAVA,
  METAL as VOXEL_METAL,
  STONE as VOXEL_STONE,
  VoxelWorld,
  WATER as VOXEL_WATER,
  WOOD as VOXEL_WOOD,
} from './voxel/world.ts';

export type {
  ChannelPulse,
  CompiledLexicon,
  CompiledLexiconRegistry,
  LedgerTotals,
  LexiconId,
  LiveWorldView,
  SandboxLexiconBundle,
  ViewBeam,
  ViewCarrier,
  ViewEmitter,
  ViewGate,
  ViewJoin,
  ViewModifier,
  ViewTether,
  ViewWave,
  WorldEvent,
  WorldRipple,
};
export { SAND, STONE };

/* ========================================================================= */
/* 1. Self-Contained Scene & Metadata Contracts                              */
/* ========================================================================= */

export type DomainKind = 'spatial-2d' | 'spatial-3d' | 'graph-0d';

export type Aim = 'ahead' | 'open' | 'floor' | 'off-target';
export const AIMS: readonly Aim[] = ['ahead', 'open', 'floor', 'off-target'];

export type WorldName =
  | 'rpg'
  | 'rigid2d'
  | 'sand'
  | 'kinematic3d'
  | 'rapier3d'
  | 'voxel3d'
  | 'social'
  | 'occult';

export const WORLD_NAMES: readonly WorldName[] = [
  'rpg',
  'rigid2d',
  'sand',
  'kinematic3d',
  'rapier3d',
  'voxel3d',
  'social',
  'occult',
];

export interface CastPreset {
  readonly id: string;
  readonly label: string;
  readonly description?: string;
}

export interface InteractiveActionSpec {
  readonly id: string;
  readonly label: string;
  readonly description?: string;
}

export interface WorldMeta {
  readonly id: WorldName;
  readonly name: string;
  readonly domain: DomainKind;
  readonly lexiconId: LexiconId;
  readonly description: string;
  readonly presets: readonly CastPreset[];
  readonly actions: readonly InteractiveActionSpec[];
}

export interface LocusOverride {
  preset?: string;
  pos?: Vec3;
  origin?: Vec3;
  forward?: Vec3;
  yaw?: number;
  pitch?: number;
  actorId?: string;
  entityId?: string;
  scope?: SocialScope | OccultScope;
  targetActorId?: string;
  targetEntityId?: string;
  factionId?: string;
  groupId?: string;
  depth?: number;
  topic?: string;
  rite?: string;
}

export interface CastOptions {
  locus?: SandboxLocus;
  preset?: string;
  yaw?: number;
  pitch?: number;
  actorId?: string;
  stepMode?: StepMode;
  streamTicks?: number;
}

export interface SceneOptions {
  stage?: boolean;
  seed?: number;
  spatialAdapter?: Adapter<SpatialWorldSession>;
  socialAdapter?: Adapter<SocialSession>;
  occultAdapter?: Adapter<OccultSession>;
}

export interface WirePulse {
  readonly channelId: number;
  readonly runId: number;
  readonly kind: ChannelPulse['kind'];
  readonly measure: string;
  readonly concept: string | null;
  readonly amount: number;
  readonly at: number;
  readonly intensity: number;
}

export interface SceneLedgerTotals extends LedgerTotals {
  inflow: Record<string, number>;
  absorbed: Record<string, number>;
  unhandled: Record<string, number>;
  held: number;
  cancelled: number;
  cancelledByMeasure: Record<string, number>;
  dissipated: number;
  diagnostics: number;
  maxImbalance: number;
}

export type SceneSession = SpatialWorldSession | SocialSession | OccultSession;

export interface Scene<
  W = unknown,
  S extends SceneSession = SceneSession,
> {
  readonly name: WorldName;
  readonly domain: DomainKind;
  readonly lexiconId: LexiconId;
  readonly world: W;
  readonly session: S;
  readonly presets: readonly CastPreset[];
  readonly actions: readonly InteractiveActionSpec[];
  act(actionId: string, payload?: Record<string, unknown>): void;
  spawnAt(pos: Vec3): void;
  metrics(): Record<string, number>;
  dispose(): void;
  defaultLocus(presetOrOverride?: string | LocusOverride): SandboxLocus;
  validateGraph(graph: Graph): ValidationError | null;
  cast(graph: Graph, budget: number, opts?: CastOptions): { runId: number; execution: ExecutionHandle };
  step(dt: number): void;
  cancelAll(): void;
  getView(): LiveWorldView;
  getRipples(): WorldRipple[];
  getEvents(): WorldEvent[];
  getPulses(): ChannelPulse[];
  getWirePulses(): WirePulse[];
  getLedger(): SceneLedgerTotals;
  activeRunCount(): number;
}

/* ========================================================================= */
/* 2. Presets, Actions & World Metadata Catalog                              */
/* ========================================================================= */

const SPATIAL_PRESETS: readonly CastPreset[] = [
  { id: 'ahead', label: 'Ahead', description: 'Aim directly at primary targets' },
  { id: 'open', label: 'Open space', description: 'Aim into open space so projectiles fly full duration' },
  { id: 'floor', label: 'Floor / Wall', description: 'Aim at a nearby surface to test bounces & reflections' },
  { id: 'off-target', label: 'Off-target', description: 'Aim past targets so homing/seeking carriers must turn' },
];

const SOCIAL_PRESETS: readonly CastPreset[] = [
  { id: 'tavern', label: 'Tavern Keeper (Guild)', description: 'Start rumor/effect at the Harbour gossip hub' },
  { id: 'herald', label: 'Town Herald (Court)', description: 'Broadcast from the Court public crier' },
  { id: 'captain', label: 'Watch Captain (Watch)', description: 'Act from the City Watch command center' },
  { id: 'whisper', label: 'Whisper Broker (Shadow)', description: 'Leak covert threads from the underground' },
  { id: 'magistrate', label: 'Magistrate (Court)', description: 'Target high-influence Court leadership' },
];

const OCCULT_PRESETS: readonly CastPreset[] = [
  { id: 'chalice', label: 'Blood Chalice (Relic)', description: 'Channel through House Ashford bloodline relic' },
  { id: 'altar', label: 'Covenant Altar (Circle 1)', description: 'Invoke from the central covenant nexus' },
  { id: 'mirror', label: 'Mirror of Ash (Relic)', description: 'Divination & omen relay to Archivist and Bell Tower' },
  { id: 'matriarch', label: 'Lady Ashford (Bloodline)', description: 'Cast along direct bloodline ties to Heir & Portrait' },
  { id: 'archivist', label: 'Archivist (Keeper)', description: 'Cast from the Vesper keeper of seals' },
];

const RPG_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'spawn-goblin', label: 'Spawn Goblin', description: 'Add a goblin raiding toward the caster' },
  { id: 'add-puddle', label: 'Splash Puddle', description: 'Place a conductive water puddle mid-field' },
  { id: 'add-oil', label: 'Spill Oil Pool', description: 'Spread flammable oil mid-field for fire reactions' },
  { id: 'add-powder-keg', label: 'Drop Gunpowder', description: 'Lay a gunpowder patch for explosive chain detonation' },
  { id: 'heal-ally', label: 'Rally Ally', description: 'Spawn or injure a nearby ally to test healing' },
  { id: 'damage-caster', label: 'Strike Caster', description: 'Strike the caster to test shields, barriers & vitality sensors' },
];

const RIGID_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'add-tower', label: 'Add Crate Stack', description: 'Stack extra mixed-material crates at x=16' },
  { id: 'crack-crate', label: 'Crack Crate', description: 'Spawn a damaged crate near caster for cohesion repair' },
  { id: 'spawn-keg', label: 'Spawn Powder Keg', description: 'Drop an explosive powder keg beside the tower' },
  { id: 'spawn-ice', label: 'Spawn Ice Block', description: 'Place a slippery meltable ice block mid-field' },
  { id: 'spawn-oil-barrel', label: 'Spawn Oil Barrel', description: 'Place a flammable oil barrel near the stack' },
  { id: 'spawn-slime', label: 'Drop Slime Cube', description: 'Drop a high-restitution bouncy slime cube' },
];

const SAND_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'pour-water', label: 'Fill Basin', description: 'Pour extra water into the central pool' },
  { id: 'drop-dune', label: 'Drop Sand Dune', description: 'Pour granular sand onto the left terrace' },
  { id: 'pour-oil', label: 'Pour Oil Slick', description: 'Float flammable oil atop the water basin' },
  { id: 'pour-lava', label: 'Pour Lava', description: 'Pour molten lava to trigger stone quenching & ignition' },
  { id: 'pour-acid', label: 'Pour Acid', description: 'Pour corrosive acid onto the stone barrier wall' },
  { id: 'drop-gunpowder', label: 'Drop Gunpowder', description: 'Pile explosive gunpowder beside the basin' },
  { id: 'freeze-block', label: 'Freeze Ice Slab', description: 'Place a cold ice slab above the water pool' },
];

const KINEMATIC_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'add-cluster', label: 'Spawn Mass Cluster', description: 'Add 3 stone/metal/wood point masses mid-range' },
  { id: 'spawn-explosive', label: 'Spawn Explosive Orb', description: 'Place a thermally volatile explosive mass' },
  { id: 'spawn-ice', label: 'Spawn Ice Mass', description: 'Place a cryogenic meltable ice mass' },
  { id: 'spawn-metal', label: 'Spawn Metal Core', description: 'Place a conductive heavy metal sphere' },
];

const RAPIER_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'drop-crate', label: 'Drop Wood Crate', description: 'Drop a fresh wooden crate onto the target pile' },
  { id: 'spawn-explosive', label: 'Spawn Explosive Crate', description: 'Drop a detonatable explosive crate mid-range' },
  { id: 'spawn-ice', label: 'Spawn Ice Block', description: 'Drop a low-friction meltable ice block' },
  { id: 'drop-metal-ball', label: 'Drop Metal Sphere', description: 'Drop a conductive dense metal ball' },
];

const VOXEL_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'spawn-mob', label: 'Spawn Mob', description: 'Place another mob atop the dirt mound' },
  { id: 'rebuild-hut', label: 'Rebuild Hut', description: 'Restore the wooden voxel hut' },
  { id: 'pour-lava', label: 'Pour Lava', description: 'Pour flowing lava near the water pool & wood hut' },
  { id: 'pour-acid', label: 'Pour Acid', description: 'Pour corrosive acid atop the dirt mound' },
  { id: 'place-gunpowder', label: 'Place Gunpowder', description: 'Stack explosive gunpowder blocks beside the hut' },
  { id: 'place-ice', label: 'Freeze Pool', description: 'Freeze ice blocks across the water basin' },
];

const SOCIAL_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'toggle-censorship', label: 'Toggle Watch Censorship', description: 'Censor/uncensor Captain, Censor & Herald' },
  { id: 'spark-rumor', label: 'Spark Rumor Wave', description: 'Inject fresh rumors across Tavern, Broker & Herald' },
  { id: 'spark-scandal', label: 'Spark Tavern Scandal', description: 'Inject scandal and panic at the Tavern & Shadow hub' },
  { id: 'calm-square', label: 'Calm Public Square', description: 'Reduce fear citywide and rebuild trust' },
  { id: 'toggle-bridge', label: 'Sever/Restore Court Ties', description: 'Cut or restore Guild <-> Court bridge links' },
  { id: 'forge-pact', label: 'Toggle Guild-Court Pact', description: 'Toggle a reversible pact linking Guildmaster & Magistrate' },
  { id: 'polarize-city', label: 'Toggle Shadow Polarization', description: 'Toggle factional polarization around the Shadow bloc' },
  { id: 'recruit-informant', label: 'Recruit Informant', description: 'Add a new double-agent node linking Shadow, Guild & Watch' },
];

const OCCULT_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'toggle-wards', label: 'Raise/Lower Ward Seals', description: 'Toggle protective ward seals on Covenant Altar & Heir' },
  { id: 'raise-ward', label: 'Toggle Intercept Ward', description: 'Raise or lower real intercepting faith wards onto Altar & Heir' },
  { id: 'raise-veil', label: 'Toggle Divination Veil', description: 'Shroud or reveal Heir & Mirror of Ash from scrying' },
  { id: 'cast-curse', label: 'Inflict Bloodline Curse', description: 'Channel hex & dread into Lady Ashford & Young Heir' },
  { id: 'awaken-relics', label: 'Awaken Relics', description: 'Surge spirit, resonance & omens in all relics' },
  { id: 'purify-altar', label: 'Purify Inner Circles', description: 'Cleanse corruption & hex across Circles 1 & 2' },
  { id: 'toggle-bloodline', label: 'Sever/Bind Bloodline', description: 'Cut or restore Ashford bloodline ties to Heir' },
  { id: 'inscribe-sigil', label: 'Inscribe Bound Sigil', description: 'Bind a new sympathetic relic to the Altar' },
];

export const WORLD_META: readonly WorldMeta[] = [
  {
    id: 'rpg',
    name: 'RPG Skirmish (2D)',
    domain: 'spatial-2d',
    lexiconId: ALCHEMY_LEXICON_ID,
    description: 'Top-down 2D tactical alchemy skirmish with 10 ground surfaces, 4 wall materials, barriers, fields & tethers.',
    presets: SPATIAL_PRESETS,
    actions: RPG_ACTIONS,
  },
  {
    id: 'rigid2d',
    name: 'Rigid Tower (2D)',
    domain: 'spatial-2d',
    lexiconId: ALCHEMY_LEXICON_ID,
    description: 'Side-view 2D multi-material rigid-body physics with wood, stone, metal, ice, oil, powder kegs & tethers.',
    presets: SPATIAL_PRESETS,
    actions: RIGID_ACTIONS,
  },
  {
    id: 'sand',
    name: 'Falling Sand (2D)',
    domain: 'spatial-2d',
    lexiconId: ALCHEMY_LEXICON_ID,
    description: '2D 16-material falling-sand alchemy automaton with thermal/electrical fields, phase changes & detonations.',
    presets: SPATIAL_PRESETS,
    actions: SAND_ACTIONS,
  },
  {
    id: 'kinematic3d',
    name: 'Kinematic Masses (3D)',
    domain: 'spatial-3d',
    lexiconId: ALCHEMY_LEXICON_ID,
    description: '3D multi-material point-mass mechanics with thermodynamics, force fields, barriers & spring tethers.',
    presets: SPATIAL_PRESETS,
    actions: KINEMATIC_ACTIONS,
  },
  {
    id: 'rapier3d',
    name: 'Rapier Engine (3D)',
    domain: 'spatial-3d',
    lexiconId: ALCHEMY_LEXICON_ID,
    description: '3D Rapier WASM rigid-body arena with shattering crates, explosive/ice materials, 3D fields & barriers.',
    presets: SPATIAL_PRESETS,
    actions: RAPIER_ACTIONS,
  },
  {
    id: 'voxel3d',
    name: 'Voxel Sandbox (3D)',
    domain: 'spatial-3d',
    lexiconId: ALCHEMY_LEXICON_ID,
    description: '3D 12-material voxel alchemy world with lava, acid, ice, gunpowder, slime, mobs, fields & tethers.',
    presets: SPATIAL_PRESETS,
    actions: VOXEL_ACTIONS,
  },
  {
    id: 'social',
    name: 'Harbour Intrigue (0D)',
    domain: 'graph-0d',
    lexiconId: SOCIAL_LEXICON_ID,
    description: '0D Harbour City civic graph of 12 actors across 4 factions, 12 social measures, pacts & institutions.',
    presets: SOCIAL_PRESETS,
    actions: SOCIAL_ACTIONS,
  },
  {
    id: 'occult',
    name: 'Sympathetic Sanctum (0D)',
    domain: 'graph-0d',
    lexiconId: OCCULT_LEXICON_ID,
    description: '0D Sympathetic Sanctum with 4 tie layers (bloodline/covenant/resonance/curse), wards, veils & summons.',
    presets: OCCULT_PRESETS,
    actions: OCCULT_ACTIONS,
  },
];

export function worldMeta(name: string): WorldMeta | undefined {
  return WORLD_META.find((m) => m.id === name);
}

/* ========================================================================= */
/* 3. Lexicon Resolution, Spatial Aiming & Exact Conservation Accounting     */
/* ========================================================================= */

const PLANE: Vec3 = [0, 0, 1];
const RPG_TURNS: Record<Aim, { yaw?: number }> = {
  ahead: {},
  open: {},
  floor: { yaw: -0.26 },
  'off-target': { yaw: 0.35 },
};
const SIDE_TURNS: Record<Aim, { pitch?: number }> = {
  ahead: {},
  open: { pitch: 0.3 },
  floor: { pitch: -0.35 },
  'off-target': { pitch: 0.25 },
};
const TURNS_3D: Record<Aim, { yaw?: number; pitch?: number }> = {
  ahead: {},
  open: { pitch: 0.22 },
  floor: { pitch: -0.2 },
  'off-target': { yaw: 0.35 },
};
const VOXEL_TURNS: Record<Aim, { yaw?: number; pitch?: number }> = {
  ahead: {},
  open: { yaw: 0.2 },
  floor: { pitch: -0.3 },
  'off-target': { yaw: 0.4 },
};

const SOCIAL_SCOPE_SET: ReadonlySet<string> = new Set<SocialScope>([
  'actor',
  'neighbors',
  'faction',
  'rivals',
  'city',
  'edge',
]);

const OCCULT_SCOPE_SET: ReadonlySet<string> = new Set<OccultScope>([
  'entity',
  'bloodline',
  'covenant',
  'sanctum',
  'relic',
  'pair',
]);

function isLexiconRegistry(
  value: CompiledLexiconRegistry | CompiledLexicon,
): value is CompiledLexiconRegistry {
  return 'byId' in value && typeof value.byId === 'object' && value.byId !== null;
}

function resolveLexiconForWorld(
  registryOrLex: CompiledLexiconRegistry | CompiledLexicon,
  lexiconId: LexiconId,
): CompiledLexicon {
  if (isLexiconRegistry(registryOrLex)) {
    return registryOrLex.byId[lexiconId];
  }
  return registryOrLex;
}

const asAim = (preset?: string): Aim =>
  AIMS.includes(preset as Aim) ? (preset as Aim) : 'ahead';

function parseLocusArg(arg?: string | LocusOverride): { preset?: string; override?: LocusOverride } {
  if (typeof arg === 'string') return { preset: arg };
  if (arg && typeof arg === 'object') return { preset: arg.preset, override: arg };
  return {};
}

function aimedSpatialLocus(
  origin: Vec3,
  forward: Vec3,
  normal: Vec3,
  dims: 2 | 3,
  turn: { yaw?: number; pitch?: number } | undefined,
  up: Vec3,
  override?: LocusOverride,
  sourceId?: string,
): SpatialLocusData {
  const rawOrigin = override?.pos ?? override?.origin;
  const o: Vec3 =
    rawOrigin && rawOrigin.length === 3
      ? [Number(rawOrigin[0]), Number(rawOrigin[1]), Number(rawOrigin[2])]
      : [origin[0], origin[1], origin[2]];
  let f: Vec3 =
    override?.forward && override.forward.length === 3
      ? norm([Number(override.forward[0]), Number(override.forward[1]), Number(override.forward[2])])
      : norm(forward);

  const n = norm(normal, PLANE);
  const yaw = (turn?.yaw ?? 0) + (typeof override?.yaw === 'number' ? override.yaw : 0);
  const pitch = (turn?.pitch ?? 0) + (typeof override?.pitch === 'number' ? override.pitch : 0);

  if (yaw) f = rotate(f, n, yaw);
  if (pitch) {
    const upProj = norm(rejectFrom(up, f));
    f = norm(add(scale(f, Math.cos(pitch)), scale(upProj, Math.sin(pitch))));
  }
  if (dims === 2) {
    f = norm(rejectFrom(f, n), [1, 0, 0]);
  }
  return makeSpatialLocusData(o, f, n, {
    ...(sourceId !== undefined ? { sourceId } : {}),
  });
}

interface CompSum {
  sum: number;
  comp: number;
}

const ZERO_COMP: Readonly<CompSum> = Object.freeze({ sum: 0, comp: 0 });

interface RunLedgerProvider {
  getRunResidual(runId: number): number;
  getRunExcess(runId: number): number;
  getRunCancelled?(runId: number): number;
  getCancelledByMeasure?(): Record<string, number>;
  getCompTotals(): {
    inflow: CompSum;
    absorbed: CompSum;
    unhandled: CompSum;
    cancelled?: CompSum;
  };
}

interface RawLedgerSnapshot extends LedgerTotals {
  held?: number;
  cancelled?: number;
  cancelledByMeasure?: Record<string, number>;
  maxImbalance?: number;
}

interface ActiveExecution<S> {
  readonly runId: number;
  readonly execution: Execution<S>;
}

const MAX_RETIRED_RUNS = 256;
const WIRE_PULSE_TTL = 0.65;

class WirePulseTracker {
  private readonly entries = new Map<string, WirePulse>();

  record(pulses: readonly ChannelPulse[], now: number): void {
    for (const p of pulses) {
      const key = `${p.runId}:${p.channelId}:${p.kind}`;
      this.entries.set(key, {
        channelId: p.channelId,
        runId: p.runId,
        kind: p.kind,
        measure: p.measure,
        concept: p.concept,
        amount: p.amount,
        at: now,
        intensity: 1,
      });
    }
    this.prune(now);
  }

  prune(now: number): void {
    for (const [k, v] of [...this.entries.entries()]) {
      if (now - v.at > WIRE_PULSE_TTL) this.entries.delete(k);
    }
  }

  snapshot(now: number): WirePulse[] {
    const out: WirePulse[] = [];
    for (const v of this.entries.values()) {
      const age = Math.max(0, now - v.at);
      if (age <= WIRE_PULSE_TTL) {
        out.push({ ...v, intensity: clamp(1 - age / WIRE_PULSE_TTL, 0, 1) });
      }
    }
    return out;
  }

  clear(): void {
    this.entries.clear();
  }
}

function makeCompSum(): CompSum {
  return { sum: 0, comp: 0 };
}

function compAdd(acc: CompSum, x: number): void {
  if (x === 0) return;
  const t = acc.sum + x;
  if (Math.abs(acc.sum) >= Math.abs(x)) {
    acc.comp += (acc.sum - t) + x;
  } else {
    acc.comp += (x - t) + acc.sum;
  }
  acc.sum = t;
}

function compValue(acc: Readonly<CompSum>): number {
  return acc.sum + acc.comp;
}

function compSumExact(values: readonly number[]): number {
  const sorted = values.filter((v) => v !== 0).sort((x, y) => Math.abs(y) - Math.abs(x));
  const acc: CompSum = { sum: 0, comp: 0 };
  for (let i = 0; i < sorted.length; i++) {
    compAdd(acc, sorted[i]!);
  }
  return acc.sum + acc.comp;
}

function compMerge(a: Readonly<CompSum>, b: Readonly<CompSum>): CompSum {
  const sorted = [a.sum, a.comp, b.sum, b.comp]
    .filter((v) => v !== 0)
    .sort((x, y) => Math.abs(y) - Math.abs(x));
  const acc: CompSum = { sum: 0, comp: 0 };
  for (let i = 0; i < sorted.length; i++) {
    compAdd(acc, sorted[i]!);
  }
  return acc;
}

function compDiff4(
  a: Readonly<CompSum>,
  b: Readonly<CompSum>,
  c: Readonly<CompSum>,
  d: Readonly<CompSum>,
): number {
  return compSumExact([a.sum, a.comp, -b.sum, -b.comp, -c.sum, -c.comp, -d.sum, -d.comp]);
}

function assertNotDisposed(disposed: boolean): void {
  if (disposed) {
    throw new Error('Cannot operate on a disposed scene');
  }
}

function totalCancelledComp(
  provider: RunLedgerProvider,
  fallbackCancelled: Readonly<CompSum>,
): CompSum {
  const coreCancelled = provider.getCompTotals().cancelled;
  if (!coreCancelled) {
    return { sum: fallbackCancelled.sum, comp: fallbackCancelled.comp };
  }
  return compMerge(coreCancelled, fallbackCancelled);
}

function computeGlobalExcess(
  provider: RunLedgerProvider,
  fallbackCancelled: Readonly<CompSum>,
): number {
  const totals = provider.getCompTotals();
  const totalCancelled = totalCancelledComp(provider, fallbackCancelled);
  return Math.max(
    0,
    -compDiff4(totals.inflow, totals.absorbed, totals.unhandled, totalCancelled),
  );
}

function buildSceneLedger<S>(
  raw: RawLedgerSnapshot,
  provider: RunLedgerProvider,
  activeRuns: readonly ActiveExecution<S>[],
  fallbackCancelled: Readonly<CompSum>,
  prevMaxImbalance: number,
): SceneLedgerTotals {
  const inflow = { ...raw.inflow };
  const absorbed = { ...raw.absorbed };
  const unhandled = { ...raw.unhandled };
  const totals = provider.getCompTotals();
  const totalCancelled = totalCancelledComp(provider, fallbackCancelled);
  const totalResidual = compDiff4(
    totals.inflow,
    totals.absorbed,
    totals.unhandled,
    totalCancelled,
  );
  const globalExcess = totalResidual < 0 ? -totalResidual : 0;

  let perRunMaxExcess = 0;
  let held = 0;
  if (activeRuns.length > 0) {
    const heldAcc = makeCompSum();
    for (const entry of activeRuns) {
      const rHeld = provider.getRunResidual(entry.runId);
      if (rHeld > 0) compAdd(heldAcc, rHeld);
      const rExc = provider.getRunExcess(entry.runId);
      if (rExc > perRunMaxExcess) perRunMaxExcess = rExc;
    }
    held = Math.min(Math.max(0, compValue(heldAcc)), Math.max(0, totalResidual));
  }

  const dissipated = Math.max(0, totalResidual - held);
  const maxImbalance = Math.max(
    prevMaxImbalance,
    raw.maxImbalance ?? 0,
    perRunMaxExcess,
    globalExcess,
  );
  const cancelledByMeasure = provider.getCancelledByMeasure
    ? provider.getCancelledByMeasure()
    : { ...(raw.cancelledByMeasure ?? {}) };
  return {
    inflow,
    absorbed,
    unhandled,
    held,
    cancelled: compValue(totalCancelled),
    cancelledByMeasure,
    dissipated,
    diagnostics: raw.diagnostics,
    maxImbalance,
  };
}

/* ========================================================================= */
/* 4. Domain Scene Builders (Spatial 2D/3D, Social 0D, Occult 0D)            */
/* ========================================================================= */

function buildSpatialScene<W>(config: {
  name: WorldName;
  domain: 'spatial-2d' | 'spatial-3d';
  world: W;
  driver: SpatialWorldDriver;
  lexicon: CompiledLexicon;
  adapter: Adapter<SpatialWorldSession>;
  ownsAdapter: boolean;
  actions: readonly InteractiveActionSpec[];
  act: (actionId: string, payload?: Record<string, unknown>) => void;
  spawnAt: (pos: Vec3) => void;
  metrics: () => Record<string, number>;
  defaultLocus: (presetOrOverride?: string | LocusOverride) => SpatialLocusData;
  onDispose?: () => void;
}): Scene<W, SpatialWorldSession> {
  const session = new SpatialWorldSession(config.driver, config.lexicon);
  const initLocus = config.defaultLocus();
  session.setCasterPos(initLocus.pos);
  const activeRuns: ActiveExecution<SpatialWorldSession>[] = [];
  const cancellingRuns = new Set<ActiveExecution<SpatialWorldSession>>();
  const retiredRuns: Execution<SpatialWorldSession>[] = [];
  const fallbackCancelled: CompSum = makeCompSum();
  const wirePulses = new WirePulseTracker();
  let maxImbalance = 0;
  let nextRunId = 1;
  let disposed = false;

  const bookFallbackCancel = (runId: number, cancelThrew: boolean): void => {
    const coreDrained = session.getRunCancelled(runId);
    if (cancelThrew || coreDrained === 0) {
      const rHeld = session.getRunResidual(runId);
      if (rHeld > 0) compAdd(fallbackCancelled, rHeld);
    }
  };

  const removeActiveRun = (target: ActiveExecution<SpatialWorldSession>): void => {
    const idx = activeRuns.indexOf(target);
    if (idx >= 0) activeRuns.splice(idx, 1);
  };

  const retireExecution = (ex: Execution<SpatialWorldSession>): void => {
    retiredRuns.push(ex);
    if (retiredRuns.length > MAX_RETIRED_RUNS) {
      const oldest = retiredRuns.shift();
      oldest?.release();
    }
  };

  const reconcileNonActiveRuns = (): void => {
    const snapshot = activeRuns.slice();
    for (const entry of snapshot) {
      if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
      const st = entry.execution.getState();
      if (st !== ExecutionState.ACTIVE) {
        removeActiveRun(entry);
        if (st === ExecutionState.CANCELLED) {
          bookFallbackCancel(entry.runId, false);
        }
        const rExc = session.getRunExcess(entry.runId);
        if (rExc > maxImbalance) maxImbalance = rExc;
        session.unregisterRun(entry.runId);
        retireExecution(entry.execution);
      }
    }
  };

  const cancelAll = (): void => {
    let hasErr = false;
    let firstErr: unknown;
    const captureErr = (err: unknown): void => {
      if (!hasErr) {
        hasErr = true;
        firstErr = err;
      }
    };
    const snapshot = activeRuns.slice();
    for (const entry of snapshot) {
      if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
      let preState: ExecutionState = ExecutionState.ACTIVE;
      try {
        preState = entry.execution.getState();
      } catch (err) {
        captureErr(err);
      }
      if (preState !== ExecutionState.ACTIVE) {
        removeActiveRun(entry);
        if (preState === ExecutionState.CANCELLED) {
          bookFallbackCancel(entry.runId, false);
        }
        const rExc = session.getRunExcess(entry.runId);
        if (rExc > maxImbalance) maxImbalance = rExc;
        try {
          session.unregisterRun(entry.runId);
        } catch (err) {
          captureErr(err);
        }
        try {
          retireExecution(entry.execution);
        } catch (err) {
          captureErr(err);
        }
        continue;
      }

      cancellingRuns.add(entry);
      let cancelThrew = false;
      try {
        session.activeRunId = entry.runId;
        entry.execution.cancel(session);
      } catch (err) {
        cancelThrew = true;
        captureErr(err);
      } finally {
        cancellingRuns.delete(entry);
      }

      let postState: ExecutionState = ExecutionState.ACTIVE;
      try {
        postState = entry.execution.getState();
      } catch (err) {
        captureErr(err);
      }
      if (postState === ExecutionState.ACTIVE) {
        // Cancel was rejected (e.g. REENTRANT_CALL): keep execution live and untouched.
        continue;
      }

      removeActiveRun(entry);
      if (postState === ExecutionState.CANCELLED) {
        bookFallbackCancel(entry.runId, cancelThrew);
      }
      const rExc = session.getRunExcess(entry.runId);
      if (rExc > maxImbalance) maxImbalance = rExc;
      try {
        session.unregisterRun(entry.runId);
      } catch (err) {
        captureErr(err);
      }
      try {
        retireExecution(entry.execution);
      } catch (err) {
        captureErr(err);
      }
    }
    if (activeRuns.length === 0) {
      wirePulses.clear();
    }
    try {
      session.refreshView();
    } catch (err) {
      captureErr(err);
    }
    if (hasErr) throw firstErr;
  };

  return {
    name: config.name,
    domain: config.domain,
    lexiconId: ALCHEMY_LEXICON_ID,
    world: config.world,
    session,
    presets: SPATIAL_PRESETS,
    actions: config.actions,
    act(actionId: string, payload?: Record<string, unknown>): void {
      assertNotDisposed(disposed);
      config.act(actionId, payload);
    },
    spawnAt(pos: Vec3): void {
      assertNotDisposed(disposed);
      config.spawnAt(pos);
    },
    metrics: config.metrics,
    defaultLocus: config.defaultLocus,
    validateGraph(graph: Graph): ValidationError | null {
      assertNotDisposed(disposed);
      return config.adapter.validateGraph(graph);
    },
    cast(graph: Graph, budget: number, opts: CastOptions = {}) {
      assertNotDisposed(disposed);
      const runId = nextRunId++;
      const rawLocus: SandboxLocus =
        opts.locus ??
        config.defaultLocus({
          preset: opts.preset,
          yaw: opts.yaw,
          pitch: opts.pitch,
          actorId: opts.actorId,
        });
      const spatialLocus = rawLocus.kind === 'spatial' ? rawLocus : config.defaultLocus();
      const streamTicks = Math.max(1, Math.round(opts.streamTicks ?? 1));
      session.registerRun(runId, budget, spatialLocus, streamTicks);
      let execution: Execution<SpatialWorldSession>;
      try {
        execution = new Execution<SpatialWorldSession>(graph, config.adapter, {
          initialLocus: encodeLocus(spatialLocus),
          sourceTag: BigInt(runId),
          stepMode: opts.stepMode ?? StepMode.FIXED,
        });
      } catch (err) {
        session.unregisterRun(runId);
        throw err;
      }
      activeRuns.push({ runId, execution });
      return { runId, execution };
    },
    step(dt: number): void {
      assertNotDisposed(disposed);
      session.clearPulses();
      // Advance visual clock and prune expired overlays from prior ticks without decaying world state yet.
      session.stepVisuals(dt);
      const snapshot = activeRuns.slice();
      for (const entry of snapshot) {
        if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
        const preState = entry.execution.getState();
        if (preState === ExecutionState.ACTIVE) {
          session.activeRunId = entry.runId;
          entry.execution.step(dt, session);
        }
        if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
        const postState = entry.execution.getState();
        if (postState !== ExecutionState.ACTIVE) {
          removeActiveRun(entry);
          if (postState === ExecutionState.CANCELLED) {
            bookFallbackCancel(entry.runId, false);
          }
          const rExc = session.getRunExcess(entry.runId);
          if (rExc > maxImbalance) maxImbalance = rExc;
          session.unregisterRun(entry.runId);
          retireExecution(entry.execution);
        }
      }
      // Step world physics AFTER OGMR executions so tick-1 sensors observe exact initial
      // staged thresholds and newly applied forces/fields/barriers act in the same step.
      if (dt > 0 && Number.isFinite(dt)) {
        session.driver.step(dt);
      }
      session.syncBrokenBarriers();
      wirePulses.record(session.getPulses(), session.time);
      const excess = computeGlobalExcess(session, fallbackCancelled);
      if (excess > maxImbalance) maxImbalance = excess;
      session.refreshView();
    },
    cancelAll,
    getView: () => session.view,
    getRipples: () => session.getRipples(),
    getEvents: () => session.getEvents(),
    getPulses: () => session.getPulses(),
    getWirePulses: () => wirePulses.snapshot(session.time),
    getLedger: () => {
      reconcileNonActiveRuns();
      const ledger = buildSceneLedger(
        session.getLedger(),
        session,
        activeRuns,
        fallbackCancelled,
        maxImbalance,
      );
      maxImbalance = ledger.maxImbalance;
      return ledger;
    },
    activeRunCount: () => {
      reconcileNonActiveRuns();
      return activeRuns.length;
    },
    dispose(): void {
      if (disposed) return;
      disposed = true;
      let hasErr = false;
      let firstErr: unknown;
      const captureErr = (err: unknown): void => {
        if (!hasErr) {
          hasErr = true;
          firstErr = err;
        }
      };
      try {
        cancelAll();
      } catch (err) {
        captureErr(err);
      }
      const toRelease = retiredRuns.splice(0, retiredRuns.length);
      for (const ex of toRelease) {
        try {
          ex.release();
        } catch (err) {
          captureErr(err);
        }
      }
      if (config.ownsAdapter) {
        try {
          config.adapter.release();
        } catch (err) {
          captureErr(err);
        }
      }
      if (config.onDispose) {
        try {
          config.onDispose();
        } catch (err) {
          captureErr(err);
        }
      }
      if (hasErr) throw firstErr;
    },
  };
}

function buildSocialScene(
  ctx: Context,
  lexicon: CompiledLexicon,
  opts: SceneOptions,
): Scene<SocialWorld, SocialSession> {
  const world = new SocialWorld(Boolean(opts.stage));
  const session = createSocialSession(world, lexicon);
  const ownsAdapter = !opts.socialAdapter;
  const adapter = opts.socialAdapter ?? createSocialAdapter(ctx, lexicon);
  const activeRuns: ActiveExecution<SocialSession>[] = [];
  const cancellingRuns = new Set<ActiveExecution<SocialSession>>();
  const retiredRuns: Execution<SocialSession>[] = [];
  const wirePulses = new WirePulseTracker();
  let maxImbalance = 0;
  let nextRunId = 1;
  let disposed = false;

  const removeActiveRun = (target: ActiveExecution<SocialSession>): void => {
    const idx = activeRuns.indexOf(target);
    if (idx >= 0) activeRuns.splice(idx, 1);
  };

  const retireExecution = (ex: Execution<SocialSession>): void => {
    retiredRuns.push(ex);
    if (retiredRuns.length > MAX_RETIRED_RUNS) {
      const oldest = retiredRuns.shift();
      oldest?.release();
    }
  };

  const defaultLocus = (presetOrOverride?: string | LocusOverride): SocialLocusData => {
    const { preset, override } = parseLocusArg(presetOrOverride);
    const requested = override?.actorId ?? override?.entityId ?? preset;
    const actorId = requested && world.actor(requested) ? requested : 'tavern';
    const scope: SocialScope =
      override?.scope && SOCIAL_SCOPE_SET.has(override.scope)
        ? (override.scope as SocialScope)
        : 'actor';
    const topic = typeof override?.topic === 'string' ? override.topic : 'harbour-whisper';
    return makeSocialLocusData(actorId, {
      scope,
      fromActor: actorId,
      topic,
      ...(override?.targetActorId !== undefined ? { targetActorId: override.targetActorId } : {}),
      ...(override?.factionId !== undefined ? { factionId: override.factionId } : {}),
      ...(override?.depth !== undefined ? { depth: override.depth } : {}),
    });
  };

  const reconcileNonActiveRuns = (): void => {
    const snapshot = activeRuns.slice();
    for (const entry of snapshot) {
      if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
      const st = entry.execution.getState();
      if (st !== ExecutionState.ACTIVE) {
        removeActiveRun(entry);
        const isCancelled = st === ExecutionState.CANCELLED;
        const rExc = session.getRunExcess(entry.runId);
        if (rExc > maxImbalance) maxImbalance = rExc;
        session.unregisterRun(entry.runId, isCancelled);
        retireExecution(entry.execution);
      }
    }
  };

  const cancelAll = (): void => {
    let hasErr = false;
    let firstErr: unknown;
    const captureErr = (err: unknown): void => {
      if (!hasErr) {
        hasErr = true;
        firstErr = err;
      }
    };
    const snapshot = activeRuns.slice();
    for (const entry of snapshot) {
      if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
      let preState: ExecutionState = ExecutionState.ACTIVE;
      try {
        preState = entry.execution.getState();
      } catch (err) {
        captureErr(err);
      }
      if (preState !== ExecutionState.ACTIVE) {
        removeActiveRun(entry);
        const isCancelled = preState === ExecutionState.CANCELLED;
        const rExc = session.getRunExcess(entry.runId);
        if (rExc > maxImbalance) maxImbalance = rExc;
        try {
          session.unregisterRun(entry.runId, isCancelled);
        } catch (err) {
          captureErr(err);
        }
        try {
          retireExecution(entry.execution);
        } catch (err) {
          captureErr(err);
        }
        continue;
      }

      cancellingRuns.add(entry);
      let cancelThrew = false;
      try {
        session.activeRunId = entry.runId;
        entry.execution.cancel(session);
      } catch (err) {
        cancelThrew = true;
        captureErr(err);
      } finally {
        cancellingRuns.delete(entry);
      }

      let postState: ExecutionState = ExecutionState.ACTIVE;
      try {
        postState = entry.execution.getState();
      } catch (err) {
        captureErr(err);
      }
      if (postState === ExecutionState.ACTIVE) {
        continue;
      }

      removeActiveRun(entry);
      const isCancelled = postState === ExecutionState.CANCELLED;
      const rExc = session.getRunExcess(entry.runId);
      if (rExc > maxImbalance) maxImbalance = rExc;
      try {
        session.unregisterRun(entry.runId, isCancelled, cancelThrew);
      } catch (err) {
        captureErr(err);
      }
      try {
        retireExecution(entry.execution);
      } catch (err) {
        captureErr(err);
      }
    }
    if (activeRuns.length === 0) {
      wirePulses.clear();
    }
    if (hasErr) throw firstErr;
  };

  return {
    name: 'social',
    domain: 'graph-0d',
    lexiconId: SOCIAL_LEXICON_ID,
    world,
    session,
    presets: SOCIAL_PRESETS,
    actions: SOCIAL_ACTIONS,
    act(actionId: string): void {
      assertNotDisposed(disposed);
      if (actionId === 'toggle-censorship') world.toggleCensorship();
      else if (actionId === 'spark-rumor') world.express(['tavern', 'broker', 'herald'], 'rumor', 45);
      else if (actionId === 'spark-scandal') world.sparkScandal();
      else if (actionId === 'calm-square') world.calmSquare();
      else if (actionId === 'toggle-bridge') world.toggleGuildCourtBridge();
      else if (actionId === 'forge-pact') {
        if (world.institutions.has(-2)) world.removeInstitution(-2);
        else world.setInstitution(-2, 'forge_pact', { fromId: 'guildmaster', toId: 'magistrate', strength: 0.8 });
      } else if (actionId === 'polarize-city') {
        if (world.institutions.has(-3)) world.removeInstitution(-3);
        else world.setInstitution(-3, 'polarize', { faction: 'shadow', strength: 0.75 });
      } else if (actionId === 'recruit-informant') {
        world.recruitInformant();
      }
    },
    spawnAt(_pos: Vec3): void {
      assertNotDisposed(disposed);
      world.recruitInformant();
    },
    metrics(): Record<string, number> {
      const m = world.metrics();
      return {
        ...m,
        silencedActors: m.censoredActors ?? world.actorList().filter((a) => world.silenceOf(a) > 0.1).length,
      };
    },
    defaultLocus,
    validateGraph(graph: Graph): ValidationError | null {
      assertNotDisposed(disposed);
      return adapter.validateGraph(graph);
    },
    cast(graph: Graph, budget: number, castOpts: CastOptions = {}) {
      assertNotDisposed(disposed);
      const runId = nextRunId++;
      const locus: SandboxLocus =
        castOpts.locus ??
        defaultLocus({ preset: castOpts.preset, actorId: castOpts.actorId });
      const initialSocial = locus.kind === 'social' ? locus : defaultLocus();
      const streamTicks = Math.max(1, Math.round(castOpts.streamTicks ?? 1));
      session.registerRun(runId, budget, initialSocial, streamTicks);
      let execution: Execution<SocialSession>;
      try {
        execution = new Execution<SocialSession>(graph, adapter, {
          initialLocus: encodeLocus(initialSocial),
          sourceTag: BigInt(runId),
          stepMode: castOpts.stepMode ?? StepMode.FIXED,
        });
      } catch (err) {
        session.unregisterRun(runId, false);
        throw err;
      }
      activeRuns.push({ runId, execution });
      return { runId, execution };
    },
    step(dt: number): void {
      assertNotDisposed(disposed);
      session.drainPulses();
      session.stepVisuals(dt);
      const snapshot = activeRuns.slice();
      for (const entry of snapshot) {
        if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
        const preState = entry.execution.getState();
        if (preState === ExecutionState.ACTIVE) {
          session.activeRunId = entry.runId;
          entry.execution.step(dt, session);
        }
        if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
        const postState = entry.execution.getState();
        if (postState !== ExecutionState.ACTIVE) {
          removeActiveRun(entry);
          const isCancelled = postState === ExecutionState.CANCELLED;
          const rExc = session.getRunExcess(entry.runId);
          if (rExc > maxImbalance) maxImbalance = rExc;
          session.unregisterRun(entry.runId, isCancelled);
          retireExecution(entry.execution);
        }
      }
      // Step world decay AFTER OGMR executions so tick-1 social sensors see exact staged thresholds.
      world.step(dt);
      wirePulses.record(session.getPulses(), session.time);
      const excess = computeGlobalExcess(session, ZERO_COMP);
      if (excess > maxImbalance) maxImbalance = excess;
    },
    cancelAll,
    getView: () => session.getView(),
    getRipples: () => session.getRipples(),
    getEvents: () => session.getEvents(),
    getPulses: () => session.getPulses(),
    getWirePulses: () => wirePulses.snapshot(session.time),
    getLedger: () => {
      reconcileNonActiveRuns();
      const ledger = buildSceneLedger(
        session.getLedger(),
        session,
        activeRuns,
        ZERO_COMP,
        maxImbalance,
      );
      maxImbalance = ledger.maxImbalance;
      return ledger;
    },
    activeRunCount: () => {
      reconcileNonActiveRuns();
      return activeRuns.length;
    },
    dispose(): void {
      if (disposed) return;
      disposed = true;
      let hasErr = false;
      let firstErr: unknown;
      const captureErr = (err: unknown): void => {
        if (!hasErr) {
          hasErr = true;
          firstErr = err;
        }
      };
      try {
        cancelAll();
      } catch (err) {
        captureErr(err);
      }
      const toRelease = retiredRuns.splice(0, retiredRuns.length);
      for (const ex of toRelease) {
        try {
          ex.release();
        } catch (err) {
          captureErr(err);
        }
      }
      if (ownsAdapter) {
        try {
          adapter.release();
        } catch (err) {
          captureErr(err);
        }
      }
      if (hasErr) throw firstErr;
    },
  };
}

function buildOccultScene(
  ctx: Context,
  lexicon: CompiledLexicon,
  opts: SceneOptions,
): Scene<OccultWorld, OccultSession> {
  const world = new OccultWorld(Boolean(opts.stage));
  const session = createOccultSession(world, lexicon);
  const ownsAdapter = !opts.occultAdapter;
  const adapter = opts.occultAdapter ?? createOccultAdapter(ctx, lexicon);
  const activeRuns: ActiveExecution<OccultSession>[] = [];
  const cancellingRuns = new Set<ActiveExecution<OccultSession>>();
  const retiredRuns: Execution<OccultSession>[] = [];
  const wirePulses = new WirePulseTracker();
  let maxImbalance = 0;
  let nextRunId = 1;
  let disposed = false;

  const removeActiveRun = (target: ActiveExecution<OccultSession>): void => {
    const idx = activeRuns.indexOf(target);
    if (idx >= 0) activeRuns.splice(idx, 1);
  };

  const retireExecution = (ex: Execution<OccultSession>): void => {
    retiredRuns.push(ex);
    if (retiredRuns.length > MAX_RETIRED_RUNS) {
      const oldest = retiredRuns.shift();
      oldest?.release();
    }
  };

  const defaultLocus = (presetOrOverride?: string | LocusOverride): OccultLocusData => {
    const { preset, override } = parseLocusArg(presetOrOverride);
    const requested = override?.entityId ?? override?.actorId ?? preset;
    const entityId = requested && world.entity(requested) ? requested : 'chalice';
    const scope: OccultScope =
      override?.scope && OCCULT_SCOPE_SET.has(override.scope)
        ? (override.scope as OccultScope)
        : 'entity';
    const rite = typeof override?.rite === 'string' ? override.rite : 'invocation';
    return makeOccultLocusData(entityId, {
      scope,
      fromEntity: entityId,
      rite,
      ...(override?.targetEntityId !== undefined ? { targetEntityId: override.targetEntityId } : {}),
      ...(override?.groupId !== undefined ? { groupId: override.groupId } : {}),
    });
  };

  const reconcileNonActiveRuns = (): void => {
    const snapshot = activeRuns.slice();
    for (const entry of snapshot) {
      if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
      const st = entry.execution.getState();
      if (st !== ExecutionState.ACTIVE) {
        removeActiveRun(entry);
        const isCancelled = st === ExecutionState.CANCELLED;
        const rExc = session.getRunExcess(entry.runId);
        if (rExc > maxImbalance) maxImbalance = rExc;
        session.unregisterRun(entry.runId, isCancelled);
        retireExecution(entry.execution);
      }
    }
  };

  const cancelAll = (): void => {
    let hasErr = false;
    let firstErr: unknown;
    const captureErr = (err: unknown): void => {
      if (!hasErr) {
        hasErr = true;
        firstErr = err;
      }
    };
    const snapshot = activeRuns.slice();
    for (const entry of snapshot) {
      if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
      let preState: ExecutionState = ExecutionState.ACTIVE;
      try {
        preState = entry.execution.getState();
      } catch (err) {
        captureErr(err);
      }
      if (preState !== ExecutionState.ACTIVE) {
        removeActiveRun(entry);
        const isCancelled = preState === ExecutionState.CANCELLED;
        const rExc = session.getRunExcess(entry.runId);
        if (rExc > maxImbalance) maxImbalance = rExc;
        try {
          session.unregisterRun(entry.runId, isCancelled);
        } catch (err) {
          captureErr(err);
        }
        try {
          retireExecution(entry.execution);
        } catch (err) {
          captureErr(err);
        }
        continue;
      }

      cancellingRuns.add(entry);
      let cancelThrew = false;
      try {
        session.activeRunId = entry.runId;
        entry.execution.cancel(session);
      } catch (err) {
        cancelThrew = true;
        captureErr(err);
      } finally {
        cancellingRuns.delete(entry);
      }

      let postState: ExecutionState = ExecutionState.ACTIVE;
      try {
        postState = entry.execution.getState();
      } catch (err) {
        captureErr(err);
      }
      if (postState === ExecutionState.ACTIVE) {
        continue;
      }

      removeActiveRun(entry);
      const isCancelled = postState === ExecutionState.CANCELLED;
      const rExc = session.getRunExcess(entry.runId);
      if (rExc > maxImbalance) maxImbalance = rExc;
      try {
        session.unregisterRun(entry.runId, isCancelled, cancelThrew);
      } catch (err) {
        captureErr(err);
      }
      try {
        retireExecution(entry.execution);
      } catch (err) {
        captureErr(err);
      }
    }
    if (activeRuns.length === 0) {
      wirePulses.clear();
    }
    if (hasErr) throw firstErr;
  };

  return {
    name: 'occult',
    domain: 'graph-0d',
    lexiconId: OCCULT_LEXICON_ID,
    world,
    session,
    presets: OCCULT_PRESETS,
    actions: OCCULT_ACTIONS,
    act(actionId: string): void {
      assertNotDisposed(disposed);
      if (actionId === 'toggle-wards') world.toggleWards();
      else if (actionId === 'raise-ward') {
        if (world.wards.has(-10) || world.wards.has(-11)) {
          world.removeWard(-10);
          world.removeWard(-11);
        } else {
          world.setWard(-10, 'altar', 60, 'faith');
          world.setWard(-11, 'heir', 50, 'faith');
        }
      } else if (actionId === 'raise-veil') {
        if (world.veils.has(-12) || world.veils.has(-13)) {
          world.removeVeil(-12);
          world.removeVeil(-13);
        } else {
          world.setVeil(-12, 'heir', 45);
          world.setVeil(-13, 'mirror', 40);
        }
      } else if (actionId === 'cast-curse') {
        world.channel(['matriarch', 'heir'], 'hex', 35);
        world.channel(['matriarch', 'heir'], 'dread', 25);
      } else if (actionId === 'awaken-relics') world.awakenRelics();
      else if (actionId === 'purify-altar') world.purifyAltar();
      else if (actionId === 'toggle-bloodline') world.toggleBloodline();
      else if (actionId === 'inscribe-sigil') world.inscribeSigil();
    },
    spawnAt(_pos: Vec3): void {
      assertNotDisposed(disposed);
      world.inscribeSigil();
    },
    metrics(): Record<string, number> {
      return world.metrics();
    },
    defaultLocus,
    validateGraph(graph: Graph): ValidationError | null {
      assertNotDisposed(disposed);
      return adapter.validateGraph(graph);
    },
    cast(graph: Graph, budget: number, castOpts: CastOptions = {}) {
      assertNotDisposed(disposed);
      const runId = nextRunId++;
      const locus: SandboxLocus =
        castOpts.locus ??
        defaultLocus({ preset: castOpts.preset, actorId: castOpts.actorId });
      const initialOccult = locus.kind === 'occult' ? locus : defaultLocus();
      const streamTicks = Math.max(1, Math.round(castOpts.streamTicks ?? 1));
      session.registerRun(runId, budget, initialOccult, streamTicks);
      let execution: Execution<OccultSession>;
      try {
        execution = new Execution<OccultSession>(graph, adapter, {
          initialLocus: encodeLocus(initialOccult),
          sourceTag: BigInt(runId),
          stepMode: castOpts.stepMode ?? StepMode.FIXED,
        });
      } catch (err) {
        session.unregisterRun(runId, false);
        throw err;
      }
      activeRuns.push({ runId, execution });
      return { runId, execution };
    },
    step(dt: number): void {
      assertNotDisposed(disposed);
      session.drainPulses();
      session.stepVisuals(dt);
      const snapshot = activeRuns.slice();
      for (const entry of snapshot) {
        if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
        const preState = entry.execution.getState();
        if (preState === ExecutionState.ACTIVE) {
          session.activeRunId = entry.runId;
          entry.execution.step(dt, session);
        }
        if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
        const postState = entry.execution.getState();
        if (postState !== ExecutionState.ACTIVE) {
          removeActiveRun(entry);
          const isCancelled = postState === ExecutionState.CANCELLED;
          const rExc = session.getRunExcess(entry.runId);
          if (rExc > maxImbalance) maxImbalance = rExc;
          session.unregisterRun(entry.runId, isCancelled);
          retireExecution(entry.execution);
        }
      }
      // Step world decay AFTER OGMR executions so tick-1 occult divination sees exact staged thresholds.
      world.step(dt);
      session.pollBrokenWards();
      wirePulses.record(session.getPulses(), session.time);
      const excess = computeGlobalExcess(session, ZERO_COMP);
      if (excess > maxImbalance) maxImbalance = excess;
    },
    cancelAll,
    getView: () => session.getView(),
    getRipples: () => session.getRipples(),
    getEvents: () => session.getEvents(),
    getPulses: () => session.getPulses(),
    getWirePulses: () => wirePulses.snapshot(session.time),
    getLedger: () => {
      reconcileNonActiveRuns();
      const ledger = buildSceneLedger(
        session.getLedger(),
        session,
        activeRuns,
        ZERO_COMP,
        maxImbalance,
      );
      maxImbalance = ledger.maxImbalance;
      return ledger;
    },
    activeRunCount: () => {
      reconcileNonActiveRuns();
      return activeRuns.length;
    },
    dispose(): void {
      if (disposed) return;
      disposed = true;
      let hasErr = false;
      let firstErr: unknown;
      const captureErr = (err: unknown): void => {
        if (!hasErr) {
          hasErr = true;
          firstErr = err;
        }
      };
      try {
        cancelAll();
      } catch (err) {
        captureErr(err);
      }
      const toRelease = retiredRuns.splice(0, retiredRuns.length);
      for (const ex of toRelease) {
        try {
          ex.release();
        } catch (err) {
          captureErr(err);
        }
      }
      if (ownsAdapter) {
        try {
          adapter.release();
        } catch (err) {
          captureErr(err);
        }
      }
      if (hasErr) throw firstErr;
    },
  };
}

/* ========================================================================= */
/* 5. Unified 8-World `createScene` Factory                                  */
/* ========================================================================= */

/**
 * Instantiates any of the 8 OGMR v1.0.0 simulation worlds (`rpg`, `rigid2d`,
 * `sand`, `kinematic3d`, `rapier3d`, `voxel3d`, `social`, `occult`) as a ready-to-play
 * `Scene` backed by the native OGMR runtime.
 *
 * Accepts either the canonical `(ctx, registry, worldName, opts?)` signature or the
 * `(worldName, ctx, registry, opts?)` ordering, and accepts either a full
 * `CompiledLexiconRegistry` or a single `CompiledLexicon`.
 */
export function createScene(
  ctx: Context,
  registry: CompiledLexiconRegistry | CompiledLexicon,
  worldName: WorldName | string,
  opts?: SceneOptions,
): Scene;
export function createScene(
  worldName: WorldName | string,
  ctx: Context,
  registry: CompiledLexiconRegistry | CompiledLexicon,
  opts?: SceneOptions,
): Scene;
export function createScene(
  arg0: Context | WorldName | string,
  arg1: CompiledLexiconRegistry | CompiledLexicon | Context,
  arg2: WorldName | string | CompiledLexiconRegistry | CompiledLexicon,
  opts: SceneOptions = {},
): Scene {
  let ctx: Context;
  let registryOrLex: CompiledLexiconRegistry | CompiledLexicon;
  let worldName: WorldName | string;

  if (typeof arg0 === 'string') {
    worldName = arg0;
    ctx = arg1 as Context;
    registryOrLex = arg2 as CompiledLexiconRegistry | CompiledLexicon;
  } else {
    ctx = arg0;
    registryOrLex = arg1 as CompiledLexiconRegistry | CompiledLexicon;
    worldName = arg2 as WorldName | string;
  }

  const seed = opts.seed ?? 1;

  if (worldName === 'social') {
    const socialLex = resolveLexiconForWorld(registryOrLex, SOCIAL_LEXICON_ID);
    return buildSocialScene(ctx, socialLex, opts);
  }
  if (worldName === 'occult') {
    const occultLex = resolveLexiconForWorld(registryOrLex, OCCULT_LEXICON_ID);
    return buildOccultScene(ctx, occultLex, opts);
  }

  const spatialLex = resolveLexiconForWorld(registryOrLex, ALCHEMY_LEXICON_ID);
  const ownsAdapter = !opts.spatialAdapter;
  const spatialAdapter = opts.spatialAdapter ?? createSpatialAdapter(ctx, spatialLex);

  try {
    switch (worldName) {
      case 'rpg': {
        const world = opts.stage ? new RpgWorld(36, 16) : new RpgWorld(36, 12);
        if (opts.stage) {
          const stageable = world as { buildStage?: () => unknown };
          if (typeof stageable.buildStage === 'function') {
            stageable.buildStage();
          } else {
            world.addEntity('caster', 2, 6, 100, null, { team: 'player' });
            world.addEntity('ally', 2.5, 9.0, 100, null, { team: 'ally' }).hp = 45;
            world.addWater(8, 6);
            world.addOilPool(9.5, 4.5, 1.1);
            world.addEntity('goblin', 8.5, 6, 300, { x: 2, y: 6 }, { team: 'enemy' }).wet = 25;
            for (const [x, y] of [[10, 6], [10.6, 6.8], [10.6, 5.2]] as const) {
              world.addEntity('goblin', x, y, 300, { x: 2, y: 6 }, { team: 'enemy' });
            }
            for (let y = 3; y <= 9; y++) {
              const mat = y === 5 ? 'wood' : y === 7 ? 'metal' : 'stone';
              world.buildWall(13, y, mat);
            }
          }
        } else {
          world.addEntity('caster', 2, 6, 100, null, { team: 'player' });
          for (const [x, y] of [[10, 6], [10.6, 6.8], [10.6, 5.2]] as const) {
            world.addEntity('goblin', x, y, 300, { x: 2, y: 6 }, { team: 'enemy' });
          }
          for (let y = 3; y <= 9; y++) {
            const mat = y === 5 ? 'wood' : y === 7 ? 'metal' : 'stone';
            world.buildWall(13, y, mat);
          }
        }
        const caster = world.caster ?? world.addEntity('caster', 2, 6, 100, null, { team: 'player' });

        const baseOrigin: Vec3 = opts.stage
          ? [(caster.x + 0.6) * TILE, caster.y * TILE, 0]
          : [(caster.x + 0.5) * TILE, caster.y * TILE, 0];
        const openOrigin: Vec3 = [1.5 * TILE, 1.5 * TILE, 0];
        return buildSpatialScene({
          name: 'rpg',
          domain: 'spatial-2d',
          world,
          driver: createRpgDriver(world),
          lexicon: spatialLex,
          adapter: spatialAdapter,
          ownsAdapter,
          actions: RPG_ACTIONS,
          act(actionId, payload) {
            if (actionId === 'spawn-goblin') {
              const x =
                typeof payload?.x === 'number' ? payload.x : 9 + (world.entities.length % 4) * 0.8;
              const y =
                typeof payload?.y === 'number' ? payload.y : 4.5 + (world.entities.length % 5) * 0.9;
              world.spawnGoblin(x, y, 250);
            } else if (actionId === 'add-puddle') {
              world.addPuddle(7, 6, 1.5);
            } else if (actionId === 'add-oil') {
              world.addOilPool(8, 6, 1.8);
            } else if (actionId === 'add-powder-keg') {
              world.addPowderKeg(9.5, 6);
            } else if (actionId === 'heal-ally') {
              const ally =
                world.allies.find((e) => e.hp > 0) ??
                world.addEntity('ally', 3, 7.5, 100, null, { team: 'ally' });
              ally.hp = Math.min(ally.hp, 40);
            } else if (actionId === 'damage-caster') {
              world.damageCaster(25);
            }
          },
          spawnAt(pos) {
            const tx = clamp(pos[0] / TILE, 1, world.w - 2);
            const ty = clamp(pos[1] / TILE, 1, world.h - 2);
            world.addEntity('goblin', tx, ty, 250, { x: caster.x, y: caster.y }, { team: 'enemy' });
          },
          metrics() {
            const m = world.metrics();
            return {
              ...m,
              totalBurn: m.totalBurning ?? 0,
              totalFrost: m.totalFrozen ?? 0,
              totalFear: world.entities.reduce((s, e) => s + e.fear, 0),
            };
          },
          defaultLocus(presetOrOverride) {
            const { preset, override } = parseLocusArg(presetOrOverride);
            const aim = asAim(preset);
            return aimedSpatialLocus(
              aim === 'open' ? openOrigin : baseOrigin,
              [1, 0, 0],
              PLANE,
              2,
              RPG_TURNS[aim],
              [0, 1, 0],
              override,
              String(caster.id),
            );
          },
        });
      }

      case 'rigid2d': {
        const world = new RigidWorld(30, 16);
        if (opts.stage) {
          const stageable = world as { buildStage?: () => unknown };
          if (typeof stageable.buildStage === 'function') {
            stageable.buildStage();
          } else {
            const rowMats = ['stone', 'wood', 'wood', 'metal'] as const;
            for (let row = 0; row < 4; row++) {
              for (let col = 0; col < 2; col++) {
                world.addBody(12 + col * 0.5, 0.25 + row * 0.5, 0.25, 20, { mat: rowMats[row]! });
              }
            }
            world.addBody(5.5, 0.36, 0.36, 10, { mat: 'wood' }).integrity *= 0.45;
            world.spawnPowderKeg(10.5, 0.34);
            world.spawnIceBlock(8.5, 0.36);
          }
        } else {
          const rowMats = ['stone', 'wood', 'wood', 'metal'] as const;
          for (let row = 0; row < 4; row++) {
            for (let col = 0; col < 2; col++) {
              world.addBody(12 + col * 0.5, 0.25 + row * 0.5, 0.25, 20, { mat: rowMats[row]! });
            }
          }
          world.addBody(6, 0.3, 0.3, 5, { mat: 'wood' });
        }

        const rigidOrigin: Vec3 = opts.stage ? [4, 3, 0] : [2, 1, 0];
        return buildSpatialScene({
          name: 'rigid2d',
          domain: 'spatial-2d',
          world,
          driver: createRigidDriver(world),
          lexicon: spatialLex,
          adapter: spatialAdapter,
          ownsAdapter,
          actions: RIGID_ACTIONS,
          act(actionId) {
            if (actionId === 'add-tower') {
              const mats = ['stone', 'wood', 'metal'] as const;
              for (let row = 0; row < 3; row++) {
                world.addBody(16, 0.45 + row * 0.9, 0.45, 22, { mat: mats[row]! });
              }
            } else if (actionId === 'crack-crate') {
              world.addBody(5.2, 0.36, 0.36, 10, { mat: 'wood' }).integrity *= 0.35;
            } else if (actionId === 'spawn-keg') {
              world.spawnPowderKeg(10.5, 0.4);
            } else if (actionId === 'spawn-ice') {
              world.spawnIceBlock(9.2, 0.42);
            } else if (actionId === 'spawn-oil-barrel') {
              world.spawnBody(11.4, 0.4, 0.38, 'oil_barrel');
            } else if (actionId === 'spawn-slime') {
              world.spawnBody(8.2, 2.2, 0.4, 'slime_cube');
            }
          },
          spawnAt(pos) {
            world.addBody(clamp(pos[0], 0.5, world.width - 0.5), Math.max(0.35, pos[1]), 0.36, 18, {
              mat: 'wood',
            });
          },
          metrics() {
            return world.metrics();
          },
          defaultLocus(presetOrOverride) {
            const { preset, override } = parseLocusArg(presetOrOverride);
            return aimedSpatialLocus(
              rigidOrigin,
              [1, 0, 0],
              PLANE,
              2,
              SIDE_TURNS[asAim(preset)],
              [0, 1, 0],
              override,
            );
          },
        });
      }

      case 'sand': {
        const world = opts.stage ? new SandWorld(120, 64, seed) : new SandWorld(80, 48, seed);
        if (opts.stage) {
          const stageable = world as { buildStage?: () => unknown };
          if (typeof stageable.buildStage === 'function') {
            stageable.buildStage();
          } else {
            world.fill(0, 0, world.w - 1, 3, STONE);
            world.fill(20, 4, 34, 8, SAND);
            world.fill(38, 4, 39, 7, STONE);
            world.fill(50, 4, 51, 7, STONE);
            world.fill(40, 4, 49, 6, WATER);
            world.fill(56, 4, 60, 22, STONE);
            world.fill(41, 7, 45, 7, SAND_OIL);
            world.fill(24, 9, 30, 10, SAND_WOOD);
            world.fill(32, 9, 35, 11, SAND_GUNPOWDER);
          }
        } else {
          world.fill(0, 0, 79, 3, STONE);
          world.fill(20, 4, 34, 8, SAND);
          world.fill(38, 4, 39, 7, STONE);
          world.fill(50, 4, 51, 7, STONE);
          world.fill(40, 4, 49, 6, WATER);
          world.fill(56, 4, 60, 22, STONE);
        }

        const isLargeStage = Boolean(opts.stage) && world.w >= 116;
        const sandOrigin: Vec3 = opts.stage ? [4, 9, 0] : [1, 3, 0];
        const sandForward: Vec3 = opts.stage ? norm([1, -0.3, 0]) : [1, 0, 0];
        return buildSpatialScene({
          name: 'sand',
          domain: 'spatial-2d',
          world,
          driver: createSandDriver(world),
          lexicon: spatialLex,
          adapter: spatialAdapter,
          ownsAdapter,
          actions: SAND_ACTIONS,
          act(actionId) {
            const fillEmpty = (x0: number, y0: number, x1: number, y1: number, mat: number): void => {
              const lx = Math.max(0, Math.min(x0, x1));
              const hx = Math.min(world.w - 1, Math.max(x0, x1));
              const ly = Math.max(0, Math.min(y0, y1));
              const hy = Math.min(world.h - 1, Math.max(y0, y1));
              for (let y = ly; y <= hy; y++) {
                for (let x = lx; x <= hx; x++) {
                  if (world.get(x, y) === SAND_EMPTY) {
                    world.set(x, y, mat);
                  }
                }
              }
            };
            if (isLargeStage) {
              if (actionId === 'pour-water') world.fill(27, 30, 41, 36, WATER);
              else if (actionId === 'drop-dune') world.fill(50, 18, 60, 25, SAND);
              else if (actionId === 'pour-oil') fillEmpty(61, 10, 73, 15, SAND_OIL);
              else if (actionId === 'pour-lava') world.fill(92, 18, 106, 23, SAND_LAVA);
              else if (actionId === 'pour-acid') world.fill(43, 32, 47, 37, SAND_ACID);
              else if (actionId === 'drop-gunpowder') world.fill(75, 25, 83, 29, SAND_GUNPOWDER);
              else if (actionId === 'freeze-block') world.fill(26, 26, 42, 30, SAND_ICE);
            } else {
              if (actionId === 'pour-water') world.fill(40, 7, 49, 10, WATER);
              else if (actionId === 'drop-dune') world.fill(18, 12, 30, 18, SAND);
              else if (actionId === 'pour-oil') fillEmpty(40, 11, 48, 13, SAND_OIL);
              else if (actionId === 'pour-lava') world.fill(26, 16, 33, 19, SAND_LAVA);
              else if (actionId === 'pour-acid') world.fill(54, 24, 61, 27, SAND_ACID);
              else if (actionId === 'drop-gunpowder') world.fill(28, 14, 36, 17, SAND_GUNPOWDER);
              else if (actionId === 'freeze-block') world.fill(40, 8, 49, 11, SAND_ICE);
            }
          },
          spawnAt(pos) {
            const cx = clamp(Math.round(pos[0] / CELL), 2, world.w - 3);
            const cy = clamp(Math.round(pos[1] / CELL), 4, world.h - 3);
            world.fill(cx - 2, cy - 2, cx + 2, cy + 2, SAND);
          },
          metrics() {
            const m = world.metrics();
            let totalHeat = 0;
            for (let i = 0; i < world.temp.length; i++) {
              totalHeat += Math.max(0, world.temp[i]! - SAND_AMBIENT_TEMP);
            }
            return { ...m, totalHeat };
          },
          defaultLocus(presetOrOverride) {
            const { preset, override } = parseLocusArg(presetOrOverride);
            return aimedSpatialLocus(
              sandOrigin,
              sandForward,
              PLANE,
              2,
              SIDE_TURNS[asAim(preset)],
              [0, 1, 0],
              override,
            );
          },
        });
      }

      case 'kinematic3d': {
        const world = new KinematicWorld(Boolean(opts.stage));
        if (!opts.stage) {
          world.gravityAt = () => 1;
          const specs = [
            { pos: [12, 0, 0.3] as Vec3, mat: 'stone' as const },
            { pos: [12.6, 0.8, 0.3] as Vec3, mat: 'metal' as const },
            { pos: [12.6, -0.8, 0.3] as Vec3, mat: 'wood' as const },
            { pos: [13.2, 0, 0.3] as Vec3, mat: 'ice' as const },
          ];
          for (const s of specs) {
            world.add(s.pos, { mat: s.mat, r: 0.3 });
          }
        }

        const kinOrigin: Vec3 = opts.stage ? [2, 0, 4.0] : [0, 0, 0.6];
        const kinForward: Vec3 = [1, 0, 0];
        const kinTurns: Record<Aim, { yaw?: number; pitch?: number }> = opts.stage
          ? { ahead: {}, open: { pitch: 0.25 }, floor: { pitch: -0.42 }, 'off-target': { yaw: 0.32 } }
          : TURNS_3D;
        return buildSpatialScene({
          name: 'kinematic3d',
          domain: 'spatial-3d',
          world,
          driver: createKinematicDriver(world),
          lexicon: spatialLex,
          adapter: spatialAdapter,
          ownsAdapter,
          actions: KINEMATIC_ACTIONS,
          act(actionId) {
            const zSpawn = opts.stage ? 4.0 : 0.38;
            if (actionId === 'add-cluster') {
              world.add([8, -1.2, zSpawn], { mat: 'stone', r: 0.34 });
              world.add([8.5, 0, zSpawn + 0.4], { mat: 'metal', r: 0.34 });
              world.add([8, 1.2, zSpawn - 0.3], { mat: 'wood', r: 0.34 });
            } else if (actionId === 'spawn-explosive') {
              world.add([9.2, 0, zSpawn], { mat: 'explosive', r: 0.36 });
            } else if (actionId === 'spawn-ice') {
              world.add([9.0, 1.2, zSpawn + 0.3], { mat: 'ice', r: 0.36 });
            } else if (actionId === 'spawn-metal') {
              world.add([10.0, -1.2, zSpawn - 0.2], { mat: 'metal', r: 0.38 });
            }
          },
          spawnAt(pos) {
            world.add([pos[0], pos[1], Math.max(0.35, pos[2])], { mat: 'stone', r: 0.34 });
          },
          metrics() {
            return world.metrics();
          },
          defaultLocus(presetOrOverride) {
            const { preset, override } = parseLocusArg(presetOrOverride);
            return aimedSpatialLocus(
              kinOrigin,
              kinForward,
              [0, 0, 1],
              3,
              kinTurns[asAim(preset)],
              [0, 0, 1],
              override,
            );
          },
        });
      }

      case 'rapier3d': {
        const world = new RapierWorld(Boolean(opts.stage));
        if (opts.stage) {
          // Nearby damaged crate offset off the center firing line for cohesion repair testing
          world.addBox([4.5, 1.8, 0.28], 0.28, 600, [0, 0, 0], 'wood').integrity *= 0.4;
        } else {
          for (const y of [-0.5, 0, 0.5]) {
            world.addBox([12, y, 0.25], 0.25, 1800, [0, 0, 0], 'stone');
            world.addBox([12, y, 0.75], 0.25, 600, [0, 0, 0], 'wood');
            world.addBox([12, y, 1.25], 0.25, 900, [0, 0, 0], y === 0 ? 'ice' : 'wood');
          }
          world.addBall([7, 2, 0.3], 0.3, 900, 'metal');
        }

        const rapierOrigin: Vec3 = opts.stage ? [2, 0, 2.5] : [0, 0, 0.75];
        const rapierForward: Vec3 = opts.stage ? norm([11.15 - 2, 0, 1.2 - 2.5]) : [1, 0, 0];
        return buildSpatialScene({
          name: 'rapier3d',
          domain: 'spatial-3d',
          world,
          driver: createRapierDriver(world),
          lexicon: spatialLex,
          adapter: spatialAdapter,
          ownsAdapter,
          actions: RAPIER_ACTIONS,
          act(actionId) {
            if (actionId === 'drop-crate') {
              world.addBox([11.15, 0, 3.0], 0.28, 600, [0, 0, 0], 'wood');
            } else if (actionId === 'spawn-explosive') {
              world.addBox([9.6, 0, 1.5], 0.28, 550, [0, 0, 0], 'explosive');
            } else if (actionId === 'spawn-ice') {
              world.addBox([9.8, 0.8, 2.2], 0.28, 900, [0, 0, 0], 'ice');
            } else if (actionId === 'drop-metal-ball') {
              world.addBall([11.15, 0, 3.4], 0.36, 2600, 'metal');
            }
          },
          spawnAt(pos) {
            world.addBox([pos[0], pos[1], Math.max(0.35, pos[2])], 0.28, 600, [0, 0, 0], 'wood');
          },
          metrics() {
            return world.metrics();
          },
          defaultLocus(presetOrOverride) {
            const { preset, override } = parseLocusArg(presetOrOverride);
            return aimedSpatialLocus(
              rapierOrigin,
              rapierForward,
              [0, 0, 1],
              3,
              TURNS_3D[asAim(preset)],
              [0, 0, 1],
              override,
            );
          },
          onDispose: () => world.dispose(),
        });
      }

      case 'voxel3d': {
        const world = new VoxelWorld(30, 12, 8, Boolean(opts.stage));
        if (opts.stage) {
          // Injured scout near caster for heal/cohesion testing without obstructing the gate corridor
          world.addMob([2.8, 8.2, 2.5], 200, 60, 'scout').hp = 80;
        } else {
          world.fill(0, 0, 0, 29, 11, 1, VOXEL_STONE);
          world.fill(10, 3, 2, 14, 8, 3, VOXEL_DIRT);
          world.fill(18, 4, 2, 21, 7, 4, VOXEL_WOOD);
          world.fill(19, 5, 2, 20, 6, 3, VOXEL_AIR);
          world.fill(5, 4, 2, 7, 7, 2, VOXEL_WATER);
          for (const p of [[12, 6, 4.5], [13, 5, 4.5], [16, 7, 2.5]] as const) {
            world.addMob(p);
          }
        }

        const voxelOrigin: Vec3 = opts.stage ? [2, 6, 3.0] : [1, 6, 4.5];
        const voxelForward: Vec3 = opts.stage ? norm([15.5 - 2, 5.5 - 6, 2.4 - 3.0]) : [1, 0, 0];
        return buildSpatialScene({
          name: 'voxel3d',
          domain: 'spatial-3d',
          world,
          driver: createVoxelDriver(world),
          lexicon: spatialLex,
          adapter: spatialAdapter,
          ownsAdapter,
          actions: VOXEL_ACTIONS,
          act(actionId) {
            const fillAir = (
              x0: number,
              y0: number,
              z0: number,
              x1: number,
              y1: number,
              z1: number,
              mat: number,
            ): void => {
              const lx = Math.max(0, Math.min(x0, x1));
              const hx = Math.min(world.nx - 1, Math.max(x0, x1));
              const ly = Math.max(0, Math.min(y0, y1));
              const hy = Math.min(world.ny - 1, Math.max(y0, y1));
              const lz = Math.max(0, Math.min(z0, z1));
              const hz = Math.min(world.nz - 1, Math.max(z0, z1));
              for (let z = lz; z <= hz; z++) {
                for (let y = ly; y <= hy; y++) {
                  for (let x = lx; x <= hx; x++) {
                    if (world.at(x, y, z) === VOXEL_AIR) {
                      world.setCell(x, y, z, mat);
                    }
                  }
                }
              }
            };
            if (actionId === 'spawn-mob') {
              world.addMob([10.5, 5.5, 2.5]);
            } else if (actionId === 'rebuild-hut') {
              if (opts.stage) {
                // Restore only the wooden gatehouse jambs, overhead lintel, and aqueduct wooden sluice
                // without wiping mobs (including the staged scout), fields, or other terrain edits.
                world.fill(8, 4, 2, 9, 4, 4, VOXEL_WOOD);
                world.fill(8, 7, 2, 9, 7, 4, VOXEL_WOOD);
                world.fill(8, 5, 4, 9, 6, 4, VOXEL_WOOD);
                world.fill(18, 5, 6, 18, 6, 6, VOXEL_WOOD);
              } else {
                world.fill(18, 4, 2, 21, 7, 4, VOXEL_WOOD);
                world.fill(19, 5, 2, 20, 6, 3, VOXEL_AIR);
              }
            } else if (actionId === 'pour-lava') {
              if (opts.stage) {
                // Pour molten lava into air directly above the aqueduct channel rather than overwriting water.
                fillAir(14, 5, 7, 16, 6, 7, VOXEL_LAVA);
              } else {
                fillAir(14, 5, 6, 16, 6, 6, VOXEL_LAVA);
              }
            } else if (actionId === 'pour-acid') {
              world.fill(8, 4, 5, 9, 7, 5, VOXEL_ACID);
            } else if (actionId === 'place-gunpowder') {
              world.fill(14, 5, 2, 16, 6, 3, VOXEL_GUNPOWDER);
            } else if (actionId === 'place-ice') {
              world.fill(13, 5, 6, 16, 6, 6, VOXEL_ICE);
            }
          },
          spawnAt(pos) {
            world.addMob([
              clamp(pos[0], 1, world.nx - 2),
              clamp(pos[1], 1, world.ny - 2),
              clamp(Math.max(2.5, pos[2]), 1, world.nz - 1),
            ]);
          },
          metrics() {
            return world.metrics();
          },
          defaultLocus(presetOrOverride) {
            const { preset, override } = parseLocusArg(presetOrOverride);
            return aimedSpatialLocus(
              voxelOrigin,
              voxelForward,
              [0, 0, 1],
              3,
              VOXEL_TURNS[asAim(preset)],
              [0, 0, 1],
              override,
            );
          },
        });
      }

      default: {
        throw new RangeError(`Unknown OGMR scene world: '${worldName}'`);
      }
    }
  } catch (err) {
    if (ownsAdapter) {
      try {
        spatialAdapter.release();
      } catch {
        // Preserve original construction error
      }
    }
    throw err;
  }
}
