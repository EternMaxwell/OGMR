/**
 * Unified OGMR v1.0.0 8-World Scene & Session Registry (`worlds/scenes.ts`).
 *
 * Self-contained factory & execution harness covering all 8 simulation worlds:
 * - 6 Spatial Worlds (2D/3D): `rpg`, `rigid2d`, `sand`, `kinematic3d`, `rapier3d`, `voxel3d`
 * - 2 Pure 0D Graph Worlds: `social`, `occult`
 *
 * Each `Scene` manages live world physics, overlapping `Execution` runs backed by
 * native `ogmr.dll`, interactive actions, spawning, scalar metrics, and unified
 * telemetry (`getView`, `getRipples`, `getEvents`, `getPulses`, `getLedger`).
 */
import {
  Adapter,
  Context,
  Execution,
  ExecutionState,
  Graph,
  StepMode,
  type ExecutionHandle,
} from '../../../bindings/node/src/index.ts';
import type { SandboxLexicon } from '../presets/lexicon.ts';
import {
  encodeLocus,
  type OccultLocusData,
  type SandboxLocus,
  type SocialLocusData,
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
  type ChannelPulse,
  type LedgerTotals,
  type LiveWorldView,
  type WorldEvent,
  type WorldRipple,
} from './occult/adapter.ts';
import { OccultWorld } from './occult/world.ts';
import { createRapierDriver } from './rapier/adapter.ts';
import { RapierWorld } from './rapier/world.ts';
import { createRigidDriver } from './rigid2d/adapter.ts';
import { RigidWorld } from './rigid2d/world.ts';
import { createRpgDriver } from './rpg/adapter.ts';
import { RpgWorld, TILE } from './rpg/world.ts';
import { createSandDriver } from './sand/adapter.ts';
import { CELL, SAND, SandWorld, STONE, WATER } from './sand/world.ts';
import {
  createSocialAdapter,
  createSocialSession,
  SocialSession,
} from './social/adapter.ts';
import { SocialWorld } from './social/world.ts';
import {
  createSpatialAdapter,
  SpatialWorldSession,
  type SandboxLexiconBundle,
  type SpatialWorldDriver,
} from './spatial-adapter.ts';
import { createVoxelDriver } from './voxel/adapter.ts';
import {
  AIR as VOXEL_AIR,
  DIRT as VOXEL_DIRT,
  STONE as VOXEL_STONE,
  VoxelWorld,
  WATER as VOXEL_WATER,
  WOOD as VOXEL_WOOD,
} from './voxel/world.ts';

export type {
  ChannelPulse,
  LedgerTotals,
  LiveWorldView,
  SandboxLexiconBundle,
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
  readonly world: W;
  readonly session: S;
  readonly presets: readonly CastPreset[];
  readonly actions: readonly InteractiveActionSpec[];
  act(actionId: string, payload?: Record<string, unknown>): void;
  spawnAt(pos: Vec3): void;
  metrics(): Record<string, number>;
  dispose(): void;
  defaultLocus(presetOrOverride?: string | LocusOverride): SandboxLocus;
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
  { id: 'heal-ally', label: 'Rally Ally', description: 'Spawn or injure a nearby ally to test healing' },
];

const RIGID_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'add-tower', label: 'Add Crate Stack', description: 'Stack extra bricks at x=16' },
  { id: 'crack-crate', label: 'Crack Crate', description: 'Spawn a damaged crate near caster for repair tests' },
];

const SAND_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'pour-water', label: 'Fill Basin', description: 'Pour extra water into the central pool' },
  { id: 'drop-dune', label: 'Drop Sand Dune', description: 'Pour granular sand onto the left terrace' },
];

const KINEMATIC_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'add-cluster', label: 'Spawn Mass Cluster', description: 'Add 3 point masses mid-range' },
];

const RAPIER_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'drop-crate', label: 'Drop Crate', description: 'Drop a fresh wooden crate onto the target pile' },
];

const VOXEL_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'spawn-mob', label: 'Spawn Mob', description: 'Place another mob atop the dirt mound' },
  { id: 'rebuild-hut', label: 'Rebuild Hut', description: 'Restore the wooden voxel hut' },
];

const SOCIAL_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'toggle-censorship', label: 'Toggle Watch Censorship', description: 'Silence/unsilence Captain, Censor & Herald' },
  { id: 'spark-scandal', label: 'Spark Tavern Scandal', description: 'Inject fresh rumors and panic at the Tavern & Shadow hub' },
  { id: 'calm-square', label: 'Calm Public Square', description: 'Reduce fear citywide and rebuild trust' },
  { id: 'toggle-bridge', label: 'Sever/Restore Court Ties', description: 'Cut or restore Guild <-> Court trust links' },
  { id: 'recruit-informant', label: 'Recruit Informant', description: 'Add a new double-agent node linking Shadow, Guild & Watch' },
];

const OCCULT_ACTIONS: readonly InteractiveActionSpec[] = [
  { id: 'toggle-wards', label: 'Raise/Lower Ward Seals', description: 'Toggle protective wards on Covenant Altar & Heir' },
  { id: 'awaken-relics', label: 'Awaken Relics', description: 'Surge spirit, resonance & omens in all relics' },
  { id: 'purify-altar', label: 'Purify Inner Circles', description: 'Cleanse corruption across Circles 1 & 2' },
  { id: 'toggle-bloodline', label: 'Sever/Bind Bloodline', description: 'Cut or restore Ashford bloodline ties to Heir' },
  { id: 'inscribe-sigil', label: 'Inscribe Bound Sigil', description: 'Bind a new sympathetic relic to the Altar' },
];

export const WORLD_META: readonly WorldMeta[] = [
  {
    id: 'rpg',
    name: 'RPG Skirmish (2D)',
    domain: 'spatial-2d',
    description: 'Top-down 2D RPG skirmish with goblins, statuses (burn/frost/fear), puddles & destructible walls.',
    presets: SPATIAL_PRESETS,
    actions: RPG_ACTIONS,
  },
  {
    id: 'rigid2d',
    name: 'Rigid Tower (2D)',
    domain: 'spatial-2d',
    description: 'Side-view 2D rigid-body physics tower with gravity zones, impulses, heating & fracture.',
    presets: SPATIAL_PRESETS,
    actions: RIGID_ACTIONS,
  },
  {
    id: 'sand',
    name: 'Falling Sand (2D)',
    domain: 'spatial-2d',
    description: '2D falling-sand cellular automaton with stone, sand, water, steam, melting & blasting.',
    presets: SPATIAL_PRESETS,
    actions: SAND_ACTIONS,
  },
  {
    id: 'kinematic3d',
    name: 'Kinematic Masses (3D)',
    domain: 'spatial-3d',
    description: '3D point-mass kinematics with gravity zones, impulses & thermal transfer.',
    presets: SPATIAL_PRESETS,
    actions: KINEMATIC_ACTIONS,
  },
  {
    id: 'rapier3d',
    name: 'Rapier Engine (3D)',
    domain: 'spatial-3d',
    description: '3D Rapier WASM rigid-body engine with shattering crates, rolling sphere & gravity zones.',
    presets: SPATIAL_PRESETS,
    actions: RAPIER_ACTIONS,
  },
  {
    id: 'voxel3d',
    name: 'Voxel Sandbox (3D)',
    domain: 'spatial-3d',
    description: '3D voxel sandbox with stone, dirt, wood, flowing water & wandering mobs.',
    presets: SPATIAL_PRESETS,
    actions: VOXEL_ACTIONS,
  },
  {
    id: 'social',
    name: 'Harbour Intrigue (0D)',
    domain: 'graph-0d',
    description: '0D Harbour City social graph of 12 actors across 4 factions, trust edges, rumors & censorship.',
    presets: SOCIAL_PRESETS,
    actions: SOCIAL_ACTIONS,
  },
  {
    id: 'occult',
    name: 'Sympathetic Sanctum (0D)',
    domain: 'graph-0d',
    description: '0D Sympathetic Sanctum of entities, relics & altars linked by bloodline, covenant & sympathy ties.',
    presets: OCCULT_PRESETS,
    actions: OCCULT_ACTIONS,
  },
];

export function worldMeta(name: string): WorldMeta | undefined {
  return WORLD_META.find((m) => m.id === name);
}

/* ========================================================================= */
/* 3. Spatial Aiming & Execution Runner Helpers                              */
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
  return {
    kind: 'spatial',
    pos: o,
    forward: f,
    normal: n,
    ...(sourceId !== undefined ? { sourceId } : {}),
  };
}

interface CompSum {
  sum: number;
  comp: number;
}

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

function unregisterSpatialRun(session: SpatialWorldSession, runTag: number): void {
  session.unregisterRun(runTag);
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
  raw: LedgerTotals,
  provider: RunLedgerProvider,
  activeRuns: readonly ActiveExecution<S>[],
  fallbackCancelled: Readonly<CompSum>,
  prevMaxImbalance: number,
): SceneLedgerTotals {
  const inflow = { ...raw.inflow };
  const absorbed = { ...raw.absorbed };
  const unhandled = { ...raw.unhandled };
  const heldAcc = makeCompSum();
  let perRunMaxExcess = 0;
  for (const entry of activeRuns) {
    const rHeld = provider.getRunResidual(entry.runId);
    if (rHeld > 0) compAdd(heldAcc, rHeld);
    const rExc = provider.getRunExcess(entry.runId);
    if (rExc > perRunMaxExcess) perRunMaxExcess = rExc;
  }
  const totalCancelled = totalCancelledComp(provider, fallbackCancelled);
  const globalExcess = computeGlobalExcess(provider, fallbackCancelled);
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
    held: compValue(heldAcc),
    cancelled: compValue(totalCancelled),
    cancelledByMeasure,
    diagnostics: raw.diagnostics,
    maxImbalance,
  };
}

function buildSpatialScene<W>(config: {
  name: WorldName;
  domain: 'spatial-2d' | 'spatial-3d';
  world: W;
  driver: SpatialWorldDriver;
  adapter: Adapter<SpatialWorldSession>;
  ownsAdapter: boolean;
  seed: number;
  actions: readonly InteractiveActionSpec[];
  act: (actionId: string, payload?: Record<string, unknown>) => void;
  spawnAt: (pos: Vec3) => void;
  metrics: () => Record<string, number>;
  defaultLocus: (presetOrOverride?: string | LocusOverride) => SpatialLocusData;
  onDispose?: () => void;
}): Scene<W, SpatialWorldSession> {
  const session = new SpatialWorldSession(config.driver, config.seed);
  const ledgerProvider = session as RunLedgerProvider;
  const activeRuns: ActiveExecution<SpatialWorldSession>[] = [];
  const cancellingRuns = new Set<ActiveExecution<SpatialWorldSession>>();
  const retiredRuns: Execution<SpatialWorldSession>[] = [];
  const fallbackCancelled: CompSum = makeCompSum();
  const wirePulses = new WirePulseTracker();
  let maxImbalance = 0;
  let nextRunId = 1;
  let disposed = false;

  const bookFallbackCancel = (runId: number, cancelThrew: boolean): void => {
    const coreDrained = ledgerProvider.getRunCancelled?.(runId) ?? 0;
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
        unregisterSpatialRun(session, entry.runId);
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
          unregisterSpatialRun(session, entry.runId);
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
        unregisterSpatialRun(session, entry.runId);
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
    cast(graph: Graph, budget: number, opts: CastOptions = {}) {
      assertNotDisposed(disposed);
      const runId = nextRunId++;
      const locus: SandboxLocus =
        opts.locus ??
        config.defaultLocus({
          preset: opts.preset,
          yaw: opts.yaw,
          pitch: opts.pitch,
          actorId: opts.actorId,
        });
      const streamTicks = Math.max(1, Math.round(opts.streamTicks ?? 1));
      session.registerRunInflow(
        runId,
        budget,
        streamTicks > 1 ? { castDuration: streamTicks / 30 } : undefined,
      );
      let execution: Execution<SpatialWorldSession>;
      try {
        execution = new Execution<SpatialWorldSession>(graph, config.adapter, {
          initialLocus: encodeLocus(locus),
          sourceTag: BigInt(runId),
          stepMode: opts.stepMode ?? StepMode.FIXED,
        });
      } catch (err) {
        unregisterSpatialRun(session, runId);
        throw err;
      }
      activeRuns.push({ runId, execution });
      return { runId, execution };
    },
    step(dt: number): void {
      assertNotDisposed(disposed);
      session.clearPulses();
      session.step(dt);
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
          unregisterSpatialRun(session, entry.runId);
          retireExecution(entry.execution);
        }
      }
      wirePulses.record(session.pulses, session.time);
      const excess = computeGlobalExcess(ledgerProvider, fallbackCancelled);
      if (excess > maxImbalance) maxImbalance = excess;
      session.refreshView();
    },
    cancelAll,
    getView: () => session.view,
    getRipples: () => session.ripples.slice(),
    getEvents: () => session.events.slice(),
    getPulses: () => session.pulses.slice(),
    getWirePulses: () => wirePulses.snapshot(session.time),
    getLedger: () => {
      reconcileNonActiveRuns();
      const ledger = buildSceneLedger(
        session.ledger,
        ledgerProvider,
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
      try {
        session.flushOrphanedPierceRelays();
      } catch (err) {
        captureErr(err);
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
  bundle: SandboxLexicon,
  opts: SceneOptions,
): Scene<SocialWorld, SocialSession> {
  const world = new SocialWorld(Boolean(opts.stage));
  const session = createSocialSession(world, { seed: opts.seed ?? 1 });
  const ownsAdapter = !opts.socialAdapter;
  const adapter = opts.socialAdapter ?? createSocialAdapter(ctx, bundle);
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
    const topic = typeof override?.topic === 'string' ? override.topic : 'harbour-whisper';
    return { kind: 'social', actorId, topic };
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
        session.currentRunId = entry.runId;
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
    world,
    session,
    presets: SOCIAL_PRESETS,
    actions: SOCIAL_ACTIONS,
    act(actionId: string): void {
      assertNotDisposed(disposed);
      if (actionId === 'toggle-censorship') world.toggleCensorship();
      else if (actionId === 'spark-scandal') world.sparkScandal();
      else if (actionId === 'calm-square') world.calmSquare();
      else if (actionId === 'toggle-bridge') world.toggleGuildCourtBridge();
      else if (actionId === 'recruit-informant') world.recruitInformant();
    },
    spawnAt(_pos: Vec3): void {
      assertNotDisposed(disposed);
      world.recruitInformant();
    },
    metrics(): Record<string, number> {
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
    defaultLocus,
    cast(graph: Graph, budget: number, castOpts: CastOptions = {}) {
      assertNotDisposed(disposed);
      const runId = nextRunId++;
      const locus: SandboxLocus =
        castOpts.locus ??
        defaultLocus({ preset: castOpts.preset, actorId: castOpts.actorId });
      const initialSocial = locus.kind === 'social' ? locus : defaultLocus();
      session.registerRun(runId, budget, {
        streamTicks: Math.max(1, Math.round(castOpts.streamTicks ?? 1)),
        initialLocus: initialSocial,
      });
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
      session.clearPulses();
      session.stepWorld(dt);
      const snapshot = activeRuns.slice();
      for (const entry of snapshot) {
        if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
        const preState = entry.execution.getState();
        if (preState === ExecutionState.ACTIVE) {
          session.currentRunId = entry.runId;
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
      wirePulses.record(session.getPulses(), session.t);
      const excess = computeGlobalExcess(session, session.compFallbackCancelled);
      if (excess > maxImbalance) maxImbalance = excess;
    },
    cancelAll,
    getView: () => session.getView(),
    getRipples: () => session.getRipples(),
    getEvents: () => session.getEvents(),
    getPulses: () => session.getPulses(),
    getWirePulses: () => wirePulses.snapshot(session.t),
    getLedger: () => {
      reconcileNonActiveRuns();
      const ledger = buildSceneLedger(
        session.getLedger(activeRuns.length),
        session,
        activeRuns,
        session.compFallbackCancelled,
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
  bundle: SandboxLexicon,
  opts: SceneOptions,
): Scene<OccultWorld, OccultSession> {
  const world = new OccultWorld(Boolean(opts.stage));
  const session = createOccultSession(world, { seed: opts.seed ?? 1 });
  const ownsAdapter = !opts.occultAdapter;
  const adapter = opts.occultAdapter ?? createOccultAdapter(ctx, bundle);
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
    const rite = typeof override?.rite === 'string' ? override.rite : 'invocation';
    return { kind: 'occult', entityId, rite };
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
        session.currentRunId = entry.runId;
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
    world,
    session,
    presets: OCCULT_PRESETS,
    actions: OCCULT_ACTIONS,
    act(actionId: string): void {
      assertNotDisposed(disposed);
      if (actionId === 'toggle-wards') world.toggleWards();
      else if (actionId === 'awaken-relics') world.awakenRelics();
      else if (actionId === 'purify-altar') world.purifyAltar();
      else if (actionId === 'toggle-bloodline') world.toggleBloodline();
      else if (actionId === 'inscribe-sigil') world.inscribeSigil();
    },
    spawnAt(_pos: Vec3): void {
      assertNotDisposed(disposed);
      world.inscribeSigil();
    },
    metrics(): Record<string, number> {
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
    defaultLocus,
    cast(graph: Graph, budget: number, castOpts: CastOptions = {}) {
      assertNotDisposed(disposed);
      const runId = nextRunId++;
      const locus: SandboxLocus =
        castOpts.locus ??
        defaultLocus({ preset: castOpts.preset, actorId: castOpts.actorId });
      const initialOccult = locus.kind === 'occult' ? locus : defaultLocus();
      session.registerRun(runId, budget, {
        streamTicks: Math.max(1, Math.round(castOpts.streamTicks ?? 1)),
        initialLocus: initialOccult,
      });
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
      session.clearPulses();
      session.stepWorld(dt);
      const snapshot = activeRuns.slice();
      for (const entry of snapshot) {
        if (!activeRuns.includes(entry) || cancellingRuns.has(entry)) continue;
        const preState = entry.execution.getState();
        if (preState === ExecutionState.ACTIVE) {
          session.currentRunId = entry.runId;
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
      wirePulses.record(session.getPulses(), session.t);
      const excess = computeGlobalExcess(session, session.compFallbackCancelled);
      if (excess > maxImbalance) maxImbalance = excess;
    },
    cancelAll,
    getView: () => session.getView(),
    getRipples: () => session.getRipples(),
    getEvents: () => session.getEvents(),
    getPulses: () => session.getPulses(),
    getWirePulses: () => wirePulses.snapshot(session.t),
    getLedger: () => {
      reconcileNonActiveRuns();
      const ledger = buildSceneLedger(
        session.getLedger(activeRuns.length),
        session,
        activeRuns,
        session.compFallbackCancelled,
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
/* 4. Unified 8-World `createScene` Factory                                  */
/* ========================================================================= */

/**
 * Instantiates any of the 8 OGMR v1.0.0 simulation worlds (`rpg`, `rigid2d`,
 * `sand`, `kinematic3d`, `rapier3d`, `voxel3d`, `social`, `occult`) as a ready-to-play
 * `Scene` backed by `ogmr.dll`.
 */
export function createScene(
  worldName: WorldName | string,
  ctx: Context,
  bundle: SandboxLexicon,
  opts: SceneOptions = {},
): Scene {
  const seed = opts.seed ?? 1;

  if (worldName === 'social') {
    return buildSocialScene(ctx, bundle, opts);
  }
  if (worldName === 'occult') {
    return buildOccultScene(ctx, bundle, opts);
  }

  const ownsAdapter = !opts.spatialAdapter;
  const spatialAdapter = opts.spatialAdapter ?? createSpatialAdapter(ctx, bundle);

  try {
  switch (worldName) {
    case 'rpg': {
      const world = opts.stage ? new RpgWorld(36, 16) : new RpgWorld(36, 12);
      const caster = world.addEntity('caster', 2, 6, 100);
      if (opts.stage) {
        world.addEntity('ally', 2.5, 7.5, 100).hp = 45;
        world.addWater(8, 6);
        world.addEntity('goblin', 8.5, 6, 300, { x: 2, y: 6 }).wet = 5;
      }
      for (const [x, y] of [[10, 6], [10.6, 6.8], [10.6, 5.2]] as const) {
        world.addEntity('goblin', x, y, 300, { x: 2, y: 6 });
      }
      for (let y = 3; y <= 9; y++) world.addWall(13, y);

      const baseOrigin: Vec3 = opts.stage ? [3.9, 9, 0] : [3, 9, 0];
      const openOrigin: Vec3 = [1.5, 2.25, 0];
      return buildSpatialScene({
        name: 'rpg',
        domain: 'spatial-2d',
        world,
        driver: createRpgDriver(world),
        adapter: spatialAdapter,
        ownsAdapter,
        seed,
        actions: RPG_ACTIONS,
        act(actionId, payload) {
          if (actionId === 'spawn-goblin') {
            const x =
              typeof payload?.x === 'number' ? payload.x : 9 + (world.entities.length % 4) * 0.8;
            const y =
              typeof payload?.y === 'number' ? payload.y : 4.5 + (world.entities.length % 5) * 0.9;
            world.addEntity('goblin', x, y, 250, { x: 2, y: 6 });
          } else if (actionId === 'add-puddle') {
            world.addWater(7, 5);
            world.addWater(7, 6);
            world.addWater(7, 7);
          } else if (actionId === 'heal-ally') {
            const ally =
              world.entities.find((e) => e.name === 'ally') ??
              world.addEntity('ally', 3, 7.5, 100);
            ally.hp = Math.min(ally.hp, 40);
          }
        },
        spawnAt(pos) {
          const tx = clamp(pos[0] / TILE, 1, world.w - 2);
          const ty = clamp(pos[1] / TILE, 1, world.h - 2);
          world.addEntity('goblin', tx, ty, 250, { x: caster.x, y: caster.y });
        },
        metrics() {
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
      const world = new RigidWorld(30);
      for (let row = 0; row < 4; row++) {
        for (let col = 0; col < 2; col++) {
          world.addBody(12 + col * 0.5, 0.25 + row * 0.5, 0.25, 20);
        }
      }
      world.addBody(6, 0.3, 0.3, 5);
      if (opts.stage) world.addBody(0.8, 0.3, 0.3, 10).integrity *= 0.4;

      return buildSpatialScene({
        name: 'rigid2d',
        domain: 'spatial-2d',
        world,
        driver: createRigidDriver(world),
        adapter: spatialAdapter,
        ownsAdapter,
        seed,
        actions: RIGID_ACTIONS,
        act(actionId) {
          if (actionId === 'add-tower') {
            for (let row = 0; row < 3; row++) world.addBody(16, 0.25 + row * 0.5, 0.25, 18);
          } else if (actionId === 'crack-crate') {
            world.addBody(4.2, 0.3, 0.3, 10).integrity *= 0.35;
          }
        },
        spawnAt(pos) {
          world.addBody(clamp(pos[0], 0.5, world.width - 0.5), Math.max(0.35, pos[1]), 0.28, 16);
        },
        metrics() {
          const intact = world.live();
          return {
            bodiesIntact: intact.length,
            totalIntegrity: intact.reduce((s, b) => s + b.integrity, 0),
            totalKinetic: intact.reduce((s, b) => s + 0.5 * b.m * (b.vx * b.vx + b.vy * b.vy), 0),
            meanTemp: intact.length ? intact.reduce((s, b) => s + b.temp, 0) / intact.length : 0,
          };
        },
        defaultLocus(presetOrOverride) {
          const { preset, override } = parseLocusArg(presetOrOverride);
          return aimedSpatialLocus(
            [2, 1, 0],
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
      const world = new SandWorld(80, 48, seed);
      world.fill(0, 0, 79, 3, STONE);
      world.fill(20, 4, 34, 8, SAND);
      world.fill(38, 4, 39, 7, STONE);
      world.fill(50, 4, 51, 7, STONE);
      world.fill(40, 4, 49, 6, WATER);
      world.fill(56, 4, 60, 22, STONE);

      return buildSpatialScene({
        name: 'sand',
        domain: 'spatial-2d',
        world,
        driver: createSandDriver(world),
        adapter: spatialAdapter,
        ownsAdapter,
        seed,
        actions: SAND_ACTIONS,
        act(actionId) {
          if (actionId === 'pour-water') world.fill(40, 7, 49, 10, WATER);
          else if (actionId === 'drop-dune') world.fill(18, 12, 30, 18, SAND);
        },
        spawnAt(pos) {
          const cx = clamp(Math.round(pos[0] / CELL), 2, world.w - 3);
          const cy = clamp(Math.round(pos[1] / CELL), 4, world.h - 3);
          world.fill(cx - 2, cy - 2, cx + 2, cy + 2, SAND);
        },
        metrics() {
          return {
            stoneCells: world.count(STONE),
            sandCells: world.count(SAND),
            waterCells: world.count(WATER),
            totalHeat: world.temp.reduce((s, t) => s + Math.max(0, t), 0),
          };
        },
        defaultLocus(presetOrOverride) {
          const { preset, override } = parseLocusArg(presetOrOverride);
          return aimedSpatialLocus(
            [1, 3, 0],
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

    case 'kinematic3d': {
      const world = new KinematicWorld();
      for (const [x, y] of [[12, 0], [12.6, 0.8], [12.6, -0.8], [13.2, 0]] as const) {
        world.add([x, y, 0.3]);
      }

      return buildSpatialScene({
        name: 'kinematic3d',
        domain: 'spatial-3d',
        world,
        driver: createKinematicDriver(world),
        adapter: spatialAdapter,
        ownsAdapter,
        seed,
        actions: KINEMATIC_ACTIONS,
        act(actionId) {
          if (actionId === 'add-cluster') {
            for (const [x, y] of [[8, -1], [8.5, 0], [8, 1]] as const) {
              world.add([x, y, 0.3]);
            }
          }
        },
        spawnAt(pos) {
          world.add([pos[0], pos[1], Math.max(0.35, pos[2])]);
        },
        metrics() {
          return {
            bodyCount: world.points.length,
            totalKinetic: world.points.reduce(
              (s, b) => s + 0.5 * b.m * (b.vel[0] ** 2 + b.vel[1] ** 2 + b.vel[2] ** 2),
              0,
            ),
          };
        },
        defaultLocus(presetOrOverride) {
          const { preset, override } = parseLocusArg(presetOrOverride);
          return aimedSpatialLocus(
            [0, 0, 0.6],
            [1, 0, 0],
            [0, 0, 1],
            3,
            TURNS_3D[asAim(preset)],
            [0, 0, 1],
            override,
          );
        },
      });
    }

    case 'rapier3d': {
      const world = new RapierWorld();
      for (const y of [-0.5, 0, 0.5]) {
        for (const z of [0.25, 0.75, 1.25]) {
          world.addBox([12, y, z], 0.25);
        }
      }
      world.addBall([7, 2, 0.3], 0.3);
      if (opts.stage) world.addBox([-1, 2, 0.25], 0.25).integrity *= 0.4;

      return buildSpatialScene({
        name: 'rapier3d',
        domain: 'spatial-3d',
        world,
        driver: createRapierDriver(world),
        adapter: spatialAdapter,
        ownsAdapter,
        seed,
        actions: RAPIER_ACTIONS,
        act(actionId) {
          if (actionId === 'drop-crate') world.addBox([11.5, 0, 2.5], 0.25);
        },
        spawnAt(pos) {
          world.addBox([pos[0], pos[1], Math.max(0.35, pos[2])], 0.25);
        },
        metrics() {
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
        defaultLocus(presetOrOverride) {
          const { preset, override } = parseLocusArg(presetOrOverride);
          return aimedSpatialLocus(
            [0, 0, 0.75],
            [1, 0, 0],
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
      const world = new VoxelWorld(30, 12, 8);
      world.fill(0, 0, 0, 29, 11, 1, VOXEL_STONE);
      world.fill(10, 3, 2, 14, 8, 3, VOXEL_DIRT);
      world.fill(18, 4, 2, 21, 7, 4, VOXEL_WOOD);
      world.fill(19, 5, 2, 20, 6, 3, VOXEL_AIR);
      world.fill(5, 4, 2, 7, 7, 2, VOXEL_WATER);
      for (const p of [[12, 6, 4.5], [13, 5, 4.5], [16, 7, 2.5]] as const) {
        world.addMob(p);
      }
      if (opts.stage) world.addMob([2, 7.5, 2.5]).hp = 80;

      return buildSpatialScene({
        name: 'voxel3d',
        domain: 'spatial-3d',
        world,
        driver: createVoxelDriver(world),
        adapter: spatialAdapter,
        ownsAdapter,
        seed,
        actions: VOXEL_ACTIONS,
        act(actionId) {
          if (actionId === 'spawn-mob') world.addMob([14, 6, 4.5]);
          else if (actionId === 'rebuild-hut') {
            world.fill(18, 4, 2, 21, 7, 4, VOXEL_WOOD);
            world.fill(19, 5, 2, 20, 6, 3, VOXEL_AIR);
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
          return {
            mobHp: world.mobs.reduce((s, m) => s + m.hp, 0),
            mobsAlive: world.alive().length,
            blocksBroken: world.broken,
            blocksBurned: world.burned,
          };
        },
        defaultLocus(presetOrOverride) {
          const { preset, override } = parseLocusArg(presetOrOverride);
          return aimedSpatialLocus(
            [1, 6, 4.5],
            [1, 0, 0],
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
