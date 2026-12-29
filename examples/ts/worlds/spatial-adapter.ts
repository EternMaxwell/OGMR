/**
 * Stateless OGMR v1.0.0 Spatial World Adapter (`worlds/spatial-adapter.ts`).
 *
 * Bridges the immutable native `ogmr.dll` v1.0.0 10-callback `Adapter<SpatialWorldSession>`
 * (9 core callbacks + optional `cancelResidual`) onto any 2D or 3D `SpatialWorldDriver` (`rpg`, `rigid2d`, `sand`, `kinematic3d`,
 * `rapier3d`, `voxel3d`), handling:
 * - Polymorphic binary `SpatialLocusData` encoding/decoding and weighted merging (`kits/locus.ts`).
 * - All 8 `ogmr.sandbox.v1` concepts (`projectile`, `emit`, `modulate`, `sensor`, `periodic`,
 *   `delay`, graceful spatial `thread` fallback, and decoupled `contact` trigger gates) plus
 *   read-only `OUT(NONE)` dissipation.
 * - Pure decoupled `projectile` carriers (NEVER calling `addMatch`; 100% of remaining payload
 *   unseals cleanly down `REST`) paired with standalone `contact` gates (`IMPACT`, `PIERCE`,
 *   `BOUNCE`, `EXPIRE`).
 * - `FlowKind.PULSE` vs `FlowKind.CONTINUOUS` duality, `B_eff = 0` sealed holds (`sensor`
 *   mines, `delay` timers, `contact(PIERCE|BOUNCE)` gates), finite-bandwidth carriers/modulators,
 *   native Rapier 3D projectiles, and `PhysicalCarriers` + curved path modes.
 * - Core v1.0.0 ABI refinements: `inChannelOpen` `entryIndex`/`entryCount` multi-entry splitting
 *   and `DiagnosticInfo.sourceTag` exact per-run attribution.
 */
import {
  Adapter,
  AdapterBuilder,
  CONCEPT_ID_NONE,
  Context,
  FlowKind,
  type CancelResidualInfo,
  type ChannelId,
  type DiagnosticInfo,
  type LocusMergeEntry,
  type MeasureId,
  type OutChannelContext,
} from '../../../bindings/node/src/index.ts';
import {
  CONTACT_MODE,
  CONTACT_PARAM,
  DELAY_PARAM,
  DIR_MODE,
  EMIT_PARAM,
  MOD_KIND,
  MODULATE_PARAM,
  PATH_MODE,
  PERIODIC_PARAM,
  PROJECTILE_PARAM,
  SENSOR_KIND,
  SENSOR_PARAM,
  SHAPE,
  THREAD_PARAM,
  type SandboxLexicon,
} from '../presets/lexicon.ts';
import {
  decodeLocus,
  encodeLocus,
  isSpatialLocus,
  mergeSpatialLociWeighted,
  type SpatialLocusData,
} from '../kits/locus.ts';
import {
  MOTION,
  PhysicalCarriers,
  turnToward,
  type CarrierHandle,
  type LocateQuery,
} from '../kits/physical-carriers.ts';
import {
  directionAt,
  launchSpatialInstance,
  SPATIAL_SCOPES,
  type Hit,
  type ResolvedAspect,
  type ScopeUse,
  type SpatialLocus,
  type SpatialRegion,
} from '../kits/spatial.ts';
import { clamp, Rng } from '../kits/util.ts';
import {
  add,
  addScaled,
  cross,
  dist,
  dot,
  isFiniteVec,
  len,
  norm,
  perpendicular,
  rejectFrom,
  rotate,
  scale,
  sub,
  type Vec3,
  ZERO,
} from '../kits/vec.ts';

/* ========================================================================= */
/* 1. Shared Visualization, Telemetry & Driver Contracts                     */
/* ========================================================================= */

/** Alias preserved for downstream callers expecting `SandboxLexiconBundle`. */
export type SandboxLexiconBundle = SandboxLexicon;

export interface ViewCarrier {
  id: number;
  run: number;
  instance: number;
  node: number;
  pos?: Vec3;
  actorId?: string;
  radius: number;
  trail?: Vec3[];
  concept?: string;
}

export interface ViewEmitter {
  id: number;
  run: number;
  instance: number;
  node: number;
  pos?: Vec3;
  forward?: Vec3;
  actorId?: string;
  radius: number;
  coneCos: number;
  parts: Array<{ concept: string; sign: number }>;
  progress: number;
}

export interface ViewModifier {
  id: number;
  run: number;
  instance: number;
  node: number;
  pos?: Vec3;
  forward?: Vec3;
  actorId?: string;
  radius: number;
  coneCos: number;
  concept: string;
  strength: number;
}

export interface ViewGate {
  id: number;
  run: number;
  instance: number;
  node: number;
  pos?: Vec3;
  forward?: Vec3;
  actorId?: string;
  radius: number;
  coneCos: number;
  trigger: string;
  ready: number;
}

export interface ViewJoin {
  id: number;
  run: number;
  pos?: Vec3;
}

export interface LiveWorldView {
  carriers: ViewCarrier[];
  emitters: ViewEmitter[];
  modifiers: ViewModifier[];
  gates: ViewGate[];
  joins?: ViewJoin[];
}

export interface WorldRipple {
  t: number;
  ttl: number;
  pos: Vec3;
  radius: number;
  kind:
    | 'emit'
    | 'contact'
    | 'fire'
    | 'join'
    | 'spawn'
    | 'modulate'
    | 'pulse'
    | 'match'
    | 'lif'
    | 'rest';
  concept?: string;
  sign?: number;
  label?: string;
}

export interface WorldEvent {
  t: number;
  run: number;
  type: string;
  detail: string;
  instance?: number;
  node?: number;
}

export interface ChannelPulse {
  channelId: number;
  runId: number;
  kind: 'in' | 'out-open' | 'pulse' | 'stream' | 'close' | 'unhandled';
  measure: string;
  concept: string | null;
  amount: number;
}

export interface LedgerTotals {
  inflow: Record<string, number>;
  absorbed: Record<string, number>;
  unhandled: Record<string, number>;
  diagnostics: number;
}

export interface NativeProjectileOptions {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
  radius: number;
  gravityScale: number;
  restitution: number;
  damping: number;
  pierce: number;
  bounce: number;
  homing: number;
  pathMode: number;
  sourceId?: string;
  ignore?: readonly string[];
  home: Vec3;
}

export interface NativeProjectileContact {
  point: Vec3;
  normal: Vec3;
  kind: 'surface' | 'body';
  entityId?: string;
}

export interface NativeProjectileState {
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
  contacts: readonly NativeProjectileContact[];
  stopped: boolean;
}

export interface SpatialWorldDriver {
  readonly name: string;
  readonly dims: 2 | 3;
  readonly gravity: Vec3;
  readonly up: Vec3;
  readonly nativeMeasures: ReadonlySet<string>;
  readonly nativeConcepts: ReadonlySet<string>;
  step(dt: number): void;
  probe(
    from: Vec3,
    to: Vec3,
    radius: number,
    sourceId?: string,
    ignore?: readonly string[],
  ): Hit | null;
  locate(center: Vec3, radius: number, ignore?: readonly string[]): Vec3 | null;
  deliverMeasure(
    measure: string,
    amount: number,
    sign: number,
    region: SpatialRegion,
    locus: SpatialLocusData,
    dirMode: number,
  ): { absorbed: number; hits?: SpatialLocusData[] };
  applyModulate(
    kind: number,
    measure: string,
    strength: number,
    region: SpatialRegion,
    locus: SpatialLocusData,
  ): { handle: number; costScale: number } | null;
  moveModulate?(handle: number, locus: SpatialLocusData): void;
  revokeModulate(handle: number): void;
  senseCondition(
    kind: number,
    radius: number,
    threshold: number,
    locus: SpatialLocusData,
  ): { triggered: boolean; intensity: number; hits?: SpatialLocusData[] };
  spawnNativeProjectile?(opts: NativeProjectileOptions): number;
  stepNativeProjectiles?(dt: number): void;
  getNativeProjectileState?(handle: number): NativeProjectileState | null;
  removeNativeProjectile?(handle: number): void;
}

export const ALL_SPATIAL_CONCEPTS: ReadonlySet<string> = new Set([
  'projectile',
  'emit',
  'modulate',
  'sensor',
  'periodic',
  'delay',
  'contact',
]);

/* ========================================================================= */
/* 2. Shared Spatial Helpers                                                 */
/* ========================================================================= */

const MAX_TRAIL_POINTS = 18;
const MAX_RIPPLES = 240;
const MAX_EVENTS = 400;
const MAX_PULSES = 512;
const MAX_PROJECTILE_RECORDS = 512;

function paramAt(params: readonly number[], idx: number, fallback: number): number {
  const v = params[idx];
  return v !== undefined && Number.isFinite(v) ? v : fallback;
}

function channelKey(runId: number, channelId: ChannelId): string {
  return `${runId}:${channelId.toString()}`;
}

function projectileEntityId(runId: number, channelId: ChannelId): string {
  return `proj:${runId}:${channelId.toString()}`;
}

function runIdOf(world: SpatialWorldSession, sourceTag: bigint): number {
  return sourceTag !== 0n ? Number(sourceTag) : world.activeRunId;
}

function makeParamSig(params: readonly number[]): string {
  return params.map((p) => (Number.isFinite(p) ? p.toFixed(3) : '0')).join(',');
}

export function defaultSpatialLocus(driver: SpatialWorldDriver): SpatialLocusData {
  const normal: Vec3 = driver.dims === 2 ? [0, 0, 1] : norm(driver.up, [0, 0, 1]);
  return {
    kind: 'spatial',
    pos: [0, 0, 0],
    forward: [1, 0, 0],
    normal,
  };
}

export function decodeSpatialLocus(
  bytes: Uint8Array,
  driver: SpatialWorldDriver,
): SpatialLocusData {
  const decoded = decodeLocus(bytes);
  if (isSpatialLocus(decoded)) {
    const pos: Vec3 = isFiniteVec(decoded.pos) ? [...decoded.pos] : [0, 0, 0];
    const normal: Vec3 =
      driver.dims === 2
        ? [0, 0, 1]
        : norm(isFiniteVec(decoded.normal) ? decoded.normal : driver.up, [0, 0, 1]);
    let forward = norm(
      isFiniteVec(decoded.forward) ? decoded.forward : [1, 0, 0],
      [1, 0, 0],
    );
    if (driver.dims === 2) {
      forward = norm(rejectFrom(forward, normal), [1, 0, 0]);
    }
    return {
      kind: 'spatial',
      pos,
      forward,
      normal,
      ...(decoded.entityId !== undefined ? { entityId: decoded.entityId } : {}),
      ...(decoded.sourceId !== undefined ? { sourceId: decoded.sourceId } : {}),
      ...(decoded.tag !== undefined ? { tag: decoded.tag } : {}),
    };
  }
  return defaultSpatialLocus(driver);
}

/**
 * Computes unit impulse direction at `point` given `SpatialRegion`, `DIR_MODE`, and world `up`.
 */
export function resolveImpulseDir(
  region: SpatialRegion,
  point: Vec3,
  dirMode: number,
  up: Vec3,
): Vec3 {
  const mode = Math.round(dirMode);
  if (mode === DIR_MODE.UPWARD) {
    return norm(up, [0, 0, 1]);
  }
  if (mode === DIR_MODE.FORWARD) {
    return norm(region.forward, [1, 0, 0]);
  }
  return directionAt(region, point);
}

function buildEmitRegion(
  locus: SpatialLocusData,
  params: readonly number[],
  elapsed: number,
  dims: 2 | 3,
): { region: SpatialRegion; coneCos: number; visualRadius: number; dirMode: number } {
  const baseRadius = Math.max(0.1, paramAt(params, EMIT_PARAM.radius, 1.5));
  const shapeCode = Math.round(paramAt(params, EMIT_PARAM.shape, SHAPE.SPHERE));
  const falloff = Math.max(0, paramAt(params, EMIT_PARAM.falloff, 1));
  const lengthParam = Math.max(0, paramAt(params, EMIT_PARAM.length, 0));
  const growth = Math.max(0, paramAt(params, EMIT_PARAM.growth, 0));
  const dirMode = Math.round(paramAt(params, EMIT_PARAM.dirMode, DIR_MODE.RADIAL));

  const grownR =
    growth > 0 && elapsed > 0
      ? Math.min(24, baseRadius * (1 + growth * Math.min(elapsed, 2.5)))
      : baseRadius;

  let radius = grownR;
  let coneCos = -1;
  let visualConeCos = -1;
  let shape: ScopeUse | undefined;

  switch (shapeCode) {
    case SHAPE.CONE: {
      coneCos = 0.5;
      visualConeCos = 0.5;
      break;
    }
    case SHAPE.LINE: {
      const lineLen = lengthParam > 0 ? lengthParam : Math.max(grownR * 4, 8);
      const width = Math.max(0.6, grownR * 2.2);
      radius = lineLen;
      coneCos = -1;
      visualConeCos = 0.94;
      shape = { concept: SPATIAL_SCOPES.line, args: { radius: lineLen, width, falloff } };
      break;
    }
    case SHAPE.WALL: {
      const thickness = Math.max(0.5, lengthParam > 0 ? lengthParam : 0.7);
      shape = { concept: SPATIAL_SCOPES.wall, args: { radius: grownR, thickness, falloff } };
      break;
    }
    case SHAPE.SHELL: {
      const width = Math.max(0.8, lengthParam > 0 ? lengthParam : grownR * 0.45);
      shape = { concept: SPATIAL_SCOPES.shell, args: { radius: grownR, width, falloff } };
      break;
    }
    case SHAPE.POINT: {
      radius = Math.max(0.45, grownR);
      break;
    }
    default:
      break;
  }

  const dir: [number, number, number] =
    dirMode === DIR_MODE.FORWARD ? [0, 1, 0] : [1, 0, 0];
  const normal = dims === 2 ? ([0, 0, 1] as Vec3) : norm(locus.normal, [0, 0, 1]);
  const forward =
    dims === 2 ? norm(rejectFrom(locus.forward, normal), [1, 0, 0]) : norm(locus.forward, [1, 0, 0]);

  const region: SpatialRegion = {
    center: [...locus.pos],
    radius,
    coneCos,
    falloff,
    forward,
    normal,
    dir,
    ...(shape ? { shape } : {}),
  };

  return {
    region,
    coneCos: visualConeCos,
    visualRadius: shapeCode === SHAPE.LINE ? radius : grownR,
    dirMode,
  };
}

function modKindLabel(kind: number): string {
  switch (Math.round(kind)) {
    case MOD_KIND.GRAVITY: return 'gravity';
    case MOD_KIND.HASTE: return 'haste';
    case MOD_KIND.FRICTION: return 'drag';
    case MOD_KIND.SHIELD: return 'shield';
    case MOD_KIND.SILENCE: return 'silence';
    case MOD_KIND.AMPLIFY: return 'amplify';
    case MOD_KIND.WARD_SEAL: return 'ward-seal';
    case MOD_KIND.CONCEAL: return 'conceal';
    case MOD_KIND.SYMPATHY: return 'sympathy';
    default: return 'modulate';
  }
}

function sensorKindLabel(kind: number): string {
  switch (Math.round(kind)) {
    case SENSOR_KIND.PROXIMITY: return 'proximity';
    case SENSOR_KIND.WET: return 'wet';
    case SENSOR_KIND.BURNING: return 'burning';
    case SENSOR_KIND.FROZEN: return 'frozen';
    case SENSOR_KIND.BLOODY: return 'bloody';
    case SENSOR_KIND.OILED: return 'oiled';
    case SENSOR_KIND.POISONED: return 'poisoned';
    case SENSOR_KIND.SLIMED: return 'slimed';
    case SENSOR_KIND.LOW_HP: return 'low-hp';
    case SENSOR_KIND.RUMOR: return 'rumor';
    case SENSOR_KIND.OMEN: return 'omen';
    default: return 'sensor';
  }
}

function contactModeLabel(mode: number): string {
  switch (Math.round(mode)) {
    case CONTACT_MODE.IMPACT: return 'impact';
    case CONTACT_MODE.PIERCE: return 'pierce';
    case CONTACT_MODE.BOUNCE: return 'bounce';
    case CONTACT_MODE.EXPIRE: return 'expire';
    default: return 'contact';
  }
}

function toKitLocus(loc: SpatialLocusData, home?: Vec3): SpatialLocus {
  return {
    pos: [...loc.pos],
    vel: ZERO,
    forward: [...loc.forward],
    normal: [...loc.normal],
    ...(loc.entityId !== undefined ? { subject: loc.entityId } : {}),
    home: home ? [...home] : [...loc.pos],
  };
}

function pushTrail(trail: Vec3[], p: Vec3): void {
  const prev = trail[trail.length - 1];
  if (!prev || dist(prev, p) > 0.04) {
    trail.push([p[0], p[1], p[2]]);
    if (trail.length > MAX_TRAIL_POINTS) {
      trail.shift();
    }
  }
}

function makeAimedForward(
  forward: Vec3,
  normal: Vec3,
  yaw: number,
  pitch: number,
  dims: 2 | 3,
  up: Vec3,
): Vec3 {
  const n = norm(normal, [0, 0, 1]);
  const flatV = (v: Vec3): Vec3 => (dims === 2 ? rejectFrom(v, n) : v);
  let f = yaw !== 0 ? rotate(norm(forward, [1, 0, 0]), n, yaw) : norm(forward, [1, 0, 0]);
  if (pitch !== 0) {
    let upAxis: Vec3 | null = null;
    if (dims === 3) {
      upAxis = norm(rejectFrom(n, f), perpendicular(f));
    } else if (isFiniteVec(up)) {
      const u = flatV(up);
      if (len(u) > 1e-9) {
        const side = cross(n, f);
        upAxis = norm(rejectFrom(u, f), dot(side, u) >= 0 ? side : scale(side, -1));
      }
    }
    if (upAxis) {
      f = norm(add(scale(f, Math.cos(pitch)), scale(upAxis, Math.sin(pitch))), f);
    }
  }
  return norm(flatV(f), norm(forward, [1, 0, 0]));
}

/* ========================================================================= */
/* 3. Per-Channel Runtime State & Decoupled ProjectileRecord                 */
/* ========================================================================= */

export interface InChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly entryIndex: number;
  readonly entryCount: number;
  readonly measure: string;
  remaining: number;
  rate: number;
  castDuration: number;
}

/**
 * Live projectile status record stored on `SpatialWorldSession.projectileRecords`,
 * enabling standalone `contact` gates (`IMPACT`, `PIERCE`, `BOUNCE`, `EXPIRE`) to observe
 * a projectile's physical contacts while keeping `projectile` 100% decoupled from `MATCH`.
 */
export interface ProjectileRecord {
  readonly entityId: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  alive: boolean;
  hit: boolean;
  expired: boolean;
  stoppedOnBody: boolean;
  stoppedOnSurface: boolean;
  lastHitLocus?: SpatialLocusData;
  lastBodyHitLocus?: SpatialLocusData;
  lastSurfaceHitLocus?: SpatialLocusData;
  pierceHitsThisTick: SpatialLocusData[];
  bounceHitsThisTick: SpatialLocusData[];
  hitCount: number;
  bounceCount: number;
  createdAt: number;
  paramSig: string;
}

export interface CarrierInstance {
  readonly viewId: number;
  readonly kind: 'kit' | 'native' | 'path';
  readonly handle: number;
  pos: Vec3;
  vel: Vec3;
  forward: Vec3;
  normal: Vec3;
  origin: Vec3;
  baseDir: Vec3;
  home: Vec3;
  radius: number;
  speed: number;
  gravityScale: number;
  pierceLeft: number;
  bounceLeft: number;
  homing: number;
  pathMode: number;
  age: number;
  sourceId?: string;
  ignore: string[];
  trail: Vec3[];
  contacts: NativeProjectileContact[];
  stopped: boolean;
}

export interface ProjectileChannelState {
  readonly key: string;
  readonly entityId: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly mode: 'carrier' | 'jet' | 'thread';
  readonly measure: string;
  readonly speed: number;
  readonly duration: number;
  readonly radius: number;
  readonly upkeepRate: number;
  readonly yaw: number;
  readonly pitch: number;
  elapsed: number;
  carriers: CarrierInstance[];
  // Jet fields
  jetPos?: Vec3;
  jetDir?: Vec3;
  jetTip?: Vec3;
  jetRange?: number;
  // Spatial thread fallback fields
  threadPos?: Vec3;
  threadForward?: Vec3;
  threadNormal?: Vec3;
  threadHopsLeft?: number;
  threadHopDelay?: number;
  threadHopTimer?: number;
  threadTrail?: Vec3[];
  threadVisited?: string[];
  threadSourceId?: string;
}

export interface ContactChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly mode: number;
  readonly gain: number;
  readonly measure: string;
  readonly parentEntityId?: string;
  pos: Vec3;
  forward: Vec3;
}

export interface EmitterChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly sign: number;
  readonly upkeepRate: number;
  radius: number;
  coneCos: number;
  pos: Vec3;
  forward: Vec3;
  elapsed: number;
  progress: number;
}

export interface ModulatorChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly kind: number;
  readonly measure: string;
  readonly strength: number;
  readonly radius: number;
  readonly shatterRatio: number;
  readonly handle: number;
  readonly costScale: number;
  readonly conceptLabel: string;
  pos: Vec3;
  forward: Vec3;
  elapsed: number;
  spent: number;
}

export interface SensorChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly kind: number;
  readonly measure: string;
  readonly radius: number;
  readonly threshold: number;
  readonly holdMode: number;
  readonly gain: number;
  readonly triggerLabel: string;
  pos: Vec3;
  forward: Vec3;
  ready: number;
}

export interface PeriodicChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly rate: number;
  readonly cooldown: number;
  readonly radius: number;
  readonly sweepRate: number;
  readonly orbitMode: number;
  angle: number;
  accumDt: number;
  elapsed: number;
  pos: Vec3;
  forward: Vec3;
  rng: Rng;
}

export interface DelayChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly duration: number;
  readonly radius: number;
  elapsed: number;
  ready: number;
  pos: Vec3;
  forward: Vec3;
}

/* ========================================================================= */
/* 4. Per-Call Mutable SpatialWorldSession                                   */
/* ========================================================================= */

export interface CompSum {
  sum: number;
  comp: number;
}

export function makeCompSum(): CompSum {
  return { sum: 0, comp: 0 };
}

export function compAdd(acc: CompSum, x: number): void {
  if (x === 0) return;
  const t = acc.sum + x;
  if (Math.abs(acc.sum) >= Math.abs(x)) {
    acc.comp += (acc.sum - t) + x;
  } else {
    acc.comp += (x - t) + acc.sum;
  }
  acc.sum = t;
}

export function compValue(acc: Readonly<CompSum>): number {
  return acc.sum + acc.comp;
}

function compSumExact(values: readonly number[]): number {
  const sorted = values.filter((v) => v !== 0).sort((x, y) => Math.abs(y) - Math.abs(x));
  const acc: CompSum = makeCompSum();
  for (let i = 0; i < sorted.length; i++) {
    compAdd(acc, sorted[i]!);
  }
  return compValue(acc);
}

export function compDiff3(
  a: Readonly<CompSum>,
  b: Readonly<CompSum>,
  c: Readonly<CompSum>,
): number {
  return compSumExact([a.sum, a.comp, -b.sum, -b.comp, -c.sum, -c.comp]);
}

export function compDiff4(
  a: Readonly<CompSum>,
  b: Readonly<CompSum>,
  c: Readonly<CompSum>,
  d: Readonly<CompSum>,
): number {
  return compSumExact([a.sum, a.comp, -b.sum, -b.comp, -c.sum, -c.comp, -d.sum, -d.comp]);
}

interface RunCompLedger {
  inflow: CompSum;
  absorbed: CompSum;
  unhandled: CompSum;
  cancelled: CompSum;
}

export class SpatialWorldSession {
  readonly driver: SpatialWorldDriver;
  readonly carriers: PhysicalCarriers;

  time = 0;
  activeRunId = 1;
  shatterRequested = false;

  /** Remaining inflow budget per runId. Single-shot if no `runCastDurations` entry is set. */
  readonly pendingInflow = new Map<number, number>();
  /** Optional continuous cast duration (seconds) per runId for streams / flamethrowers. */
  readonly runCastDurations = new Map<number, number>();
  /** Initial run inflow snapshot captured at `entryIndex === 0` for clean multi-entry splitting. */
  readonly runInitialBudgets = new Map<number, number>();

  readonly inChannels = new Map<string, InChannelState>();
  readonly projectiles = new Map<string, ProjectileChannelState>();
  readonly projectileRecords = new Map<string, ProjectileRecord>();
  readonly contacts = new Map<string, ContactChannelState>();
  readonly emitters = new Map<string, EmitterChannelState>();
  readonly modulators = new Map<string, ModulatorChannelState>();
  readonly sensors = new Map<string, SensorChannelState>();
  readonly periodics = new Map<string, PeriodicChannelState>();
  readonly delays = new Map<string, DelayChannelState>();

  readonly view: LiveWorldView = {
    carriers: [],
    emitters: [],
    modifiers: [],
    gates: [],
    joins: [],
  };
  readonly ripples: WorldRipple[] = [];
  readonly events: WorldEvent[] = [];
  readonly pulses: ChannelPulse[] = [];
  readonly ledger: LedgerTotals = {
    inflow: {},
    absorbed: {},
    unhandled: {},
    diagnostics: 0,
  };
  readonly cancelledByMeasure: Record<string, number> = {};

  private readonly runLedgers = new Map<number, RunCompLedger>();
  private readonly compCancelledByMeasure = new Map<string, CompSum>();
  private readonly compTotalInflow: CompSum = makeCompSum();
  private readonly compTotalAbsorbed: CompSum = makeCompSum();
  private readonly compTotalUnhandled: CompSum = makeCompSum();
  private readonly compTotalCancelled: CompSum = makeCompSum();

  private nextViewId = 1;
  private nextPathHandle = 1;

  constructor(driver: SpatialWorldDriver, seed = 1) {
    this.driver = driver;
    this.carriers = new PhysicalCarriers(
      {
        dims: driver.dims,
        gravity: driver.gravity,
        ...(driver.dims === 2 ? { up: driver.up } : {}),
        probe: (from, to, radius, source, ignore) => {
          const srcStr = source !== undefined ? String(source) : undefined;
          const igStr = ignore ? ignore.map((x) => String(x)) : undefined;
          return driver.probe(from, to, radius, srcStr, igStr);
        },
        locate: (q: LocateQuery) => {
          const igStr = q.ignore ? q.ignore.map((x) => String(x)) : undefined;
          return driver.locate(q.region.center, q.region.radius, igStr);
        },
      },
      { seed },
    );
  }

  allocViewId(): number {
    return this.nextViewId++;
  }

  allocPathHandle(): number {
    return this.nextPathHandle++;
  }

  /**
   * Registers inflow budget for a run before stepping its `Execution`.
   * Pass `castDuration > 0` for continuous beams/flamethrowers, or omit for single-shot cast.
   */
  registerRunInflow(
    runId: number,
    totalBudget: number,
    opts?: { castDuration?: number },
  ): void {
    const cleanBudget = Number.isFinite(totalBudget) && totalBudget > 0 ? totalBudget : 0;
    this.pendingInflow.set(runId, cleanBudget);
    this.runInitialBudgets.delete(runId);
    this.runLedgers.delete(runId);
    if (opts?.castDuration !== undefined && opts.castDuration > 0) {
      this.runCastDurations.set(runId, opts.castDuration);
    } else {
      this.runCastDurations.delete(runId);
    }
  }

  /**
   * Clears all per-run inflow, scheduling, and compensated ledger state for `runTag` once
   * the run has finished, been cancelled, or failed construction.
   */
  unregisterRun(runTag: number): void {
    this.pendingInflow.delete(runTag);
    this.runCastDurations.delete(runTag);
    this.runInitialBudgets.delete(runTag);
    this.runLedgers.delete(runTag);
  }

  private ensureRunLedger(runId: number): RunCompLedger {
    let entry = this.runLedgers.get(runId);
    if (!entry) {
      entry = {
        inflow: makeCompSum(),
        absorbed: makeCompSum(),
        unhandled: makeCompSum(),
        cancelled: makeCompSum(),
      };
      this.runLedgers.set(runId, entry);
    }
    return entry;
  }

  recordInflow(measure: string, amount: number, runId?: number): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    this.ledger.inflow[measure] = (this.ledger.inflow[measure] ?? 0) + amount;
    compAdd(this.compTotalInflow, amount);
    if (runId !== undefined) {
      compAdd(this.ensureRunLedger(runId).inflow, amount);
    }
  }

  recordAbsorbed(measure: string, amount: number, runId?: number): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    this.ledger.absorbed[measure] = (this.ledger.absorbed[measure] ?? 0) + amount;
    compAdd(this.compTotalAbsorbed, amount);
    if (runId !== undefined) {
      compAdd(this.ensureRunLedger(runId).absorbed, amount);
    }
  }

  recordUnhandled(measure: string, amount: number, runId?: number): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    this.ledger.unhandled[measure] = (this.ledger.unhandled[measure] ?? 0) + amount;
    compAdd(this.compTotalUnhandled, amount);
    if (runId !== undefined) {
      compAdd(this.ensureRunLedger(runId).unhandled, amount);
    }
  }

  recordCancelResidual(measure: string, amount: number, runId?: number): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    let mAcc = this.compCancelledByMeasure.get(measure);
    if (!mAcc) {
      mAcc = makeCompSum();
      this.compCancelledByMeasure.set(measure, mAcc);
    }
    compAdd(mAcc, amount);
    this.cancelledByMeasure[measure] = compValue(mAcc);
    compAdd(this.compTotalCancelled, amount);
    if (runId !== undefined) {
      compAdd(this.ensureRunLedger(runId).cancelled, amount);
    }
  }

  /** Returns a shallow copy of Core-authoritative cancelled residuals grouped by measure name. */
  getCancelledByMeasure(): Record<string, number> {
    return { ...this.cancelledByMeasure };
  }

  /** Exact Neumaier-compensated cancelled residual total for `runId`. */
  getRunCancelled(runId: number): number {
    const b = this.runLedgers.get(runId);
    return b ? compValue(b.cancelled) : 0;
  }

  /** Returns the 106-bit compensated scene-level cancelled residual total. */
  getCompCancelledTotal(): CompSum {
    return { sum: this.compTotalCancelled.sum, comp: this.compTotalCancelled.comp };
  }

  /**
   * Exact Neumaier-compensated held/residual balance for `runId`
   * (`max(0, in - abs - unh - cancelled)`).
   * Before cancel `cancelled === 0`; after normal Core cancel `cancelled` drains the
   * exact residual so this drops to `0`; after a throwing teardown where `cancelResidual`
   * was suppressed, `cancelled === 0` so this preserves the exact pre-cancel residual.
   */
  getRunResidual(runId: number): number {
    const b = this.runLedgers.get(runId);
    if (!b) return 0;
    const diff = compDiff4(b.inflow, b.absorbed, b.unhandled, b.cancelled);
    return diff > 0 ? diff : 0;
  }

  /**
   * Exact Neumaier-compensated excess outflow for `runId`
   * (`max(0, abs + unh + cancelled - in)`).
   */
  getRunExcess(runId: number): number {
    const b = this.runLedgers.get(runId);
    if (!b) return 0;
    const diff = compDiff4(b.inflow, b.absorbed, b.unhandled, b.cancelled);
    return diff < 0 ? -diff : 0;
  }

  /** Returns 106-bit compensated scene-level totals for exact global conservation checks. */
  getCompTotals(): {
    inflow: CompSum;
    absorbed: CompSum;
    unhandled: CompSum;
    cancelled: CompSum;
  } {
    return {
      inflow: { sum: this.compTotalInflow.sum, comp: this.compTotalInflow.comp },
      absorbed: { sum: this.compTotalAbsorbed.sum, comp: this.compTotalAbsorbed.comp },
      unhandled: { sum: this.compTotalUnhandled.sum, comp: this.compTotalUnhandled.comp },
      cancelled: { sum: this.compTotalCancelled.sum, comp: this.compTotalCancelled.comp },
    };
  }

  totalInflow(): number {
    return compValue(this.compTotalInflow);
  }

  totalAbsorbed(): number {
    return compValue(this.compTotalAbsorbed);
  }

  totalUnhandled(): number {
    return compValue(this.compTotalUnhandled);
  }

  totalCancelled(): number {
    return compValue(this.compTotalCancelled);
  }

  pushRipple(ripple: Omit<WorldRipple, 't'> & { t?: number }): void {
    this.ripples.push({
      t: ripple.t ?? this.time,
      ttl: ripple.ttl,
      pos: [ripple.pos[0], ripple.pos[1], ripple.pos[2]],
      radius: ripple.radius,
      kind: ripple.kind,
      ...(ripple.concept !== undefined ? { concept: ripple.concept } : {}),
      ...(ripple.sign !== undefined ? { sign: ripple.sign } : {}),
      ...(ripple.label !== undefined ? { label: ripple.label } : {}),
    });
    if (this.ripples.length > MAX_RIPPLES) {
      this.ripples.splice(0, this.ripples.length - MAX_RIPPLES);
    }
  }

  pushEvent(ev: Omit<WorldEvent, 't'> & { t?: number }): void {
    this.events.push({
      t: ev.t ?? this.time,
      run: ev.run,
      type: ev.type,
      detail: ev.detail,
      ...(ev.instance !== undefined ? { instance: ev.instance } : {}),
      ...(ev.node !== undefined ? { node: ev.node } : {}),
    });
    if (this.events.length > MAX_EVENTS) {
      this.events.splice(0, this.events.length - MAX_EVENTS);
    }
  }

  pushPulse(pulse: ChannelPulse): void {
    this.pulses.push(pulse);
    if (this.pulses.length > MAX_PULSES) {
      this.pulses.splice(0, this.pulses.length - MAX_PULSES);
    }
  }

  clearPulses(): void {
    this.pulses.length = 0;
  }

  /** Releases any carrier handle cleanly according to its kind. */
  releaseCarrierInstance(inst: CarrierInstance): void {
    if (inst.kind === 'kit') {
      this.carriers.release(inst.handle as CarrierHandle);
    } else if (inst.kind === 'native') {
      this.driver.removeNativeProjectile?.(inst.handle);
    }
  }

  /** Retained as a safe no-op for callers from earlier scene versions (piercing is handled by `contact`). */
  flushOrphanedPierceRelays(): void {}

  /** Advances active physical carriers, custom curved paths, and native physics projectiles. */
  stepCarriers(dt: number): void {
    if (!(dt > 0)) return;
    this.carriers.step(dt);
    this.driver.stepNativeProjectiles?.(dt);
    for (const proj of this.projectiles.values()) {
      if (proj.mode !== 'carrier') continue;
      for (const inst of proj.carriers) {
        if (inst.kind === 'path' && !inst.stopped) {
          this.stepPathCarrier(inst, dt);
        }
      }
    }
  }

  private stepPathCarrier(c: CarrierInstance, dt: number): void {
    c.age += dt;
    const dims = this.driver.dims;
    const flatV = (v: Vec3): Vec3 => (dims === 2 ? rejectFrom(v, c.normal) : v);
    const flatP = (p: Vec3): Vec3 =>
      dims === 2 ? sub(p, scale(c.normal, dot(sub(p, c.origin), c.normal))) : p;

    let vel = c.vel;
    if (c.homing > 0) {
      const target = this.driver.locate(c.pos, 15, c.ignore);
      if (target) {
        const cur = norm(vel, c.forward);
        const level =
          dims === 2 ? c.normal : norm(rejectFrom(c.normal, cur), perpendicular(cur));
        vel = turnToward(vel, c.pos, target, c.homing, dt, level, flatV);
      }
    }

    if (c.pathMode === PATH_MODE.SPIRAL) {
      const side =
        dims === 2
          ? norm(cross(c.normal, c.baseDir), [0, 1, 0])
          : norm(cross(c.baseDir, c.normal), perpendicular(c.baseDir));
      const up = dims === 2 ? side : norm(cross(side, c.baseDir), c.normal);
      const w = 2 * Math.PI * 2.2;
      const amp = Math.max(2.0, c.speed * 0.35);
      const swirl =
        dims === 2
          ? scale(side, Math.cos(w * c.age) * amp)
          : addScaled(scale(side, Math.cos(w * c.age) * amp), up, Math.sin(w * c.age) * amp);
      vel = flatV(add(scale(c.baseDir, c.speed), swirl));
    } else if (c.pathMode === PATH_MODE.ORBIT) {
      const orbitR = Math.max(1.6, Math.min(4.0, c.speed * 0.14));
      const off = flatV(sub(c.pos, c.origin));
      const rLen = len(off);
      const radial = rLen > 1e-6 ? scale(off, 1 / rLen) : c.baseDir;
      const tangent = norm(cross(c.normal, radial), perpendicular(radial));
      const pull = (orbitR - rLen) * 5.0;
      vel = flatV(addScaled(scale(tangent, Math.max(4, c.speed * 0.65)), radial, pull));
    } else if (c.pathMode === PATH_MODE.PING_PONG) {
      const w = 2 * Math.PI * 1.15;
      vel = flatV(scale(c.baseDir, c.speed * Math.cos(w * c.age)));
    }

    const p1 = flatP(addScaled(c.pos, vel, dt));
    c.vel = vel;
    if (len(vel) > 1e-9) c.forward = norm(vel, c.forward);

    let curPos = c.pos;
    for (let iter = 0; iter < 6; iter++) {
      if (len(sub(p1, curPos)) <= 1e-12) {
        c.pos = p1;
        return;
      }
      const hit = this.driver.probe(curPos, p1, c.radius, c.sourceId, c.ignore);
      if (!hit || !isFiniteVec(hit.point) || !isFiniteVec(hit.normal)) {
        c.pos = p1;
        return;
      }
      const back = norm(hit.normal, scale(c.forward, -1));
      const at = flatP(addScaled(hit.point, back, c.radius + 1e-3));
      const entityId = hit.id !== undefined ? String(hit.id) : undefined;
      c.contacts.push({
        point: at,
        normal: back,
        kind: hit.kind === 'body' ? 'body' : 'surface',
        ...(entityId !== undefined ? { entityId } : {}),
      });
      if (hit.kind === 'body' && c.pierceLeft >= 1) {
        c.pierceLeft--;
        if (entityId !== undefined) c.ignore.push(entityId);
        curPos = at;
        continue;
      }
      if (hit.kind !== 'body' && c.bounceLeft >= 1) {
        c.bounceLeft--;
        c.vel = flatV(scale(addScaled(c.vel, back, -2 * dot(c.vel, back)), 0.85));
        c.baseDir = norm(c.vel, c.baseDir);
        c.forward = c.baseDir;
        c.pos = at;
        return;
      }
      c.pos = at;
      c.stopped = true;
      return;
    }
    c.pos = p1;
  }

  /**
   * Advances world physics, carriers, ripples, prunes stale dead projectile records,
   * and refreshes `this.view` by `dt` seconds.
   */
  step(dt: number): void {
    if (dt > 0) {
      this.driver.step(dt);
      this.stepCarriers(dt);
      this.time += dt;
    }
    // Prune expired ripples
    let write = 0;
    for (let i = 0; i < this.ripples.length; i++) {
      const r = this.ripples[i]!;
      if (this.time - r.t <= r.ttl) {
        this.ripples[write++] = r;
      }
    }
    this.ripples.length = write;

    // Bound dead projectileRecords history while keeping recently closed records intact
    if (this.projectileRecords.size > MAX_PROJECTILE_RECORDS) {
      for (const [id, rec] of this.projectileRecords) {
        if (!rec.alive && this.time - rec.createdAt > 5.0) {
          this.projectileRecords.delete(id);
          if (this.projectileRecords.size <= MAX_PROJECTILE_RECORDS) break;
        }
      }
    }

    this.refreshView();
  }

  /** Rebuilds `this.view` arrays from active channels for `viz/public/render.js`. */
  refreshView(): void {
    const carriers: ViewCarrier[] = [];
    const emitters: ViewEmitter[] = [];
    const modifiers: ViewModifier[] = [];
    const gates: ViewGate[] = [];

    for (const proj of this.projectiles.values()) {
      if (proj.mode === 'carrier') {
        for (const c of proj.carriers) {
          carriers.push({
            id: c.viewId,
            run: proj.runId,
            instance: 1,
            node: Number(proj.channelId),
            pos: [c.pos[0], c.pos[1], c.pos[2]],
            radius: Math.max(0.08, c.radius),
            trail: c.trail.map((p) => [p[0], p[1], p[2]] as Vec3),
            concept: proj.measure,
          });
        }
      } else if (proj.mode === 'jet' && proj.jetPos && proj.jetDir) {
        emitters.push({
          id: proj.viewId,
          run: proj.runId,
          instance: 1,
          node: Number(proj.channelId),
          pos: [proj.jetPos[0], proj.jetPos[1], proj.jetPos[2]],
          forward: [proj.jetDir[0], proj.jetDir[1], proj.jetDir[2]],
          radius: proj.jetRange ?? 8,
          coneCos: 0.94,
          parts: [{ concept: proj.measure, sign: 1 }],
          progress: clamp(proj.elapsed / Math.max(0.1, proj.duration), 0, 1),
        });
      } else if (proj.mode === 'thread' && proj.threadPos) {
        carriers.push({
          id: proj.viewId,
          run: proj.runId,
          instance: 1,
          node: Number(proj.channelId),
          pos: [proj.threadPos[0], proj.threadPos[1], proj.threadPos[2]],
          radius: 0.16,
          trail: (proj.threadTrail ?? []).map((p) => [p[0], p[1], p[2]] as Vec3),
          concept: proj.measure,
        });
      }
    }

    for (const em of this.emitters.values()) {
      emitters.push({
        id: em.viewId,
        run: em.runId,
        instance: 1,
        node: Number(em.channelId),
        pos: [em.pos[0], em.pos[1], em.pos[2]],
        forward: [em.forward[0], em.forward[1], em.forward[2]],
        radius: em.radius,
        coneCos: em.coneCos,
        parts: [{ concept: em.measure, sign: em.sign }],
        progress: em.progress,
      });
    }

    for (const mod of this.modulators.values()) {
      modifiers.push({
        id: mod.viewId,
        run: mod.runId,
        instance: 1,
        node: Number(mod.channelId),
        pos: [mod.pos[0], mod.pos[1], mod.pos[2]],
        forward: [mod.forward[0], mod.forward[1], mod.forward[2]],
        radius: mod.radius,
        coneCos: -1,
        concept: mod.conceptLabel,
        strength: mod.strength,
      });
    }

    for (const s of this.sensors.values()) {
      if (s.holdMode >= 0.5) {
        gates.push({
          id: s.viewId,
          run: s.runId,
          instance: 1,
          node: Number(s.channelId),
          pos: [s.pos[0], s.pos[1], s.pos[2]],
          forward: [s.forward[0], s.forward[1], s.forward[2]],
          radius: s.radius,
          coneCos: -1,
          trigger: s.triggerLabel,
          ready: s.ready,
        });
      }
    }

    for (const d of this.delays.values()) {
      gates.push({
        id: d.viewId,
        run: d.runId,
        instance: 1,
        node: Number(d.channelId),
        pos: [d.pos[0], d.pos[1], d.pos[2]],
        forward: [d.forward[0], d.forward[1], d.forward[2]],
        radius: Math.max(0.6, d.radius),
        coneCos: -1,
        trigger: 'delay',
        ready: d.ready,
      });
    }

    for (const p of this.periodics.values()) {
      carriers.push({
        id: p.viewId,
        run: p.runId,
        instance: 1,
        node: Number(p.channelId),
        pos: [p.pos[0], p.pos[1], p.pos[2]],
        radius: 0.14,
        concept: p.measure,
      });
    }

    this.view.carriers = carriers;
    this.view.emitters = emitters;
    this.view.modifiers = modifiers;
    this.view.gates = gates;
  }
}

/* ========================================================================= */
/* 5. Carrier Launch & Tracking Helpers                                      */
/* ========================================================================= */

function spawnCarriersForProjectile(
  world: SpatialWorldSession,
  inLoc: SpatialLocusData,
  params: readonly number[],
  extraIgnore?: string,
): CarrierInstance[] {
  const driver = world.driver;
  const speed = paramAt(params, PROJECTILE_PARAM.speed, 28);
  const gravity = paramAt(params, PROJECTILE_PARAM.gravity, 0.1);
  const radius = Math.max(0.02, paramAt(params, PROJECTILE_PARAM.radius, 0.08));
  const pierce = Math.max(0, Math.round(paramAt(params, PROJECTILE_PARAM.pierce, 0)));
  const bounce = Math.max(0, Math.round(paramAt(params, PROJECTILE_PARAM.bounce, 0)));
  const homing = Math.max(0, paramAt(params, PROJECTILE_PARAM.homing, 0));
  const yaw = paramAt(params, PROJECTILE_PARAM.yaw, 0);
  const pitch = paramAt(params, PROJECTILE_PARAM.pitch, 0);
  const pathMode = Math.round(paramAt(params, PROJECTILE_PARAM.pathMode, PATH_MODE.BALLISTIC));
  const count = Math.max(1, Math.min(16, Math.round(paramAt(params, PROJECTILE_PARAM.count, 1))));
  const spread = Math.max(0, paramAt(params, PROJECTILE_PARAM.spread, 0));

  const scope: ScopeUse = {
    concept: SPATIAL_SCOPES.ballistic,
    args: { speed, yaw, pitch, spread, fan: 0, bodyRadius: radius },
  };
  const baseIgnore: string[] = [];
  if (inLoc.entityId !== undefined && !inLoc.entityId.startsWith('proj:')) {
    baseIgnore.push(inLoc.entityId);
  }
  if (extraIgnore !== undefined && !baseIgnore.includes(extraIgnore)) {
    baseIgnore.push(extraIgnore);
  }
  const kitLocus = toKitLocus({
    ...inLoc,
    ...(baseIgnore[0] !== undefined ? { entityId: baseIgnore[0] } : { entityId: undefined }),
  });

  const out: CarrierInstance[] = [];

  for (let i = 0; i < count; i++) {
    const viewId = world.allocViewId();
    const launched = launchSpatialInstance(kitLocus, i, count, scope, driver.dims, driver.up);
    const ignore = [...baseIgnore];

    // Path 1: Native physics projectiles (Rapier 3D)
    if (driver.spawnNativeProjectile) {
      const effGravity =
        pathMode === PATH_MODE.FLOATING
          ? 0
          : pathMode === PATH_MODE.BOOMERANG
            ? gravity * 0.25
            : gravity;
      const effDamping = pathMode === PATH_MODE.FLOATING ? 0.35 : 0;
      const effPierce = pathMode === PATH_MODE.BOOMERANG ? Math.max(pierce, 2) : pierce;
      const handle = driver.spawnNativeProjectile({
        pos: launched.pos,
        vel: launched.vel,
        forward: launched.forward,
        normal: launched.normal,
        radius: launched.bodyRadius,
        gravityScale: effGravity,
        restitution: bounce > 0 ? 0.85 : 0.2,
        damping: effDamping,
        pierce: effPierce,
        bounce,
        homing,
        pathMode,
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        ignore,
        home: launched.home,
      });
      out.push({
        viewId,
        kind: 'native',
        handle,
        pos: [...launched.pos],
        vel: [...launched.vel],
        forward: [...launched.forward],
        normal: [...launched.normal],
        origin: [...launched.pos],
        baseDir: [...launched.forward],
        home: [...launched.home],
        radius: launched.bodyRadius,
        speed: len(launched.vel),
        gravityScale: effGravity,
        pierceLeft: effPierce,
        bounceLeft: bounce,
        homing,
        pathMode,
        age: 0,
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        ignore,
        trail: [[launched.pos[0], launched.pos[1], launched.pos[2]]],
        contacts: [],
        stopped: false,
      });
      continue;
    }

    // Path 2: Curved analytic/kinematic paths (SPIRAL, ORBIT, PING_PONG)
    if (
      pathMode === PATH_MODE.SPIRAL ||
      pathMode === PATH_MODE.ORBIT ||
      pathMode === PATH_MODE.PING_PONG
    ) {
      out.push({
        viewId,
        kind: 'path',
        handle: world.allocPathHandle(),
        pos: [...launched.pos],
        vel: [...launched.vel],
        forward: [...launched.forward],
        normal: [...launched.normal],
        origin: [...launched.pos],
        baseDir: [...launched.forward],
        home: [...launched.home],
        radius: launched.bodyRadius,
        speed: Math.max(1, len(launched.vel)),
        gravityScale: gravity,
        pierceLeft: pierce,
        bounceLeft: bounce,
        homing,
        pathMode,
        age: 0,
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        ignore,
        trail: [[launched.pos[0], launched.pos[1], launched.pos[2]]],
        contacts: [],
        stopped: false,
      });
      continue;
    }

    // Path 3: PhysicalCarriers kit (BALLISTIC, BOOMERANG, CHAOTIC, FLOATING)
    const modifiers: ResolvedAspect[] = [];
    const effGravity =
      pathMode === PATH_MODE.FLOATING
        ? 0
        : pathMode === PATH_MODE.BOOMERANG
          ? gravity * 0.25
          : gravity;
    modifiers.push({ concept: MOTION.gravity, value: effGravity - 1, strength: 1 });
    if (pathMode === PATH_MODE.FLOATING) {
      modifiers.push({ concept: MOTION.drag, value: 0.35, strength: 0.35 });
    }
    if (pathMode === PATH_MODE.CHAOTIC) {
      modifiers.push({ concept: MOTION.jitter, value: 8.0, strength: 1 });
    }
    if (pathMode === PATH_MODE.BOOMERANG) {
      modifiers.push({ concept: MOTION.recall, value: 4.0, strength: 1 });
    }
    const effPierce = pathMode === PATH_MODE.BOOMERANG ? Math.max(pierce, 2) : pierce;
    if (effPierce > 0) {
      modifiers.push({ concept: MOTION.pierce, value: effPierce, strength: 1 });
    }
    if (bounce > 0) {
      modifiers.push({ concept: MOTION.bounce, value: bounce, strength: 1 });
      modifiers.push({ concept: MOTION.restitution, value: 0.85, strength: 0.85 });
    }
    if (homing > 0) {
      modifiers.push({ concept: MOTION.homing, value: homing, strength: 1 });
    }

    const handle = world.carriers.launch({
      locus: kitLocus,
      index: i,
      count,
      scope,
      modifiers,
      ...(inLoc.sourceId !== undefined ? { source: inLoc.sourceId } : {}),
    });

    out.push({
      viewId,
      kind: 'kit',
      handle,
      pos: [...launched.pos],
      vel: [...launched.vel],
      forward: [...launched.forward],
      normal: [...launched.normal],
      origin: [...launched.pos],
      baseDir: [...launched.forward],
      home: [...launched.home],
      radius: launched.bodyRadius,
      speed: len(launched.vel),
      gravityScale: effGravity,
      pierceLeft: effPierce,
      bounceLeft: bounce,
      homing,
      pathMode,
      age: 0,
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      ignore,
      trail: [[launched.pos[0], launched.pos[1], launched.pos[2]]],
      contacts: [],
      stopped: false,
    });
  }

  return out;
}

function pollCarrierInstance(
  world: SpatialWorldSession,
  inst: CarrierInstance,
): NativeProjectileContact[] {
  if (inst.kind === 'native') {
    const st = world.driver.getNativeProjectileState?.(inst.handle);
    if (!st) {
      inst.stopped = true;
      return [];
    }
    inst.pos = [...st.pos];
    inst.vel = [...st.vel];
    inst.forward = [...st.forward];
    inst.normal = [...st.normal];
    inst.stopped = st.stopped;
    pushTrail(inst.trail, inst.pos);
    const out: NativeProjectileContact[] = [];
    for (const c of st.contacts) {
      if (c.kind === 'body' && !st.stopped) {
        inst.pierceLeft = Math.max(0, inst.pierceLeft - 1);
      } else if (c.kind === 'surface' && !st.stopped) {
        inst.bounceLeft = Math.max(0, inst.bounceLeft - 1);
      }
      out.push(c);
    }
    return out;
  }

  if (inst.kind === 'path') {
    pushTrail(inst.trail, inst.pos);
    return inst.contacts.splice(0);
  }

  const st = world.carriers.track(inst.handle as CarrierHandle);
  if (!st) {
    inst.stopped = true;
    return [];
  }
  inst.pos = [...st.locus.pos];
  inst.vel = [...st.locus.vel];
  inst.forward = [...st.locus.forward];
  inst.normal = [...st.locus.normal];
  inst.stopped = st.stopped;
  pushTrail(inst.trail, inst.pos);

  const contacts: NativeProjectileContact[] = [];
  for (const c of st.contacts) {
    const kind = c.detail === 'body' ? 'body' : 'surface';
    const entityId = c.locus.subject !== undefined ? String(c.locus.subject) : undefined;
    if (kind === 'body' && !st.stopped) {
      inst.pierceLeft = Math.max(0, inst.pierceLeft - 1);
    } else if (kind === 'surface' && !st.stopped) {
      inst.bounceLeft = Math.max(0, inst.bounceLeft - 1);
    }
    contacts.push({
      point: [...c.locus.pos],
      normal: scale(c.locus.forward, -1),
      kind,
      ...(entityId !== undefined ? { entityId } : {}),
    });
  }
  return contacts;
}

function centroidOfCarriers(
  carriers: readonly CarrierInstance[],
  entityId: string,
  tag?: string,
): SpatialLocusData | null {
  if (carriers.length === 0) return null;
  let active = carriers.filter((c) => !c.stopped);
  if (active.length === 0) active = [...carriers];
  let px = 0;
  let py = 0;
  let pz = 0;
  let fx = 0;
  let fy = 0;
  let fz = 0;
  for (const c of active) {
    px += c.pos[0];
    py += c.pos[1];
    pz += c.pos[2];
    fx += c.forward[0];
    fy += c.forward[1];
    fz += c.forward[2];
  }
  const n = active.length;
  const first = active[0]!;
  return {
    kind: 'spatial',
    pos: [px / n, py / n, pz / n],
    forward: norm([fx, fy, fz], first.forward),
    normal: norm(first.normal, [0, 0, 1]),
    entityId,
    ...(first.sourceId !== undefined ? { sourceId: first.sourceId } : {}),
    ...(tag !== undefined ? { tag } : {}),
  };
}

/* ========================================================================= */
/* 6. Shared Concept Execution Helpers                                       */
/* ========================================================================= */

function executeEmit(
  world: SpatialWorldSession,
  runId: number,
  channelId: ChannelId,
  measureName: string,
  params: readonly number[],
  budget: number,
  inLocusBytes: Uint8Array,
  ctx: OutChannelContext,
  dTau: number,
  isPulse: boolean,
): void {
  const key = channelKey(runId, channelId);
  const em = world.emitters.get(key);
  const inLoc = decodeSpatialLocus(inLocusBytes, world.driver);
  const signVal = paramAt(params, EMIT_PARAM.sign, 1) < 0 ? -1 : 1;

  if (em) {
    em.elapsed += dTau;
    em.pos = [...inLoc.pos];
    em.forward = [...inLoc.forward];
  }

  const elapsed = em ? em.elapsed : 0;
  const { region, coneCos, visualRadius, dirMode } = buildEmitRegion(
    inLoc,
    params,
    elapsed,
    world.driver.dims,
  );

  if (em) {
    em.radius = visualRadius;
    em.coneCos = coneCos;
    em.progress = isPulse ? 1 : clamp(em.elapsed / 1.5, 0, 1);
  }

  if (!(budget > 0)) return;

  const res = world.driver.deliverMeasure(
    measureName,
    budget,
    signVal,
    region,
    inLoc,
    dirMode,
  );
  const consumed = Math.min(budget, Math.max(0, Number.isFinite(res.absorbed) ? res.absorbed : 0));

  ctx.consume(consumed);
  world.recordAbsorbed(measureName, consumed, runId);
  world.pushPulse({
    channelId: Number(channelId),
    runId,
    kind: isPulse ? 'pulse' : 'stream',
    measure: measureName,
    concept: 'emit',
    amount: consumed,
  });

  if (consumed > 1e-6 || isPulse) {
    world.pushRipple({
      pos: inLoc.pos,
      radius: Math.min(10, visualRadius),
      ttl: isPulse ? 0.55 : 0.25,
      kind: isPulse ? 'pulse' : 'emit',
      concept: measureName,
      sign: signVal,
      ...(isPulse ? { label: signVal < 0 ? `-${measureName}` : measureName } : {}),
    });
  }
}

function executeInstantSensor(
  world: SpatialWorldSession,
  runId: number,
  channelId: ChannelId,
  measureName: string,
  params: readonly number[],
  budget: number,
  inLocusBytes: Uint8Array,
  ctx: OutChannelContext,
  isPulse: boolean,
): void {
  if (!(budget > 0)) return;
  const inLoc = decodeSpatialLocus(inLocusBytes, world.driver);
  const kind = Math.round(paramAt(params, SENSOR_PARAM.kind, SENSOR_KIND.PROXIMITY));
  const radius = Math.max(0.2, paramAt(params, SENSOR_PARAM.radius, 3.0));
  const threshold = Math.max(0, paramAt(params, SENSOR_PARAM.threshold, 1));
  const gain = clamp(paramAt(params, SENSOR_PARAM.gain, 1), 0, 1);

  const res = world.driver.senseCondition(kind, radius, threshold, inLoc);
  ctx.consume(0);
  world.pushPulse({
    channelId: Number(channelId),
    runId,
    kind: isPulse ? 'pulse' : 'stream',
    measure: measureName,
    concept: 'sensor',
    amount: 0,
  });

  if (res.triggered && gain > 0) {
    const hitLoc = res.hits?.[0] ?? inLoc;
    ctx.addMatch(encodeLocus(hitLoc), gain);
    world.pushRipple({
      pos: hitLoc.pos,
      radius: Math.min(6, radius * 0.75),
      ttl: 0.45,
      kind: 'match',
      concept: measureName,
      label: sensorKindLabel(kind),
    });
    world.pushEvent({
      run: runId,
      type: 'sensor',
      detail: `sensor(${sensorKindLabel(kind)}) matched intensity=${res.intensity.toFixed(1)}`,
    });
  }
}

function executePassThroughContact(
  world: SpatialWorldSession,
  runId: number,
  channelId: ChannelId,
  measureName: string,
  params: readonly number[],
  budget: number,
  inLocusBytes: Uint8Array,
  ctx: OutChannelContext,
  isPulse: boolean,
): void {
  ctx.consume(0);
  if (!(budget > 0)) return;

  const mode = Math.round(paramAt(params, CONTACT_PARAM.mode, CONTACT_MODE.IMPACT));
  const gain = clamp(paramAt(params, CONTACT_PARAM.gain, 1), 0, 1);
  const inLoc = decodeSpatialLocus(inLocusBytes, world.driver);
  const rec =
    inLoc.entityId !== undefined ? world.projectileRecords.get(inLoc.entityId) : undefined;

  world.pushPulse({
    channelId: Number(channelId),
    runId,
    kind: isPulse ? 'pulse' : 'stream',
    measure: measureName,
    concept: 'contact',
    amount: 0,
  });

  if (mode === CONTACT_MODE.IMPACT) {
    const didImpact =
      Boolean(rec?.hit) ||
      (rec === undefined &&
        (inLoc.tag === 'contact-body' ||
          inLoc.tag === 'contact-surface' ||
          inLoc.tag === 'impact' ||
          inLoc.entityId !== undefined));
    if (didImpact && gain > 0) {
      const targetLocus = rec?.lastHitLocus ?? inLoc;
      const encoded = encodeLocus(targetLocus);
      ctx.setOutLocus(encoded);
      ctx.addMatch(encoded, gain);
      world.pushRipple({
        pos: targetLocus.pos,
        radius: 0.9,
        ttl: 0.4,
        kind: 'match',
        concept: measureName,
        label: 'impact',
      });
    }
    return;
  }

  if (mode === CONTACT_MODE.EXPIRE) {
    if (rec !== undefined && rec.expired && !rec.hit && gain > 0) {
      const encoded = encodeLocus(inLoc);
      ctx.setOutLocus(encoded);
      ctx.addMatch(encoded, gain);
      world.pushRipple({
        pos: inLoc.pos,
        radius: 0.9,
        ttl: 0.4,
        kind: 'fire',
        concept: measureName,
        label: 'expire',
      });
    }
  }
}

/* ========================================================================= */
/* 7. Stateless Immutable 10-Callback OGMR v1.0.0 Adapter Factory            */
/* ========================================================================= */

/**
 * Builds ONE stateless immutable `Adapter<SpatialWorldSession>` usable across all 6 spatial
 * worlds and arbitrary concurrent `Execution<SpatialWorldSession>` runs.
 * Zero mutable state is captured in closures; all runtime state lives on `world`.
 */
export function createSpatialAdapter(
  ctx: Context,
  bundle: SandboxLexiconBundle,
): Adapter<SpatialWorldSession> {
  const { conceptIds, measureNames, conceptNames } = bundle;
  const mName = (id: MeasureId): string => measureNames.get(id) ?? `m#${id}`;
  const cName = (id: number): string | null =>
    id === CONCEPT_ID_NONE ? null : (conceptNames.get(id) ?? `c#${id}`);

  using ab = new AdapterBuilder<SpatialWorldSession>(ctx);

  // ---- 1. inChannelOpen (uses Core ABI entryIndex & entryCount directly) ----
  ab.setInChannelOpen((world, info, openCtx) => {
    const runId = runIdOf(world, info.sourceTag);
    const key = channelKey(runId, info.channelId);
    const measure = mName(info.measureId);
    const entryCount = Math.max(1, info.entryCount);

    let runTotal = world.runInitialBudgets.get(runId);
    if (info.entryIndex === 0 || runTotal === undefined) {
      runTotal = world.pendingInflow.get(runId) ?? 0;
      world.runInitialBudgets.set(runId, runTotal);
    }
    const share = runTotal / entryCount;
    const castDur = world.runCastDurations.get(runId) ?? 0;

    const st: InChannelState = {
      key,
      runId,
      channelId: info.channelId,
      entryIndex: info.entryIndex,
      entryCount,
      measure,
      remaining: share,
      rate: castDur > 0 ? share / castDur : Infinity,
      castDuration: castDur,
    };
    world.inChannels.set(key, st);

    const inLoc = decodeSpatialLocus(info.inLocus, world.driver);
    openCtx.setOutLocus(encodeLocus(inLoc));
  });

  // ---- 2. inChannelStep ----
  ab.setInChannelStep((world, info, inCtx) => {
    const runId = runIdOf(world, info.sourceTag);
    const key = channelKey(runId, info.channelId);
    const st = world.inChannels.get(key);
    if (!st) {
      inCtx.close();
      return;
    }

    // Guard zero-duration steps: never supply or close prematurely at dTau == 0.
    if (!(info.dTau > 0) || !(info.budget > 0)) {
      return;
    }

    if (st.remaining <= 1e-12) {
      inCtx.close();
      return;
    }

    const desired =
      st.castDuration > 0 && Number.isFinite(st.rate)
        ? Math.min(st.remaining, st.rate * info.dTau)
        : st.remaining;
    const supplyAmt = Math.min(desired, info.budget);

    if (supplyAmt > 0 && Number.isFinite(supplyAmt)) {
      inCtx.supply(supplyAmt);
      st.remaining = Math.max(0, st.remaining - supplyAmt);
      const prevPending = world.pendingInflow.get(runId) ?? 0;
      world.pendingInflow.set(runId, Math.max(0, prevPending - supplyAmt));
      world.recordInflow(st.measure, supplyAmt, runId);
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'in',
        measure: st.measure,
        concept: null,
        amount: supplyAmt,
      });
    }

    if (st.remaining <= 1e-9) {
      st.remaining = 0;
      inCtx.close();
    }
  });

  // ---- 3. inChannelClose ----
  ab.setInChannelClose((world, info) => {
    const runId = runIdOf(world, info.sourceTag);
    const key = channelKey(runId, info.channelId);
    world.inChannels.delete(key);
    let anyOpenForRun = false;
    for (const st of world.inChannels.values()) {
      if (st.runId === runId) {
        anyOpenForRun = true;
        break;
      }
    }
    if (!anyOpenForRun) {
      // Release IN-channel scheduling state; keep `runLedgers` alive until `unregisterRun(runId)`
      // because OUT channels (delay/projectile/etc.) continue settling after IN closes.
      world.pendingInflow.delete(runId);
      world.runCastDurations.delete(runId);
      world.runInitialBudgets.delete(runId);
    }
  });

  // ---- 4. outChannelOpen (conceptId !== 0 only) ----
  ab.setOutChannelOpen((world, info, openCtx) => {
    const runId = runIdOf(world, info.sourceTag);
    const key = channelKey(runId, info.channelId);
    const measure = mName(info.measureId);
    const inLoc = decodeSpatialLocus(info.inLocus, world.driver);

    world.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: 'out-open',
      measure,
      concept: cName(info.conceptId),
      amount: 0,
    });

    // ---- Concept 1: projectile (100% pure flight carrier; NEVER calls addMatch) ----
    if (info.conceptId === conceptIds.projectile) {
      const speed = paramAt(info.params, PROJECTILE_PARAM.speed, 28);
      const upkeepRate = paramAt(info.params, PROJECTILE_PARAM.upkeepRate, 6);
      const duration = Math.max(0.05, paramAt(info.params, PROJECTILE_PARAM.duration, 1.2));
      const radius = Math.max(0.02, paramAt(info.params, PROJECTILE_PARAM.radius, 0.08));
      const yaw = paramAt(info.params, PROJECTILE_PARAM.yaw, 0);
      const pitch = paramAt(info.params, PROJECTILE_PARAM.pitch, 0);
      const entityId = projectileEntityId(runId, info.channelId);
      const paramSig = makeParamSig(info.params);

      // Continuous beam / flamethrower jet when FlowKind.CONTINUOUS and upkeepRate == 0
      if (info.flowKind === FlowKind.CONTINUOUS && upkeepRate <= 0) {
        const dir = makeAimedForward(
          inLoc.forward,
          inLoc.normal,
          yaw,
          pitch,
          world.driver.dims,
          world.driver.up,
        );
        const jetRange = clamp(speed * Math.min(duration, 1.0), 4, 22);
        world.projectileRecords.set(entityId, {
          entityId,
          runId,
          channelId: info.channelId,
          alive: true,
          hit: false,
          expired: false,
          stoppedOnBody: false,
          stoppedOnSurface: false,
          pierceHitsThisTick: [],
          bounceHitsThisTick: [],
          hitCount: 0,
          bounceCount: 0,
          createdAt: world.time,
          paramSig,
        });
        const st: ProjectileChannelState = {
          key,
          entityId,
          runId,
          channelId: info.channelId,
          viewId: world.allocViewId(),
          mode: 'jet',
          measure,
          speed,
          duration,
          radius,
          upkeepRate: 0,
          yaw,
          pitch,
          elapsed: 0,
          carriers: [],
          jetPos: [...inLoc.pos],
          jetDir: dir,
          jetTip: addScaled(inLoc.pos, dir, jetRange),
          jetRange,
        };
        world.projectiles.set(key, st);
        openCtx.setOutLocus(
          encodeLocus({
            kind: 'spatial',
            pos: [...inLoc.pos],
            forward: dir,
            normal: inLoc.normal,
            entityId,
            ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
            tag: 'jet-nozzle',
          }),
        );
        world.pushEvent({
          run: runId,
          type: 'open',
          detail: `jet(${measure}) range=${jetRange.toFixed(1)}m`,
        });
        return;
      }

      // Guard contractive `proj --REST--> proj` self-loop re-entering after surface/expiry stop
      const prevRec =
        inLoc.entityId !== undefined ? world.projectileRecords.get(inLoc.entityId) : undefined;
      if (
        prevRec !== undefined &&
        !prevRec.alive &&
        prevRec.paramSig === paramSig &&
        (prevRec.stoppedOnSurface || prevRec.expired)
      ) {
        openCtx.close();
        return;
      }

      const carriers = spawnCarriersForProjectile(
        world,
        inLoc,
        info.params,
        prevRec?.lastHitLocus?.entityId,
      );
      const effBandwidth = upkeepRate > 0 ? upkeepRate : 1;
      openCtx.setBandwidth(effBandwidth);

      world.projectileRecords.set(entityId, {
        entityId,
        runId,
        channelId: info.channelId,
        alive: true,
        hit: false,
        expired: false,
        stoppedOnBody: false,
        stoppedOnSurface: false,
        pierceHitsThisTick: [],
        bounceHitsThisTick: [],
        hitCount: 0,
        bounceCount: 0,
        createdAt: world.time,
        paramSig,
      });

      const outLoc = centroidOfCarriers(carriers, entityId) ?? { ...inLoc, entityId };
      openCtx.setOutLocus(encodeLocus(outLoc));

      const st: ProjectileChannelState = {
        key,
        entityId,
        runId,
        channelId: info.channelId,
        viewId: carriers[0]?.viewId ?? world.allocViewId(),
        mode: 'carrier',
        measure,
        speed,
        duration,
        radius,
        upkeepRate: effBandwidth,
        yaw,
        pitch,
        elapsed: 0,
        carriers,
      };
      world.projectiles.set(key, st);

      world.pushRipple({
        pos: inLoc.pos,
        radius: Math.max(0.35, radius * 3),
        ttl: 0.3,
        kind: 'spawn',
        concept: measure,
      });
      world.pushEvent({
        run: runId,
        type: 'spawn',
        detail: `projectile(${measure}) x${carriers.length} speed=${speed.toFixed(1)} B=${effBandwidth.toFixed(1)}`,
      });
      return;
    }

    // ---- Concept 8: contact (standalone IMPACT / PIERCE / BOUNCE / EXPIRE gate) ----
    if (info.conceptId === conceptIds.contact) {
      const mode = Math.round(paramAt(info.params, CONTACT_PARAM.mode, CONTACT_MODE.IMPACT));
      const gain = clamp(paramAt(info.params, CONTACT_PARAM.gain, 1), 0, 1);

      if (mode === CONTACT_MODE.PIERCE || mode === CONTACT_MODE.BOUNCE) {
        // Sealed hold: accumulates parent FLOW until pierce/bounce hit unseals crisp PULSE!
        openCtx.setBandwidth(0);
      }
      openCtx.setOutLocus(encodeLocus(inLoc));
      world.contacts.set(key, {
        key,
        runId,
        channelId: info.channelId,
        viewId: world.allocViewId(),
        mode,
        gain,
        measure,
        ...(inLoc.entityId !== undefined ? { parentEntityId: inLoc.entityId } : {}),
        pos: [...inLoc.pos],
        forward: [...inLoc.forward],
      });
      return;
    }

    // ---- Concept 2: emit ----
    if (info.conceptId === conceptIds.emit) {
      const upkeepRate = paramAt(info.params, EMIT_PARAM.upkeepRate, 0);
      const signVal = paramAt(info.params, EMIT_PARAM.sign, 1) < 0 ? -1 : 1;
      if (upkeepRate > 0) {
        openCtx.setBandwidth(upkeepRate);
      }
      const { coneCos, visualRadius } = buildEmitRegion(
        inLoc,
        info.params,
        0,
        world.driver.dims,
      );
      world.emitters.set(key, {
        key,
        runId,
        channelId: info.channelId,
        viewId: world.allocViewId(),
        measure,
        sign: signVal,
        upkeepRate,
        radius: visualRadius,
        coneCos,
        pos: [...inLoc.pos],
        forward: [...inLoc.forward],
        elapsed: 0,
        progress: 0,
      });
      openCtx.setOutLocus(encodeLocus(inLoc));
      return;
    }

    // ---- Concept 3: modulate ----
    if (info.conceptId === conceptIds.modulate) {
      const kind = Math.round(paramAt(info.params, MODULATE_PARAM.kind, MOD_KIND.GRAVITY));
      const radius = Math.max(0.2, paramAt(info.params, MODULATE_PARAM.radius, 3.5));
      const strength = paramAt(info.params, MODULATE_PARAM.strength, 1);
      const upkeepRate = Math.max(0.1, paramAt(info.params, MODULATE_PARAM.upkeepRate, 20));
      const shatterRatio = clamp(paramAt(info.params, MODULATE_PARAM.shatterRatio, 0), 0, 1);

      const region: SpatialRegion = {
        center: [...inLoc.pos],
        radius,
        coneCos: -1,
        falloff: 0,
        forward: [...inLoc.forward],
        normal: [...inLoc.normal],
        dir: [1, 0, 0],
      };
      const applied = world.driver.applyModulate(kind, measure, strength, region, inLoc);
      if (!applied) {
        openCtx.close();
        return;
      }

      openCtx.setBandwidth(upkeepRate);
      openCtx.setOutLocus(encodeLocus(inLoc));
      const label = modKindLabel(kind);
      world.modulators.set(key, {
        key,
        runId,
        channelId: info.channelId,
        viewId: world.allocViewId(),
        kind,
        measure,
        strength,
        radius,
        shatterRatio,
        handle: applied.handle,
        costScale: applied.costScale,
        conceptLabel: label,
        pos: [...inLoc.pos],
        forward: [...inLoc.forward],
        elapsed: 0,
        spent: 0,
      });
      world.pushRipple({
        pos: inLoc.pos,
        radius: Math.min(8, radius),
        ttl: 0.5,
        kind: 'modulate',
        concept: label,
        label,
      });
      world.pushEvent({
        run: runId,
        type: 'modulate',
        detail: `open ${label}(${measure}) str=${strength.toFixed(2)} r=${radius.toFixed(1)}`,
      });
      return;
    }

    // ---- Concept 4: sensor ----
    if (info.conceptId === conceptIds.sensor) {
      const kind = Math.round(paramAt(info.params, SENSOR_PARAM.kind, SENSOR_KIND.PROXIMITY));
      const radius = Math.max(0.2, paramAt(info.params, SENSOR_PARAM.radius, 3.0));
      const threshold = Math.max(0, paramAt(info.params, SENSOR_PARAM.threshold, 1));
      const holdMode = paramAt(info.params, SENSOR_PARAM.holdMode, 0);
      const gain = clamp(paramAt(info.params, SENSOR_PARAM.gain, 1), 0, 1);

      if (holdMode >= 0.5) {
        openCtx.setBandwidth(0);
      }
      openCtx.setOutLocus(encodeLocus(inLoc));
      const triggerLabel = sensorKindLabel(kind);
      world.sensors.set(key, {
        key,
        runId,
        channelId: info.channelId,
        viewId: world.allocViewId(),
        kind,
        measure,
        radius,
        threshold,
        holdMode,
        gain,
        triggerLabel,
        pos: [...inLoc.pos],
        forward: [...inLoc.forward],
        ready: 0,
      });
      if (holdMode >= 0.5) {
        world.pushEvent({
          run: runId,
          type: 'sensor',
          detail: `armed gate(${triggerLabel}) r=${radius.toFixed(1)}`,
        });
      }
      return;
    }

    // ---- Concept 5: periodic ----
    if (info.conceptId === conceptIds.periodic) {
      const rate = Math.max(0.5, paramAt(info.params, PERIODIC_PARAM.rate, 30));
      const cooldown = Math.max(0.04, paramAt(info.params, PERIODIC_PARAM.cooldown, 0.35));
      const radius = Math.max(0, paramAt(info.params, PERIODIC_PARAM.radius, 2.5));
      const sweepRate = paramAt(info.params, PERIODIC_PARAM.sweepRate, 0);
      const orbitMode = paramAt(info.params, PERIODIC_PARAM.orbitMode, 0);

      openCtx.setBandwidth(rate);

      let outPos: Vec3 = [...inLoc.pos];
      let outFwd: Vec3 = [...inLoc.forward];
      if (orbitMode >= 0.5 && radius > 0) {
        const radial =
          world.driver.dims === 2
            ? norm(cross(inLoc.normal, inLoc.forward), [1, 0, 0])
            : norm(rejectFrom([1, 0, 0], inLoc.normal), perpendicular(inLoc.normal));
        outPos = addScaled(inLoc.pos, radial, radius);
        outFwd = norm(cross(inLoc.normal, radial), inLoc.forward);
      }

      openCtx.setOutLocus(
        encodeLocus({
          kind: 'spatial',
          pos: outPos,
          forward: outFwd,
          normal: inLoc.normal,
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: orbitMode >= 0.5 ? 'orbit-satellite' : 'periodic-emitter',
        }),
      );

      world.periodics.set(key, {
        key,
        runId,
        channelId: info.channelId,
        viewId: world.allocViewId(),
        measure,
        rate,
        cooldown,
        radius,
        sweepRate,
        orbitMode,
        angle: 0,
        accumDt: cooldown,
        elapsed: 0,
        pos: outPos,
        forward: outFwd,
        rng: new Rng(((runId * 0x9e3779b1) ^ Number(info.channelId)) >>> 0),
      });
      return;
    }

    // ---- Concept 6: delay ----
    if (info.conceptId === conceptIds.delay) {
      const duration = Math.max(0.02, paramAt(info.params, DELAY_PARAM.duration, 1.0));
      const radius = Math.max(0, paramAt(info.params, DELAY_PARAM.radius, 1.0));
      openCtx.setBandwidth(0);
      openCtx.setOutLocus(encodeLocus(inLoc));
      world.delays.set(key, {
        key,
        runId,
        channelId: info.channelId,
        viewId: world.allocViewId(),
        measure,
        duration,
        radius,
        elapsed: 0,
        ready: 0,
        pos: [...inLoc.pos],
        forward: [...inLoc.forward],
      });
      world.pushEvent({
        run: runId,
        type: 'delay',
        detail: `delay(${measure}) armed for ${duration.toFixed(2)}s`,
      });
      return;
    }

    // ---- Concept 7: thread (graceful spatial hopping fallback) ----
    if (info.conceptId === conceptIds.thread) {
      const hops = Math.max(1, Math.round(paramAt(info.params, THREAD_PARAM.hops, 4)));
      const hopDelay = Math.max(0.05, paramAt(info.params, THREAD_PARAM.hopDelay, 0.4));
      const rate = Math.max(12, 40 / Math.max(0.2, hops * hopDelay));
      const entityId = projectileEntityId(runId, info.channelId);
      openCtx.setBandwidth(rate);
      openCtx.setOutLocus(encodeLocus(inLoc));

      const visited: string[] = [];
      if (inLoc.sourceId !== undefined) visited.push(inLoc.sourceId);
      if (inLoc.entityId !== undefined) visited.push(inLoc.entityId);

      world.projectiles.set(key, {
        key,
        entityId,
        runId,
        channelId: info.channelId,
        viewId: world.allocViewId(),
        mode: 'thread',
        measure,
        speed: 8,
        duration: hops * hopDelay + 0.5,
        radius: 0.16,
        upkeepRate: rate,
        yaw: 0,
        pitch: 0,
        elapsed: 0,
        carriers: [],
        threadPos: [...inLoc.pos],
        threadForward: [...inLoc.forward],
        threadNormal: [...inLoc.normal],
        threadHopsLeft: hops,
        threadHopDelay: hopDelay,
        threadHopTimer: hopDelay * 0.5,
        threadTrail: [[inLoc.pos[0], inLoc.pos[1], inLoc.pos[2]]],
        threadVisited: visited,
        ...(inLoc.sourceId !== undefined ? { threadSourceId: inLoc.sourceId } : {}),
      });
    }
  });

  // ---- 5. outChannelPulse (instantaneous PULSE with B_eff=+Inf & discrete OUT(NONE)) ----
  ab.setOutChannelPulse((world, info, outCtx) => {
    const runId = runIdOf(world, info.sourceTag);
    const measure = mName(info.measureId);

    if (info.conceptId === CONCEPT_ID_NONE || outCtx === null) {
      world.recordUnhandled(measure, info.budget, runId);
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'unhandled',
        measure,
        concept: null,
        amount: info.budget,
      });
      if (info.budget > 1e-4) {
        const loc = decodeSpatialLocus(
          info.outLocus.byteLength > 0 ? info.outLocus : info.inLocus,
          world.driver,
        );
        world.pushRipple({
          pos: loc.pos,
          radius: 0.45,
          ttl: 0.35,
          kind: 'rest',
          concept: 'unhandled',
        });
      }
      return;
    }

    if (info.conceptId === conceptIds.emit) {
      executeEmit(
        world,
        runId,
        info.channelId,
        measure,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        0,
        true,
      );
      return;
    }

    if (info.conceptId === conceptIds.contact) {
      executePassThroughContact(
        world,
        runId,
        info.channelId,
        measure,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        true,
      );
      return;
    }

    if (info.conceptId === conceptIds.sensor) {
      executeInstantSensor(
        world,
        runId,
        info.channelId,
        measure,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        true,
      );
      return;
    }

    const loc = decodeSpatialLocus(info.inLocus, world.driver);
    const region: SpatialRegion = {
      center: [...loc.pos],
      radius: 1.5,
      coneCos: -1,
      falloff: 1,
      forward: [...loc.forward],
      normal: [...loc.normal],
      dir: [1, 0, 0],
    };
    const res = world.driver.deliverMeasure(measure, info.budget, 1, region, loc, DIR_MODE.RADIAL);
    const consumed = Math.min(info.budget, Math.max(0, Number.isFinite(res.absorbed) ? res.absorbed : 0));
    outCtx.consume(consumed);
    world.recordAbsorbed(measure, consumed, runId);
  });

  // ---- 6. outChannelStream (CONTINUOUS, PULSE with finite B_eff, & continuous OUT(NONE)) ----
  ab.setOutChannelStream((world, info, outCtx) => {
    const runId = runIdOf(world, info.sourceTag);
    const key = channelKey(runId, info.channelId);
    const measure = mName(info.measureId);

    if (info.conceptId === CONCEPT_ID_NONE || outCtx === null) {
      world.recordUnhandled(measure, info.budget, runId);
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'unhandled',
        measure,
        concept: null,
        amount: info.budget,
      });
      if (info.budget > 1e-3) {
        const loc = decodeSpatialLocus(
          info.outLocus.byteLength > 0 ? info.outLocus : info.inLocus,
          world.driver,
        );
        world.pushRipple({
          pos: loc.pos,
          radius: 0.4,
          ttl: 0.28,
          kind: 'rest',
          concept: 'unhandled',
        });
      }
      return;
    }

    // ---- Concept 1: projectile (NEVER calls addMatch!) & Concept 7: spatial thread ----
    if (info.conceptId === conceptIds.projectile || info.conceptId === conceptIds.thread) {
      const proj = world.projectiles.get(key);
      if (!proj) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }

      // Submode A: Continuous flame-jet / beam (`FlowKind.CONTINUOUS` + `upkeepRate == 0`)
      if (proj.mode === 'jet') {
        proj.elapsed += info.dTau;
        const rec = world.projectileRecords.get(proj.entityId);
        if (rec) {
          rec.pierceHitsThisTick.length = 0;
          rec.bounceHitsThisTick.length = 0;
        }
        if (!(info.budget > 0)) return;
        const inLoc = decodeSpatialLocus(info.inLocus, world.driver);
        const dir = makeAimedForward(
          inLoc.forward,
          inLoc.normal,
          proj.yaw,
          proj.pitch,
          world.driver.dims,
          world.driver.up,
        );
        const maxRange = proj.jetRange ?? clamp(proj.speed, 4, 22);
        const end = addScaled(inLoc.pos, dir, maxRange);
        const ignore =
          inLoc.entityId !== undefined && !inLoc.entityId.startsWith('proj:')
            ? [inLoc.entityId]
            : undefined;
        const hit = world.driver.probe(
          inLoc.pos,
          end,
          Math.max(0.16, proj.radius),
          inLoc.sourceId,
          ignore,
        );
        const tipPos: Vec3 = hit ? [...hit.point] : end;
        const reach = Math.max(0.5, dist(inLoc.pos, tipPos));
        proj.jetPos = [...inLoc.pos];
        proj.jetDir = dir;
        proj.jetTip = tipPos;
        proj.jetRange = reach;

        const width = Math.max(1.0, proj.radius * 3.0);
        const jetLen = reach + Math.max(1.0, proj.radius * 2.5);
        const jetRegion: SpatialRegion = {
          center: [...inLoc.pos],
          radius: jetLen,
          coneCos: -1,
          falloff: 0.35,
          forward: dir,
          normal: inLoc.normal,
          dir: [0, 1, 0],
          shape: {
            concept: SPATIAL_SCOPES.line,
            args: { radius: jetLen, width, falloff: 0.35 },
          },
        };
        const hitEntityId = hit?.id !== undefined ? String(hit.id) : undefined;
        const hitLocus: SpatialLocusData = {
          kind: 'spatial',
          pos: tipPos,
          forward: dir,
          normal: hit ? norm(hit.normal, inLoc.normal) : inLoc.normal,
          ...(hitEntityId !== undefined ? { entityId: hitEntityId } : {}),
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: 'jet-tip',
        };
        if (rec && hit) {
          rec.hit = true;
          rec.hitCount++;
          rec.lastHitLocus = hitLocus;
          if (hit.kind === 'body') {
            rec.lastBodyHitLocus = hitLocus;
          } else {
            rec.lastSurfaceHitLocus = hitLocus;
          }
        }

        outCtx.setOutLocus(
          encodeLocus({
            ...hitLocus,
            entityId: proj.entityId,
          }),
        );

        const res = world.driver.deliverMeasure(
          measure,
          info.budget,
          1,
          jetRegion,
          hitLocus,
          DIR_MODE.FORWARD,
        );
        const consumed = Math.min(
          info.budget,
          Math.max(0, Number.isFinite(res.absorbed) ? res.absorbed : 0),
        );
        outCtx.consume(consumed);
        world.recordAbsorbed(measure, consumed, runId);
        world.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure,
          concept: 'projectile',
          amount: consumed,
        });
        world.pushRipple({
          pos: tipPos,
          radius: Math.max(0.5, proj.radius * 2.5),
          ttl: 0.22,
          kind: hit ? 'contact' : 'emit',
          concept: measure,
        });
        return;
      }

      // Submode B: Graceful spatial `thread` hop fallback
      if (proj.mode === 'thread') {
        if (!(info.dTau > 0)) return;
        proj.elapsed += info.dTau;
        proj.threadHopTimer = (proj.threadHopTimer ?? 0) + info.dTau;
        const hopDelay = proj.threadHopDelay ?? 0.4;
        let hopsLeft = proj.threadHopsLeft ?? 0;
        let pos = proj.threadPos ?? [0, 0, 0];
        let fwd = proj.threadForward ?? [1, 0, 0];
        const nrm = proj.threadNormal ?? [0, 0, 1];
        const visited = proj.threadVisited ?? [];
        const trail = proj.threadTrail ?? [];

        let hopped = false;
        while (proj.threadHopTimer >= hopDelay && hopsLeft > 0) {
          proj.threadHopTimer -= hopDelay;
          hopsLeft--;
          const target = world.driver.locate(pos, 12, visited);
          if (target) {
            const dVec = sub(target, pos);
            fwd = norm(dVec, fwd);
            pos = [...target];
          } else {
            pos = addScaled(pos, fwd, 2.5);
          }
          pushTrail(trail, pos);
          hopped = true;
        }
        proj.threadHopsLeft = hopsLeft;
        proj.threadPos = pos;
        proj.threadForward = fwd;

        const curLoc: SpatialLocusData = {
          kind: 'spatial',
          pos: [...pos],
          forward: fwd,
          normal: nrm,
          ...(proj.threadSourceId !== undefined ? { sourceId: proj.threadSourceId } : {}),
          tag: 'spatial-thread',
        };
        outCtx.setOutLocus(encodeLocus(curLoc));

        if (hopped) {
          outCtx.consume(0);
          outCtx.addMatch(encodeLocus(curLoc), 0.7);
          world.pushRipple({
            pos,
            radius: 0.9,
            ttl: 0.4,
            kind: 'match',
            concept: measure,
          });
        } else {
          const upkeep = Math.min(info.budget, info.budget * 0.1);
          outCtx.consume(upkeep);
          world.recordAbsorbed(measure, upkeep, runId);
        }

        if (hopsLeft <= 0) {
          outCtx.close();
        }
        return;
      }

      // Submode C: Pure Ballistic / Curved Flying Carrier(s) — NEVER calls addMatch!
      if (!(info.dTau > 0)) {
        return;
      }

      proj.elapsed += info.dTau;

      const rec = world.projectileRecords.get(proj.entityId);
      if (rec) {
        rec.pierceHitsThisTick.length = 0;
        rec.bounceHitsThisTick.length = 0;
      }

      const tickContacts: Array<{
        contact: NativeProjectileContact;
        inst: CarrierInstance;
        hitLoc: SpatialLocusData;
      }> = [];
      let allStopped = proj.carriers.length > 0;
      for (const inst of proj.carriers) {
        const contacts = pollCarrierInstance(world, inst);
        for (const contact of contacts) {
          const hitLoc: SpatialLocusData = {
            kind: 'spatial',
            pos: [...contact.point],
            forward: [...inst.forward],
            normal: [...contact.normal],
            ...(contact.entityId !== undefined ? { entityId: contact.entityId } : {}),
            ...(inst.sourceId !== undefined ? { sourceId: inst.sourceId } : {}),
            tag: contact.kind === 'body' ? 'contact-body' : 'contact-surface',
          };
          tickContacts.push({ contact, inst, hitLoc });
          if (rec) {
            if (contact.kind === 'body') {
              rec.hitCount++;
              rec.pierceHitsThisTick.push(hitLoc);
              rec.lastBodyHitLocus = hitLoc;
            } else {
              rec.bounceCount++;
              rec.bounceHitsThisTick.push(hitLoc);
              rec.lastSurfaceHitLocus = hitLoc;
            }
            rec.lastHitLocus = hitLoc;
          }
          world.pushRipple({
            pos: contact.point,
            radius: inst.stopped ? 0.85 : 0.65,
            ttl: inst.stopped ? 0.42 : 0.32,
            kind: 'contact',
            concept: measure,
          });
        }
        if (!inst.stopped) {
          allStopped = false;
        }
      }

      const expired = proj.elapsed >= proj.duration;

      if (allStopped || expired) {
        if (tickContacts.length > 0) {
          const first = tickContacts[0]!;
          if (rec) {
            rec.hit = true;
            rec.stoppedOnBody = tickContacts.some((tc) => tc.contact.kind === 'body');
            rec.stoppedOnSurface = tickContacts.every((tc) => tc.contact.kind === 'surface');
            rec.lastHitLocus = first.hitLoc;
          }
          // OutLocus carries the exact impact position AND `proj.entityId` so BOTH:
          // - plain `proj --REST--> burst` explodes right at impact (0% MatchSpill!)
          // - `proj --REST--> contact(IMPACT)` finds `rec` and forwards `rec.lastHitLocus`!
          outCtx.setOutLocus(
            encodeLocus({
              kind: 'spatial',
              pos: [...first.hitLoc.pos],
              forward: [...first.hitLoc.forward],
              normal: [...first.hitLoc.normal],
              entityId: proj.entityId,
              ...(first.hitLoc.sourceId !== undefined ? { sourceId: first.hitLoc.sourceId } : {}),
              tag: first.hitLoc.tag ?? 'impact',
            }),
          );
        } else {
          if (rec) {
            rec.expired = true;
          }
          const endLoc = centroidOfCarriers(proj.carriers, proj.entityId, 'expire');
          if (endLoc) {
            outCtx.setOutLocus(encodeLocus(endLoc));
          }
        }
        // Unseal 100% of remaining payload cleanly down REST — NEVER call addMatch!
        outCtx.consume(0);
        outCtx.close();
        return;
      }

      // Open flight (including mid-flight pierces & bounces): update live outLocus & pay upkeep.
      const centerLoc = centroidOfCarriers(proj.carriers, proj.entityId);
      if (centerLoc) {
        outCtx.setOutLocus(encodeLocus(centerLoc));
      }
      const upkeep = Math.min(info.budget, Math.max(0, info.budget));
      outCtx.consume(upkeep);
      world.recordAbsorbed(measure, upkeep, runId);
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept: 'projectile',
        amount: upkeep,
      });
      return;
    }

    // ---- Concept 8: contact ----
    if (info.conceptId === conceptIds.contact) {
      const c = world.contacts.get(key);
      const mode = c ? c.mode : Math.round(paramAt(info.params, CONTACT_PARAM.mode, CONTACT_MODE.IMPACT));
      const gain = c ? c.gain : clamp(paramAt(info.params, CONTACT_PARAM.gain, 1), 0, 1);

      if (mode === CONTACT_MODE.IMPACT || mode === CONTACT_MODE.EXPIRE) {
        executePassThroughContact(
          world,
          runId,
          info.channelId,
          measure,
          info.params,
          info.budget,
          info.inLocus,
          outCtx,
          false,
        );
        return;
      }

      // Sealed hold (`PIERCE` / `BOUNCE`, `B_eff == 0`): observe parent ProjectileRecord!
      const inLoc = decodeSpatialLocus(info.inLocus, world.driver);
      const parentId = c?.parentEntityId ?? inLoc.entityId;
      const rec = parentId !== undefined ? world.projectileRecords.get(parentId) : undefined;

      let hits: readonly SpatialLocusData[] = [];
      if (rec) {
        if (mode === CONTACT_MODE.PIERCE) {
          hits = rec.pierceHitsThisTick;
          if (hits.length === 0 && !rec.alive && rec.stoppedOnBody && rec.lastBodyHitLocus) {
            hits = [rec.lastBodyHitLocus];
          }
        } else {
          hits = rec.bounceHitsThisTick;
          if (hits.length === 0 && !rec.alive && rec.stoppedOnSurface && rec.lastSurfaceHitLocus) {
            hits = [rec.lastSurfaceHitLocus];
          }
        }
      }

      if (hits.length > 0) {
        outCtx.consume(0);
        outCtx.setOutLocus(encodeLocus(hits[0]!));
        if (gain > 0) {
          const perHit = gain / hits.length;
          for (const h of hits) {
            outCtx.addMatch(encodeLocus(h), perHit);
          }
        }
        outCtx.close();
        world.pushRipple({
          pos: hits[0]!.pos,
          radius: 0.85,
          ttl: 0.38,
          kind: 'match',
          concept: measure,
          label: contactModeLabel(mode),
        });
        world.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure,
          concept: 'contact',
          amount: 0,
        });
        return;
      }

      // Parent projectile ended with no pending pierce/bounce: close cleanly so sealed energy drains!
      if (!rec || !rec.alive) {
        outCtx.consume(0);
        outCtx.close();
      }
      return;
    }

    // ---- Concept 2: emit (sustained or continuous stream) ----
    if (info.conceptId === conceptIds.emit) {
      executeEmit(
        world,
        runId,
        info.channelId,
        measure,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        info.dTau,
        false,
      );
      return;
    }

    // ---- Concept 3: modulate ----
    if (info.conceptId === conceptIds.modulate) {
      const mod = world.modulators.get(key);
      if (!mod) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      mod.elapsed += info.dTau;
      const inLoc = decodeSpatialLocus(info.inLocus, world.driver);
      if (dist(inLoc.pos, mod.pos) > 0.02) {
        mod.pos = [...inLoc.pos];
        mod.forward = [...inLoc.forward];
        world.driver.moveModulate?.(mod.handle, inLoc);
        outCtx.setOutLocus(encodeLocus(inLoc));
      }

      if (
        world.shatterRequested ||
        (mod.kind === MOD_KIND.SHIELD &&
          mod.shatterRatio > 0 &&
          mod.elapsed > 0.25 &&
          world.driver.senseCondition(SENSOR_KIND.PROXIMITY, mod.radius, 1, inLoc).triggered)
      ) {
        world.shatterRequested = false;
        outCtx.consume(0);
        outCtx.close();
        world.pushRipple({
          pos: mod.pos,
          radius: mod.radius * 1.15,
          ttl: 0.5,
          kind: 'fire',
          concept: 'shield',
          label: 'shatter',
        });
        world.pushEvent({
          run: runId,
          type: 'modulate',
          detail: `${mod.conceptLabel} shattered -> unsealed recoil`,
        });
        return;
      }

      const upkeep = Math.min(info.budget, Math.max(0, info.budget));
      outCtx.consume(upkeep);
      mod.spent += upkeep;
      world.recordAbsorbed(measure, upkeep, runId);
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept: 'modulate',
        amount: upkeep,
      });
      return;
    }

    // ---- Concept 4: sensor ----
    if (info.conceptId === conceptIds.sensor) {
      const s = world.sensors.get(key);
      if (!s) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      if (s.holdMode < 0.5) {
        executeInstantSensor(
          world,
          runId,
          info.channelId,
          measure,
          info.params,
          info.budget,
          info.inLocus,
          outCtx,
          false,
        );
        return;
      }

      const outLoc = decodeSpatialLocus(
        info.outLocus.byteLength > 0 ? info.outLocus : info.inLocus,
        world.driver,
      );
      s.pos = [...outLoc.pos];
      s.forward = [...outLoc.forward];
      const res = world.driver.senseCondition(s.kind, s.radius, s.threshold, outLoc);
      s.ready = clamp(res.intensity / Math.max(1e-6, s.threshold), 0, 1);

      if (res.triggered) {
        const hitLoc = res.hits?.[0] ?? outLoc;
        outCtx.setOutLocus(encodeLocus(hitLoc));
        outCtx.consume(0);
        if (s.gain > 0) {
          outCtx.addMatch(encodeLocus(hitLoc), s.gain);
        }
        outCtx.close();
        world.pushRipple({
          pos: hitLoc.pos,
          radius: Math.min(7, s.radius),
          ttl: 0.55,
          kind: 'fire',
          concept: measure,
          label: `${s.triggerLabel}!`,
        });
        world.pushEvent({
          run: runId,
          type: 'sensor',
          detail: `armed gate(${s.triggerLabel}) triggered`,
        });
      }
      return;
    }

    // ---- Concept 5: periodic ----
    if (info.conceptId === conceptIds.periodic) {
      const p = world.periodics.get(key);
      if (!p) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      const inLoc = decodeSpatialLocus(info.inLocus, world.driver);
      p.elapsed += info.dTau;
      p.angle += p.sweepRate * info.dTau;
      p.accumDt += info.dTau;

      let outPos: Vec3 = [...inLoc.pos];
      let outFwd: Vec3 = [...inLoc.forward];
      if (p.orbitMode >= 0.5 && p.radius > 0) {
        const nrm = norm(inLoc.normal, [0, 0, 1]);
        const baseRadial = norm(rejectFrom([1, 0, 0], nrm), perpendicular(nrm));
        const radial = norm(rotate(baseRadial, nrm, p.angle), baseRadial);
        outPos = addScaled(inLoc.pos, radial, p.radius);
        outFwd = norm(cross(nrm, radial), inLoc.forward);
      } else if (p.sweepRate !== 0) {
        outFwd = norm(rotate(inLoc.forward, inLoc.normal, p.angle), inLoc.forward);
      } else if (p.radius > 0) {
        const a = p.rng.next() * Math.PI * 2;
        const rOff = p.radius * 0.3 * Math.sqrt(p.rng.next());
        const nrm = norm(inLoc.normal, [0, 0, 1]);
        const uAxis = norm(rejectFrom([1, 0, 0], nrm), perpendicular(nrm));
        const vAxis = norm(cross(nrm, uAxis), perpendicular(uAxis));
        outPos = addScaled(addScaled(inLoc.pos, uAxis, Math.cos(a) * rOff), vAxis, Math.sin(a) * rOff);
      }

      p.pos = outPos;
      p.forward = outFwd;
      const outLoc: SpatialLocusData = {
        kind: 'spatial',
        pos: outPos,
        forward: outFwd,
        normal: inLoc.normal,
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        tag: p.orbitMode >= 0.5 ? 'orbit-satellite' : 'periodic-pulse',
      };
      outCtx.setOutLocus(encodeLocus(outLoc));

      if (!(info.budget > 0)) return;

      if (p.accumDt >= p.cooldown) {
        p.accumDt = p.accumDt % p.cooldown;
        outCtx.consume(0);
        outCtx.addMatch(encodeLocus(outLoc), 1.0);
        world.pushRipple({
          pos: outPos,
          radius: 0.7,
          ttl: 0.35,
          kind: 'pulse',
          concept: measure,
        });
        world.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure,
          concept: 'periodic',
          amount: info.budget,
        });
      } else {
        const upkeep = Math.min(info.budget, info.budget * 0.05);
        outCtx.consume(upkeep);
        world.recordAbsorbed(measure, upkeep, runId);
      }
      return;
    }

    // ---- Concept 6: delay ----
    if (info.conceptId === conceptIds.delay) {
      const d = world.delays.get(key);
      if (!d) {
        outCtx.close();
        return;
      }
      d.elapsed += info.dTau;
      d.ready = clamp(d.elapsed / d.duration, 0, 1);
      if (d.elapsed >= d.duration) {
        outCtx.close();
        world.pushRipple({
          pos: d.pos,
          radius: Math.max(0.8, d.radius),
          ttl: 0.45,
          kind: 'fire',
          concept: measure,
          label: 'delay',
        });
        world.pushEvent({
          run: runId,
          type: 'delay',
          detail: `delay(${measure}) fired after ${d.elapsed.toFixed(2)}s`,
        });
      }
    }
  });

  // ---- 7. outChannelClose (strict 1:1 with outChannelOpen; never called for OUT(NONE)) ----
  ab.setOutChannelClose((world, info) => {
    const runId = runIdOf(world, info.sourceTag);
    const key = channelKey(runId, info.channelId);
    const measure = mName(info.measureId);

    world.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: 'close',
      measure,
      concept: cName(info.conceptId),
      amount: 0,
    });

    if (info.conceptId === conceptIds.projectile || info.conceptId === conceptIds.thread) {
      const proj = world.projectiles.get(key);
      if (proj) {
        const rec = world.projectileRecords.get(proj.entityId);
        if (rec) {
          rec.alive = false;
        }
        for (const inst of proj.carriers) {
          world.releaseCarrierInstance(inst);
        }
        world.projectiles.delete(key);
      }
      return;
    }

    if (info.conceptId === conceptIds.contact) {
      world.contacts.delete(key);
      return;
    }

    if (info.conceptId === conceptIds.emit) {
      world.emitters.delete(key);
      return;
    }

    if (info.conceptId === conceptIds.modulate) {
      const mod = world.modulators.get(key);
      if (mod) {
        world.driver.revokeModulate(mod.handle);
        world.modulators.delete(key);
        world.pushEvent({
          run: runId,
          type: 'modulate',
          detail: `revoked ${mod.conceptLabel} (reason=${info.reason})`,
        });
      }
      return;
    }

    if (info.conceptId === conceptIds.sensor) {
      world.sensors.delete(key);
      return;
    }

    if (info.conceptId === conceptIds.periodic) {
      world.periodics.delete(key);
      return;
    }

    if (info.conceptId === conceptIds.delay) {
      world.delays.delete(key);
    }
  });

  // ---- 8. mergeLoci ----
  ab.setMergeLoci((_world, entries: readonly LocusMergeEntry[], sink) => {
    const decoded: Array<{ locus: SpatialLocusData; weight: number }> = [];
    for (const entry of entries) {
      if (!(entry.weight > 0) || !Number.isFinite(entry.weight)) continue;
      const loc = decodeLocus(entry.locus);
      if (isSpatialLocus(loc)) {
        decoded.push({ locus: loc, weight: entry.weight });
      }
    }
    if (decoded.length === 0) return false;
    const merged = mergeSpatialLociWeighted(decoded);
    sink.write(encodeLocus(merged));
    return true;
  });

  // ---- 9. diagnostic (uses Core ABI diag.sourceTag for exact per-run attribution) ----
  ab.setDiagnostic((world, diag: DiagnosticInfo) => {
    world.ledger.diagnostics++;
    const runId = diag.sourceTag !== 0n ? Number(diag.sourceTag) : world.activeRunId;
    world.pushEvent({
      run: runId,
      type: 'diagnostic',
      detail: `code=${diag.code} ch=${diag.channelId} reported=${diag.reported} clamped=${diag.clamped}`,
    });
  });

  // ---- 10. cancelResidual (Core-authoritative exact per-measure cancel drain) ----
  ab.setCancelResidual((world, info: CancelResidualInfo) => {
    if (!(info.amount > 0) || !Number.isFinite(info.amount)) return;
    const measureName = mName(info.measureId);
    const runId = runIdOf(world, info.sourceTag);
    world.recordCancelResidual(measureName, info.amount, runId);

    const loc = decodeLocus(info.locus);
    if (isSpatialLocus(loc) && info.amount > 1e-6) {
      world.pushRipple({
        pos: loc.pos,
        radius: 0.55,
        ttl: 0.4,
        kind: 'rest',
        concept: measureName,
        label: 'cancel',
      });
    }
    world.pushEvent({
      run: runId,
      type: 'cancel-residual',
      detail: `cancel-residual(${measureName})=${info.amount.toFixed(4)}`,
    });
  });

  return ab.build();
}
