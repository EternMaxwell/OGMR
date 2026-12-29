/**
 * Pure 0D OGMR v1.0.0 World-Adapter for `SocialWorld` (`worlds/social/adapter.ts`).
 *
 * ZERO spatial coordinates, vectors, or layout hints are read or produced anywhere
 * in this adapter. Every locus is a pure 0D `SocialLocusData` (`actorId`, optional
 * `fromActor` / `topic`) encoded via `kits/locus.ts`.
 *
 * Architecture:
 * - `createSocialAdapter(ctx, bundle)` builds ONE stateless immutable
 *   `Adapter<SocialSession>` using all 9 OGMR v1.0.0 callbacks (`inChannelOpen`,
 *   `inChannelStep`, `inChannelClose`, `outChannelOpen`, `outChannelPulse`,
 *   `outChannelStream`, `outChannelClose`, `mergeLoci`, `diagnostic`).
 * - Grounds all 7 sandbox concepts (`thread`, `projectile` fallback, `emit`,
 *   `modulate`, `sensor`, `periodic`, `delay`) plus pure 0D graph `mergeLoci`.
 * - Tracks exact open-system conservation (`inflow`, `absorbed`, `unhandled`,
 *   `diagnostics`) and live UI telemetry (`view`, `ripples`, `events`, `pulses`).
 */
import {
  Adapter,
  AdapterBuilder,
  CloseReason,
  CONCEPT_ID_NONE,
  Context,
  FlowKind,
  type ChannelId,
  type DiagnosticInfo,
  type LocusMergeEntry,
  type MeasureId,
  type OutChannelContext,
} from '../../../../bindings/node/src/index.ts';
import {
  CONTACT_MODE,
  CONTACT_PARAM,
  DELAY_PARAM,
  EMIT_PARAM,
  MOD_KIND,
  MODULATE_PARAM,
  PERIODIC_PARAM,
  PROJECTILE_PARAM,
  SENSOR_KIND,
  SENSOR_PARAM,
  SHAPE,
  THREAD_PARAM,
  THREAD_SCOPE,
  type SandboxLexicon,
  type SandboxMeasureName,
} from '../../presets/lexicon.ts';
import {
  decodeLocus,
  encodeLocus,
  isSocialLocus,
  type SocialLocusData,
} from '../../kits/locus.ts';
import { clamp, Rng } from '../../kits/util.ts';
import type { SocialActor, SocialWorld } from './world.ts';

/* ========================================================================= */
/* 1. Shared Telemetry & Ledger Structural Types                             */
/* ========================================================================= */

export type SandboxLexiconBundle = SandboxLexicon;
export type Point3 = readonly [number, number, number];

export interface ViewCarrier {
  id: number;
  run: number;
  instance: number;
  node: number;
  pos?: Point3;
  actorId?: string;
  radius: number;
  trail?: Point3[];
  concept?: string;
}

export interface ViewEmitter {
  id: number;
  run: number;
  instance: number;
  node: number;
  pos?: Point3;
  forward?: Point3;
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
  pos?: Point3;
  forward?: Point3;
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
  pos?: Point3;
  forward?: Point3;
  actorId?: string;
  radius: number;
  coneCos: number;
  trigger: string;
  ready: number;
}

export interface ViewJoin {
  id: number;
  run: number;
  pos?: Point3;
  actorId?: string;
}

export interface LiveWorldView {
  carriers: ViewCarrier[];
  emitters: ViewEmitter[];
  modifiers: ViewModifier[];
  gates: ViewGate[];
  joins?: ViewJoin[];
}

export type WorldRippleKind =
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

export interface WorldRipple {
  t: number;
  ttl: number;
  pos?: Point3;
  actorId?: string;
  radius: number;
  kind: WorldRippleKind;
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
  actorId?: string;
}

export interface ChannelPulse {
  channelId: number;
  runId: number;
  kind: 'in' | 'out-open' | 'pulse' | 'stream' | 'close' | 'unhandled';
  measure: string;
  concept: string | null;
  amount: number;
}

export interface CompSum {
  sum: number;
  comp: number;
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

export interface LedgerTotals {
  inflow: Record<string, number>;
  absorbed: Record<string, number>;
  unhandled: Record<string, number>;
  held?: number;
  cancelled?: number;
  cancelledByMeasure?: Record<string, number>;
  diagnostics: number;
  maxImbalance?: number;
}

interface RunLedgerBucket {
  inflow: CompSum;
  absorbed: CompSum;
  unhandled: CompSum;
  cancelled: CompSum;
}

/* ========================================================================= */
/* 2. Social Signal Mapping & 0D Scope Resolution                            */
/* ========================================================================= */

type SocialSignalKey = 'attention' | 'trust' | 'fear' | 'rumor' | 'reputation' | 'influence';

interface SignalSpec {
  readonly key: SocialSignalKey;
  readonly min: number;
  readonly max: number;
  /** Default polarity adjustment when bridging cross-domain measures. */
  readonly polarity?: 1 | -1;
}

const SIGNAL_SPECS: Record<SocialSignalKey, { min: number; max: number }> = {
  attention: { min: 0, max: 200 },
  trust: { min: -100, max: 100 },
  fear: { min: 0, max: 200 },
  rumor: { min: 0, max: 200 },
  reputation: { min: -100, max: 100 },
  influence: { min: 0, max: 200 },
};

/**
 * Maps every `ogmr.sandbox.v1` measure cleanly into a 0D `SocialWorld` signal
 * so native social graphs and cross-domain physical/occult graphs both produce
 * faithful social state deltas.
 */
function mapMeasureToSocialSignal(name: SandboxMeasureName | string): SignalSpec {
  switch (name) {
    case 'attention':
    case 'mana':
    case 'alcohol':
    case 'liquid':
    case 'granular':
    case 'oil':
    case 'slime':
    case 'creature':
      return { key: 'attention', ...SIGNAL_SPECS.attention };
    case 'trust':
    case 'healing':
    case 'vitality':
    case 'cohesion':
    case 'solid':
      return { key: 'trust', ...SIGNAL_SPECS.trust };
    case 'reputation':
    case 'radiance':
    case 'shield':
    case 'frost':
      return { key: 'reputation', ...SIGNAL_SPECS.reputation };
    case 'influence':
      return { key: 'influence', ...SIGNAL_SPECS.influence };
    case 'rumor':
    case 'omen':
    case 'spirit':
    case 'resonance':
    case 'transmute':
    case 'teleport':
      return { key: 'rumor', ...SIGNAL_SPECS.rumor };
    case 'fear':
    case 'heat':
    case 'curse':
    case 'corruption':
    case 'lava':
    case 'acid':
    case 'poison':
    case 'blood':
    case 'electricity':
    case 'kinetic':
    default:
      return { key: 'fear', ...SIGNAL_SPECS.fear };
  }
}

type SocialScopeKind = 'direct' | 'hops' | 'faction' | 'broadcast';

function resolveSocialActors(
  world: SocialWorld,
  actorId: string,
  scope: SocialScopeKind,
  opts: { depth?: number; decay?: number; affinity?: number } = {},
): Array<{ actor: SocialActor; w: number }> {
  const start = world.actor(actorId) ?? world.actorList()[0];
  if (!start) return [];

  if (scope === 'broadcast') {
    return world.actorList().map((actor) => ({
      actor,
      w: actor.id === start.id ? 1 : 0.7,
    }));
  }

  if (scope === 'faction') {
    const affinity = clamp(opts.affinity ?? 0.5, 0, 1);
    return world.actorList().flatMap((actor) => {
      if (actor.faction === start.faction) return [{ actor, w: 1 }];
      if (affinity < 0.45) {
        const edge = world.neighbors(start.id).find((n) => n.actor.id === actor.id);
        if (edge && edge.trust >= affinity) {
          return [{ actor, w: (1 - affinity) * edge.trust }];
        }
      }
      return [];
    });
  }

  if (scope === 'hops') {
    const maxDepth = Math.max(0, Math.round(opts.depth ?? 1));
    const decay = clamp(opts.decay ?? 0.6, 0.1, 1);
    const best = new Map<string, number>([[start.id, 1]]);
    const queue: Array<{ id: string; depth: number; weight: number }> = [
      { id: start.id, depth: 0, weight: 1 },
    ];
    while (queue.length > 0) {
      const cur = queue.shift()!;
      if (cur.depth >= maxDepth) continue;
      for (const n of world.neighbors(cur.id)) {
        const nw = cur.weight * decay * Math.max(0.2, n.trust);
        if (nw > (best.get(n.actor.id) ?? 0)) {
          best.set(n.actor.id, nw);
          queue.push({ id: n.actor.id, depth: cur.depth + 1, weight: nw });
        }
      }
    }
    return [...best.entries()]
      .map(([id, w]) => ({ actor: world.actor(id)!, w }))
      .filter((x) => Boolean(x.actor));
  }

  return [{ actor: start, w: 1 }];
}

function scopeForEmit(
  shape: number,
  radius: number,
  falloff: number,
): { scope: SocialScopeKind; depth: number; decay: number; affinity: number } {
  const s = Math.round(shape);
  if (s === SHAPE.POINT || radius <= 1.2) {
    return { scope: 'direct', depth: 0, decay: 0.6, affinity: 0.5 };
  }
  if (radius >= 6.0) {
    return { scope: 'broadcast', depth: 3, decay: 0.7, affinity: 0.3 };
  }
  if (s === SHAPE.CONE || s === SHAPE.WALL || radius >= 3.5) {
    return {
      scope: 'faction',
      depth: 2,
      decay: clamp(1 / (1 + falloff * 0.4), 0.3, 0.9),
      affinity: clamp(0.35 + falloff * 0.15, 0.2, 0.7),
    };
  }
  return {
    scope: 'hops',
    depth: clamp(Math.round(radius / 1.5), 1, 3),
    decay: clamp(1 / (1 + falloff * 0.5), 0.25, 0.95),
    affinity: 0.5,
  };
}

function scopeForModulate(radius: number): { scope: SocialScopeKind; depth: number } {
  if (radius <= 1.2) return { scope: 'direct', depth: 0 };
  if (radius >= 6.0) return { scope: 'broadcast', depth: 3 };
  if (radius >= 3.5) return { scope: 'faction', depth: 2 };
  return { scope: 'hops', depth: clamp(Math.round(radius), 1, 3) };
}

function scopeForThreadMode(scopeMode: number): SocialScopeKind {
  switch (Math.round(scopeMode)) {
    case THREAD_SCOPE.DIRECT:
      return 'direct';
    case THREAD_SCOPE.FACTION:
      return 'faction';
    case THREAD_SCOPE.BROADCAST:
      return 'broadcast';
    case THREAD_SCOPE.HOPS:
    case THREAD_SCOPE.BLOODLINE:
    default:
      return 'hops';
  }
}

/* ========================================================================= */
/* 3. Per-World Mutable Session State (`SocialSession`)                      */
/* ========================================================================= */

export interface SocialRunConfig {
  readonly runId: number;
  readonly totalBudget: number;
  readonly entryCount: number;
  readonly streamTicks: number;
  readonly initialLocus?: SocialLocusData;
}

export interface SocialSessionOptions {
  seed?: number;
  defaultBudget?: number;
  defaultStreamTicks?: number;
}

interface InSupplyState {
  runId: number;
  remaining: number;
  perTick: number;
}

export interface SocialThreadRecord {
  readonly id: string;
  readonly runId: number;
  readonly isProjectile: boolean;
  currentActorId: string;
  fromActorId: string;
  hopCount: number;
  lastHopActorId: string | null;
  lastHopFromId: string | null;
  completed: boolean;
  haltedEarly: boolean;
  expiredNaturally: boolean;
}

interface RumorThreadState {
  vizId: number;
  threadId: string;
  runId: number;
  channelId: ChannelId;
  isProjectile: boolean;
  measureName: string;
  currentId: string;
  fromId: string;
  nextId: string | null;
  topic?: string;
  hopDelay: number;
  timer: number;
  hopsLeft: number;
  minWeight: number;
  stealth: number;
  bias: number;
  echoLeft: number;
  scopeMode: number;
  visited: Set<string>;
  stopped: boolean;
  rng: Rng;
}

interface ActiveSocialContact {
  vizId: number;
  runId: number;
  channelId: ChannelId;
  mode: number;
  gain: number;
  threadId: string | null;
  lastSeenHop: number;
  anchorId: string;
}

interface ActiveSocialMod {
  handle: number;
  runId: number;
  channelId: ChannelId;
  kind: 'silence' | 'amplify';
  strength: number;
  shatterRatio: number;
  elapsed: number;
  anchorId: string;
  actors: SocialActor[];
}

interface ActiveSocialSensor {
  vizId: number;
  runId: number;
  channelId: ChannelId;
  kind: number;
  radius: number;
  threshold: number;
  holdMode: number;
  gain: number;
  anchorId: string;
  ready: number;
}

interface ActiveSocialPeriodic {
  vizId: number;
  runId: number;
  channelId: ChannelId;
  rate: number;
  cooldown: number;
  radius: number;
  sweepRate: number;
  orbitMode: number;
  anchorId: string;
  ringIds: string[];
  ringCursor: number;
  timer: number;
  firedOnce: boolean;
}

interface ActiveSocialDelay {
  vizId: number;
  runId: number;
  channelId: ChannelId;
  duration: number;
  elapsed: number;
  anchorId: string;
}

interface ActiveSocialEmitter {
  vizId: number;
  runId: number;
  channelId: ChannelId;
  measureName: string;
  sign: number;
  radius: number;
  anchorId: string;
  elapsed: number;
}

interface ContinuousJetState {
  runId: number;
  channelId: ChannelId;
  anchorId: string;
  radius: number;
}

const MAX_RIPPLES = 240;
const MAX_EVENTS = 400;
const MAX_PULSES = 512;

const chKey = (sourceTag: bigint, channelId: ChannelId): string => `${sourceTag}:${channelId}`;

export class SocialSession {
  readonly world: SocialWorld;
  readonly seed: number;
  defaultBudget: number;
  defaultStreamTicks: number;

  t = 0;
  currentRunId = 0;
  nextModHandle = 1;
  nextVizId = 1;

  readonly runConfigs = new Map<bigint, SocialRunConfig>();
  readonly inChannels = new Map<string, InSupplyState>();
  readonly threads = new Map<string, RumorThreadState>();
  readonly threadRecords = new Map<string, SocialThreadRecord>();
  readonly latestThreadByRun = new Map<number, string>();
  readonly contacts = new Map<string, ActiveSocialContact>();
  readonly jets = new Map<string, ContinuousJetState>();
  readonly mods = new Map<string, ActiveSocialMod>();
  readonly sensors = new Map<string, ActiveSocialSensor>();
  readonly periodics = new Map<string, ActiveSocialPeriodic>();
  readonly delays = new Map<string, ActiveSocialDelay>();
  readonly emitters = new Map<string, ActiveSocialEmitter>();

  readonly inflow = new Map<string, number>();
  readonly absorbed = new Map<string, number>();
  readonly unhandled = new Map<string, number>();
  readonly compCancelledByMeasure = new Map<string, CompSum>();
  readonly compTotalInflow: CompSum = makeCompSum();
  readonly compTotalAbsorbed: CompSum = makeCompSum();
  readonly compTotalUnhandled: CompSum = makeCompSum();
  readonly compTotalCancelled: CompSum = makeCompSum();
  readonly compFallbackCancelled: CompSum = makeCompSum();
  readonly runLedgers = new Map<number, RunLedgerBucket>();
  readonly activeRunIds = new Set<number>();
  readonly diagnostics: DiagnosticInfo[] = [];
  maxImbalance = 0;

  getCompCancelled(): CompSum {
    return compMerge(this.compTotalCancelled, this.compFallbackCancelled);
  }

  get cancelled(): number {
    return compValue(this.getCompCancelled());
  }

  private readonly rawRipples: WorldRipple[] = [];
  private readonly rawEvents: WorldEvent[] = [];
  private readonly rawPulses: ChannelPulse[] = [];

  constructor(world: SocialWorld, opts: SocialSessionOptions = {}) {
    this.world = world;
    this.seed = opts.seed ?? 1;
    this.defaultBudget = opts.defaultBudget ?? 300;
    this.defaultStreamTicks = Math.max(1, Math.round(opts.defaultStreamTicks ?? 1));
  }

  registerRun(
    runId: number,
    totalBudget: number,
    opts: { entryCount?: number; streamTicks?: number; initialLocus?: SocialLocusData } = {},
  ): void {
    this.runConfigs.set(BigInt(runId), {
      runId,
      totalBudget: Math.max(0, totalBudget),
      entryCount: Math.max(1, Math.round(opts.entryCount ?? 1)),
      streamTicks: Math.max(1, Math.round(opts.streamTicks ?? 1)),
      ...(opts.initialLocus ? { initialLocus: opts.initialLocus } : {}),
    });
    this.activeRunIds.add(runId);
  }

  private ensureRunLedger(runId: number): RunLedgerBucket {
    let b = this.runLedgers.get(runId);
    if (!b) {
      b = {
        inflow: makeCompSum(),
        absorbed: makeCompSum(),
        unhandled: makeCompSum(),
        cancelled: makeCompSum(),
      };
      this.runLedgers.set(runId, b);
    }
    return b;
  }

  getRunResidual(runId: number): number {
    const b = this.runLedgers.get(runId);
    if (!b) return 0;
    return Math.max(0, compDiff4(b.inflow, b.absorbed, b.unhandled, b.cancelled));
  }

  getRunExcess(runId: number): number {
    const b = this.runLedgers.get(runId);
    if (!b) return 0;
    return Math.max(0, -compDiff4(b.inflow, b.absorbed, b.unhandled, b.cancelled));
  }

  getRunCancelled(runId: number): number {
    const b = this.runLedgers.get(runId);
    return b ? compValue(b.cancelled) : 0;
  }

  getCancelledByMeasure(): Record<string, number> {
    const out: Record<string, number> = {};
    for (const [m, acc] of this.compCancelledByMeasure) {
      const v = compValue(acc);
      if (v > 0) out[m] = v;
    }
    return out;
  }

  getCompTotals(): {
    inflow: CompSum;
    absorbed: CompSum;
    unhandled: CompSum;
    cancelled: CompSum;
  } {
    return {
      inflow: { ...this.compTotalInflow },
      absorbed: { ...this.compTotalAbsorbed },
      unhandled: { ...this.compTotalUnhandled },
      cancelled: { ...this.compTotalCancelled },
    };
  }

  markRunFinished(runId: number): void {
    this.activeRunIds.delete(runId);
    const b = this.runLedgers.get(runId);
    if (!b) return;
    this.runLedgers.delete(runId);
    const excess = Math.max(0, -compDiff4(b.inflow, b.absorbed, b.unhandled, b.cancelled));
    if (excess > this.maxImbalance) this.maxImbalance = excess;
  }

  markRunCancelled(runId: number, cancelThrew = false): void {
    this.activeRunIds.delete(runId);
    const b = this.runLedgers.get(runId);
    if (!b) return;
    this.runLedgers.delete(runId);
    const diff = compDiff4(b.inflow, b.absorbed, b.unhandled, b.cancelled);
    const coreDrained = compValue(b.cancelled);
    if ((cancelThrew || coreDrained === 0) && diff > 0) {
      compAdd(this.compFallbackCancelled, diff);
    } else if (diff < 0 && -diff > this.maxImbalance) {
      this.maxImbalance = -diff;
    }
  }

  unregisterRun(runId: number, cancelled = false, cancelThrew = false): void {
    if (cancelled) this.markRunCancelled(runId, cancelThrew);
    else this.markRunFinished(runId);
    this.runConfigs.delete(BigInt(runId));
    this.latestThreadByRun.delete(runId);
    for (const [id, rec] of [...this.threadRecords.entries()]) {
      if (rec.runId === runId) this.threadRecords.delete(id);
    }
  }

  stepWorld(dt: number): void {
    if (!(dt > 0)) return;
    this.world.step(dt);
    this.t += dt;
    this.pruneTelemetry();
  }

  private pruneTelemetry(): void {
    for (let i = this.rawRipples.length - 1; i >= 0; i--) {
      const r = this.rawRipples[i]!;
      if (this.t - r.t >= r.ttl) this.rawRipples.splice(i, 1);
    }
  }

  clearPulses(): void {
    this.rawPulses.length = 0;
  }

  recordInflow(measure: string, amount: number, runId = this.currentRunId): void {
    if (!(amount > 0)) return;
    this.inflow.set(measure, (this.inflow.get(measure) ?? 0) + amount);
    compAdd(this.compTotalInflow, amount);
    this.activeRunIds.add(runId);
    const b = this.ensureRunLedger(runId);
    compAdd(b.inflow, amount);
  }

  recordAbsorbed(measure: string, amount: number, runId = this.currentRunId): void {
    if (!(amount > 0)) return;
    this.absorbed.set(measure, (this.absorbed.get(measure) ?? 0) + amount);
    compAdd(this.compTotalAbsorbed, amount);
    this.activeRunIds.add(runId);
    const b = this.ensureRunLedger(runId);
    compAdd(b.absorbed, amount);
  }

  recordUnhandled(measure: string, amount: number, runId = this.currentRunId): void {
    if (!(amount > 0)) return;
    this.unhandled.set(measure, (this.unhandled.get(measure) ?? 0) + amount);
    compAdd(this.compTotalUnhandled, amount);
    this.activeRunIds.add(runId);
    const b = this.ensureRunLedger(runId);
    compAdd(b.unhandled, amount);
  }

  recordCancelResidual(
    measure: string,
    amount: number,
    runId = this.currentRunId,
    actorId?: string,
  ): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    let mAcc = this.compCancelledByMeasure.get(measure);
    if (!mAcc) {
      mAcc = makeCompSum();
      this.compCancelledByMeasure.set(measure, mAcc);
    }
    compAdd(mAcc, amount);
    compAdd(this.compTotalCancelled, amount);
    this.activeRunIds.delete(runId);
    const b = this.ensureRunLedger(runId);
    compAdd(b.cancelled, amount);
    this.pushEvent({
      run: runId,
      type: 'cancel-residual',
      detail: `cancelled ${amount.toFixed(3)} ${measure}${actorId ? ` @ ${actorId}` : ''}`,
      ...(actorId !== undefined ? { actorId } : {}),
    });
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
    return compValue(this.getCompCancelled());
  }

  emitRipple(r: Omit<WorldRipple, 't'>): void {
    this.rawRipples.push({ ...r, t: this.t });
    if (this.rawRipples.length > MAX_RIPPLES) {
      this.rawRipples.splice(0, this.rawRipples.length - MAX_RIPPLES);
    }
  }

  pushEvent(ev: Omit<WorldEvent, 't'>): void {
    this.rawEvents.push({ ...ev, t: this.t });
    if (this.rawEvents.length > MAX_EVENTS) {
      this.rawEvents.splice(0, this.rawEvents.length - MAX_EVENTS);
    }
  }

  pushPulse(p: ChannelPulse): void {
    this.rawPulses.push(p);
    if (this.rawPulses.length > MAX_PULSES) {
      this.rawPulses.splice(0, this.rawPulses.length - MAX_PULSES);
    }
  }

  getView(): LiveWorldView {
    const carriers: ViewCarrier[] = [];
    for (const th of this.threads.values()) {
      carriers.push({
        id: th.vizId,
        run: th.runId,
        instance: 1,
        node: Number(th.channelId),
        actorId: th.currentId,
        radius: 0.12,
        concept: th.measureName,
      });
    }

    const emitters: ViewEmitter[] = [];
    for (const em of this.emitters.values()) {
      emitters.push({
        id: em.vizId,
        run: em.runId,
        instance: 1,
        node: Number(em.channelId),
        actorId: em.anchorId,
        radius: em.radius,
        coneCos: -1,
        parts: [{ concept: em.measureName, sign: em.sign }],
        progress: clamp(em.elapsed / 2, 0, 1),
      });
    }

    const modifiers: ViewModifier[] = [];
    for (const m of this.mods.values()) {
      modifiers.push({
        id: m.handle,
        run: m.runId,
        instance: 1,
        node: Number(m.channelId),
        actorId: m.anchorId,
        radius: 1.5,
        coneCos: -1,
        concept: m.kind,
        strength: m.strength,
      });
    }

    const gates: ViewGate[] = [];
    for (const s of this.sensors.values()) {
      gates.push({
        id: s.vizId,
        run: s.runId,
        instance: 1,
        node: Number(s.channelId),
        actorId: s.anchorId,
        radius: s.radius,
        coneCos: -1,
        trigger: s.holdMode > 0.5 ? 'watch-hold' : 'sense',
        ready: s.ready,
      });
    }
    for (const p of this.periodics.values()) {
      gates.push({
        id: p.vizId,
        run: p.runId,
        instance: 1,
        node: Number(p.channelId),
        actorId: p.anchorId,
        radius: p.radius,
        coneCos: -1,
        trigger: p.orbitMode > 0.5 ? 'orbit-wave' : 'periodic',
        ready: clamp(p.timer / Math.max(p.cooldown, 1e-4), 0, 1),
      });
    }
    for (const d of this.delays.values()) {
      gates.push({
        id: d.vizId,
        run: d.runId,
        instance: 1,
        node: Number(d.channelId),
        actorId: d.anchorId,
        radius: 1.0,
        coneCos: -1,
        trigger: 'delay',
        ready: clamp(d.elapsed / Math.max(d.duration, 1e-4), 0, 1),
      });
    }
    for (const c of this.contacts.values()) {
      gates.push({
        id: c.vizId,
        run: c.runId,
        instance: 1,
        node: Number(c.channelId),
        actorId: c.anchorId,
        radius: 0.9,
        coneCos: -1,
        trigger:
          c.mode === CONTACT_MODE.PIERCE
            ? 'contact-pierce'
            : c.mode === CONTACT_MODE.BOUNCE
              ? 'contact-bounce'
              : c.mode === CONTACT_MODE.EXPIRE
                ? 'contact-expire'
                : 'contact-impact',
        ready: 0.5,
      });
    }

    return { carriers, emitters, modifiers, gates, joins: [] };
  }

  getRipples(): WorldRipple[] {
    return this.rawRipples.filter((r) => this.t - r.t < r.ttl);
  }

  getEvents(): WorldEvent[] {
    return this.rawEvents.slice();
  }

  getPulses(): ChannelPulse[] {
    return this.rawPulses.slice();
  }

  getLedger(activeRuns?: number): LedgerTotals {
    const toObj = (m: Map<string, number>): Record<string, number> => {
      const rec: Record<string, number> = {};
      for (const [k, v] of m) rec[k] = v;
      return rec;
    };
    const inflow = toObj(this.inflow);
    const absorbed = toObj(this.absorbed);
    const unhandled = toObj(this.unhandled);
    const heldAcc = makeCompSum();
    let perRunMaxExcess = 0;
    if (activeRuns === undefined || activeRuns > 0) {
      for (const runId of this.activeRunIds) {
        const rHeld = this.getRunResidual(runId);
        if (rHeld > 0) compAdd(heldAcc, rHeld);
        const rExcess = this.getRunExcess(runId);
        if (rExcess > perRunMaxExcess) perRunMaxExcess = rExcess;
      }
    }
    const compCancelled = this.getCompCancelled();
    const globalExcess = Math.max(
      0,
      -compDiff4(
        this.compTotalInflow,
        this.compTotalAbsorbed,
        this.compTotalUnhandled,
        compCancelled,
      ),
    );
    const excess = Math.max(perRunMaxExcess, globalExcess);
    if (excess > this.maxImbalance) this.maxImbalance = excess;
    return {
      inflow,
      absorbed,
      unhandled,
      held: compValue(heldAcc),
      cancelled: compValue(compCancelled),
      cancelledByMeasure: this.getCancelledByMeasure(),
      diagnostics: this.diagnostics.length,
      maxImbalance: this.maxImbalance,
    };
  }
}

export function createSocialSession(
  world: SocialWorld,
  opts?: SocialSessionOptions,
): SocialSession {
  return new SocialSession(world, opts);
}

/* ========================================================================= */
/* 4. Internal Pure-0D Mechanics Helpers                                     */
/* ========================================================================= */

const THREAD_ID_PREFIX_RE = /^(thread:\d+:\d+)(?:\|(.*))?$/;

function packThreadTopic(threadId: string, topic?: string): string {
  if (!topic) return threadId;
  const m = THREAD_ID_PREFIX_RE.exec(topic);
  const raw = m ? (m[2] ?? '') : topic;
  return raw ? `${threadId}|${raw}` : threadId;
}

function extractThreadIdFromTopic(topic?: string): string | null {
  if (!topic) return null;
  const m = THREAD_ID_PREFIX_RE.exec(topic);
  return m ? m[1]! : null;
}

function findThreadRecord(
  session: SocialSession,
  runId: number,
  loc: SocialLocusData,
): SocialThreadRecord | undefined {
  const fromTopic = extractThreadIdFromTopic(loc.topic);
  if (fromTopic) {
    const rec = session.threadRecords.get(fromTopic);
    if (rec) return rec;
  }
  const latestId = session.latestThreadByRun.get(runId);
  return latestId ? session.threadRecords.get(latestId) : undefined;
}

function evaluateSocialContact(
  session: SocialSession,
  runId: number,
  channelId: ChannelId,
  measureName: string,
  mode: number,
  gain: number,
  inLocusBytes: Uint8Array,
  outCtx: OutChannelContext,
): void {
  const loc = resolveSocialLocus(session.world, inLocusBytes);
  const rec = findThreadRecord(session, runId, loc);
  outCtx.consume(0);

  let matched = false;
  let hitActorId = loc.actorId;
  let hitFromActor = loc.fromActor;

  if (mode === CONTACT_MODE.EXPIRE) {
    matched = rec !== undefined ? rec.completed && rec.expiredNaturally : true;
    hitActorId = rec?.currentActorId ?? loc.actorId;
    hitFromActor = rec?.fromActorId ?? loc.fromActor;
  } else if (mode === CONTACT_MODE.IMPACT) {
    matched = rec !== undefined ? rec.hopCount > 0 : true;
    hitActorId = rec?.lastHopActorId ?? rec?.currentActorId ?? loc.actorId;
    hitFromActor = rec?.lastHopFromId ?? rec?.fromActorId ?? loc.fromActor;
  } else {
    matched = rec !== undefined ? rec.hopCount > 0 : false;
    hitActorId = rec?.lastHopActorId ?? loc.actorId;
    hitFromActor = rec?.lastHopFromId ?? loc.fromActor;
  }

  const outLoc: SocialLocusData = {
    kind: 'social',
    actorId: hitActorId,
    ...(hitFromActor !== undefined ? { fromActor: hitFromActor } : {}),
    ...(loc.topic !== undefined ? { topic: loc.topic } : {}),
  };
  outCtx.setOutLocus(encodeLocus(outLoc));

  if (matched && gain > 0) {
    outCtx.addMatch(encodeLocus(outLoc), gain);
    session.emitRipple({
      ttl: 0.65,
      actorId: hitActorId,
      radius: 1.0,
      kind: 'match',
      concept: measureName,
      label: mode === CONTACT_MODE.EXPIRE ? 'expire' : 'impact',
    });
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: 'pulse',
      measure: measureName,
      concept: 'contact',
      amount: gain,
    });
  }
}

function paramAt(params: readonly number[], index: number, fallback: number): number {
  const v = params[index];
  return v !== undefined && Number.isFinite(v) ? v : fallback;
}

function resolveSocialLocus(
  world: SocialWorld,
  bytes: Uint8Array,
  fallback?: SocialLocusData,
): SocialLocusData {
  const decoded = decodeLocus(bytes);
  if (isSocialLocus(decoded)) {
    const validActor = world.actor(decoded.actorId)
      ? decoded.actorId
      : (world.actorList()[0]?.id ?? 'tavern');
    return {
      kind: 'social',
      actorId: validActor,
      ...(decoded.fromActor !== undefined ? { fromActor: decoded.fromActor } : {}),
      ...(decoded.topic !== undefined ? { topic: decoded.topic } : {}),
    };
  }
  if (fallback && world.actor(fallback.actorId)) {
    return fallback;
  }
  return { kind: 'social', actorId: world.actorList()[0]?.id ?? 'tavern' };
}

function pickNextActor(world: SocialWorld, t: RumorThreadState): string | null {
  const cur = world.actor(t.currentId);
  if (!cur) return null;

  // Censorship check when attempting to leave the current actor
  const sil = world.silenceOf(cur);
  if (sil > 0.1 && t.stealth < sil && t.rng.next() < sil - t.stealth) {
    return null;
  }

  const candidates = world.neighbors(cur.id, t.minWeight).filter((n) => {
    if (t.visited.has(n.actor.id)) {
      return t.echoLeft > 0 && world.neighbors(n.actor.id).length >= 3;
    }
    return true;
  });
  if (candidates.length === 0) return null;

  const scored = candidates.map((c) => {
    let score = 0.25 + c.trust;
    const sameFaction = c.actor.faction === cur.faction;
    const scopeKind = scopeForThreadMode(t.scopeMode);
    if (scopeKind === 'faction') {
      score *= sameFaction ? 1.8 : 0.45;
    } else if (scopeKind === 'broadcast') {
      score *= sameFaction ? 0.65 : 1.75;
    }
    if (t.bias > 0) {
      score *= sameFaction ? 1 + 2.5 * t.bias : Math.max(0.05, 1 - 0.85 * t.bias);
    } else if (t.bias < 0) {
      score *= sameFaction ? Math.max(0.05, 1 + 0.85 * t.bias) : 1 + 2.5 * -t.bias;
    }
    if (c.actor.faction === 'watch' && t.stealth > 0.2) {
      score *= Math.max(0.08, 1 - 0.85 * t.stealth);
    }
    if (t.visited.has(c.actor.id)) score *= 0.35;
    return { id: c.actor.id, score: Math.max(1e-4, score) };
  });

  const total = scored.reduce((s, x) => s + x.score, 0);
  let pick = t.rng.next() * total;
  for (const s of scored) {
    pick -= s.score;
    if (pick <= 0) return s.id;
  }
  return scored[scored.length - 1]!.id;
}

function syncThreadViz(world: SocialWorld, t: RumorThreadState): void {
  if (t.stopped) {
    world.activeThreads.delete(t.vizId);
    return;
  }
  world.activeThreads.set(t.vizId, {
    id: t.vizId,
    fromId: t.currentId,
    toId: t.nextId ?? t.currentId,
    progress: clamp(t.timer / Math.max(t.hopDelay, 1e-4), 0, 1),
    hops: Math.max(0, t.visited.size - 1),
    stealth: t.stealth,
  });
}

function deliverSocialEmit(
  session: SocialSession,
  runId: number,
  channelId: ChannelId,
  measureName: SandboxMeasureName | string,
  params: readonly number[],
  budget: number,
  inLocusBytes: Uint8Array,
  outCtx: OutChannelContext,
  overrideScope?: SocialScopeKind,
): void {
  if (!(budget > 0)) return;
  const loc = resolveSocialLocus(session.world, inLocusBytes);
  const spec = mapMeasureToSocialSignal(measureName);
  const radius = paramAt(params, EMIT_PARAM.radius, 1.5);
  const shape = paramAt(params, EMIT_PARAM.shape, SHAPE.SPHERE);
  const falloff = paramAt(params, EMIT_PARAM.falloff, 1);
  const rawSign = paramAt(params, EMIT_PARAM.sign, 1);
  const sign = rawSign < 0 ? -1 : 1;

  const resolvedScope = overrideScope
    ? { scope: overrideScope, depth: 1, decay: 0.65, affinity: 0.5 }
    : scopeForEmit(shape, radius, falloff);
  const targets = resolveSocialActors(session.world, loc.actorId, resolvedScope.scope, resolvedScope);
  if (targets.length === 0) {
    outCtx.consume(0);
    return;
  }
  const wsum = targets.reduce((s, x) => s + x.w, 0);
  if (!(wsum > 0)) {
    outCtx.consume(0);
    return;
  }

  let absorbed = 0;
  for (const { actor, w } of targets) {
    const share = (budget * w) / wsum;
    const resistance =
      spec.key === 'rumor' && sign > 0 ? 1 - 0.5 * session.world.silenceOf(actor) : 1;
    const amp = session.world.amplifyOf(actor);
    const cur = actor[spec.key];
    const desired = cur + sign * share * amp * resistance;
    const next = clamp(desired, spec.min, spec.max);
    const moved = Math.abs(next - cur);
    actor[spec.key] = next;
    const effGain = amp * resistance;
    const used = effGain > 1e-9 ? Math.min(share, moved / effGain) : 0;
    absorbed += used;
  }

  const consumed = clamp(absorbed, 0, budget);
  outCtx.consume(consumed);
  session.recordAbsorbed(measureName, consumed, runId);
  outCtx.setOutLocus(encodeLocus(loc));

  if (consumed > 1e-4) {
    session.emitRipple({
      ttl: 0.7,
      actorId: loc.actorId,
      radius: Math.max(0.6, radius),
      kind: 'emit',
      concept: spec.key,
      sign,
      label: `${sign < 0 ? '-' : '+'}${spec.key}`,
    });
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: 'pulse',
      measure: measureName,
      concept: 'emit',
      amount: consumed,
    });
  }
}

function senseSocialSignal(
  world: SocialWorld,
  anchorId: string,
  sensorKind: number,
  radius: number,
): { value: number; peakActorId: string } {
  const scopeCfg = scopeForModulate(radius);
  const targets = resolveSocialActors(world, anchorId, scopeCfg.scope, {
    depth: scopeCfg.depth,
    decay: 0.85,
  });
  if (targets.length === 0) return { value: 0, peakActorId: anchorId };

  const readActor = (a: SocialActor): number => {
    switch (Math.round(sensorKind)) {
      case SENSOR_KIND.RUMOR:
      case SENSOR_KIND.OMEN:
        return a.rumor;
      case SENSOR_KIND.BURNING:
      case SENSOR_KIND.POISONED:
      case SENSOR_KIND.BLOODY:
        return a.fear;
      case SENSOR_KIND.LOW_HP:
        return Math.max(0, 50 - a.trust);
      case SENSOR_KIND.WET:
      case SENSOR_KIND.OILED:
      case SENSOR_KIND.SLIMED:
        return a.attention;
      case SENSOR_KIND.FROZEN:
        return world.silenceOf(a) * 100;
      case SENSOR_KIND.PROXIMITY:
      default:
        return Math.max(a.rumor, a.fear, a.attention);
    }
  };

  let sum = 0;
  let peakVal = -1;
  let peakActorId = targets[0]!.actor.id;
  for (const { actor, w } of targets) {
    const v = readActor(actor);
    sum += v * w;
    if (v > peakVal) {
      peakVal = v;
      peakActorId = actor.id;
    }
  }
  return { value: sum, peakActorId };
}

/* ========================================================================= */
/* 5. Stateless Immutable 9-Callback OGMR v1.0.0 Adapter                     */
/* ========================================================================= */

/**
 * Creates ONE stateless immutable `Adapter<SocialSession>` for `SocialWorld`.
 * Safe to reuse across arbitrary executions and `SocialSession` instances; all
 * mutable world state is supplied per call through `session`.
 */
export function createSocialAdapter(
  ctx: Context,
  bundle: SandboxLexicon,
): Adapter<SocialSession> {
  const { conceptIds, measureNames } = bundle;
  const mName = (id: MeasureId): SandboxMeasureName | string => measureNames.get(id) ?? `m#${id}`;

  using ab = new AdapterBuilder<SocialSession>(ctx);

  // ---- 1. inChannelOpen ----
  ab.setInChannelOpen((session, info, openCtx) => {
    const runId = Number(info.sourceTag);
    const cfg = session.runConfigs.get(info.sourceTag);
    const totalBudget = cfg ? cfg.totalBudget : session.defaultBudget;
    const entryCount = Math.max(1, info.entryCount);
    const streamTicks = cfg ? cfg.streamTicks : session.defaultStreamTicks;
    const perEntry = totalBudget / entryCount;
    const perTick = perEntry / streamTicks;

    const key = chKey(info.sourceTag, info.channelId);
    session.activeRunIds.add(runId);
    session.inChannels.set(key, {
      runId,
      remaining: perEntry,
      perTick: Math.max(perTick, 1e-9),
    });

    const loc = resolveSocialLocus(session.world, info.inLocus, cfg?.initialLocus);
    openCtx.setOutLocus(encodeLocus(loc));
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: 'in',
      measure: mName(info.measureId),
      concept: null,
      amount: perEntry,
    });
    if (info.entryCount > 1) {
      session.pushEvent({
        run: runId,
        type: 'activate',
        detail: `entry ${info.entryIndex + 1}/${info.entryCount} (${mName(info.measureId)}) opened at ${loc.actorId}`,
        node: Number(info.channelId),
        actorId: loc.actorId,
      });
    }
  });

  // ---- 2. inChannelStep ----
  ab.setInChannelStep((session, info, inCtx) => {
    const key = chKey(info.sourceTag, info.channelId);
    const st = session.inChannels.get(key);
    if (!st) {
      inCtx.close();
      return;
    }
    if (info.dTau <= 0) return;

    const amount = Math.min(st.remaining, st.perTick, info.budget);
    if (amount > 0) {
      inCtx.supply(amount);
      session.recordInflow(mName(info.measureId), amount, st.runId);
      st.remaining -= amount;
    }
    if (st.remaining <= 1e-12) {
      inCtx.close();
    }
  });

  // ---- 3. inChannelClose ----
  ab.setInChannelClose((session, info) => {
    session.inChannels.delete(chKey(info.sourceTag, info.channelId));
    if (info.reason === CloseReason.CANCELLED) {
      session.activeRunIds.delete(Number(info.sourceTag));
    }
  });

  // ---- 4. outChannelOpen ----
  ab.setOutChannelOpen((session, info, openCtx) => {
    const runId = Number(info.sourceTag);
    const key = chKey(info.sourceTag, info.channelId);
    const measureName = mName(info.measureId);
    const loc = resolveSocialLocus(session.world, info.inLocus);

    // ---- thread (native 0D) & projectile (0D fallback for spatial spells!) ----
    if (info.conceptId === conceptIds.thread || info.conceptId === conceptIds.projectile) {
      const isProjectile = info.conceptId === conceptIds.projectile;
      const projUpkeep = isProjectile ? paramAt(info.params, PROJECTILE_PARAM.upkeepRate, 6) : 0;

      // Continuous unthrottled projectile (e.g., flamethrower jet) streams directly in 0D
      if (isProjectile && info.flowKind === FlowKind.CONTINUOUS && projUpkeep <= 0) {
        const radius = paramAt(info.params, PROJECTILE_PARAM.radius, 0.35) * 6;
        session.jets.set(key, {
          runId,
          channelId: info.channelId,
          anchorId: loc.actorId,
          radius: clamp(radius, 1.5, 5.0),
        });
        openCtx.setOutLocus(encodeLocus(loc));
        session.pushEvent({
          run: runId,
          type: 'activate',
          detail: `continuous social stream (${measureName}) at ${loc.actorId}`,
          node: Number(info.channelId),
          actorId: loc.actorId,
        });
        return;
      }

      let hops: number;
      let hopDelay: number;
      let minWeight: number;
      let stealth: number;
      let bias: number;
      let echoLeft: number;
      let scopeMode: number;
      let bandwidth: number;

      if (isProjectile) {
        const dur = paramAt(info.params, PROJECTILE_PARAM.duration, 1.2);
        const pierce = paramAt(info.params, PROJECTILE_PARAM.pierce, 0);
        const bounce = paramAt(info.params, PROJECTILE_PARAM.bounce, 0);
        const homing = paramAt(info.params, PROJECTILE_PARAM.homing, 0);
        hops = clamp(Math.round(dur * 3) + Math.round(pierce) + Math.round(bounce), 2, 8);
        hopDelay = clamp(dur / hops, 0.12, 0.8);
        minWeight = 0.15;
        stealth = clamp(homing / 15, 0, 0.8);
        bias = 0;
        echoLeft = Math.min(4, Math.round(bounce));
        scopeMode = THREAD_SCOPE.HOPS;
        bandwidth = clamp(projUpkeep > 0 ? projUpkeep : 14, 6, 36);
      } else {
        hops = Math.max(1, Math.round(paramAt(info.params, THREAD_PARAM.hops, 4)));
        hopDelay = clamp(paramAt(info.params, THREAD_PARAM.hopDelay, 0.45), 0.05, 5);
        minWeight = clamp(paramAt(info.params, THREAD_PARAM.minWeight, 0.2), 0, 1);
        stealth = clamp(paramAt(info.params, THREAD_PARAM.stealth, 0), 0, 1);
        bias = clamp(paramAt(info.params, THREAD_PARAM.bias, 0), -1, 1);
        const rawEcho = paramAt(info.params, THREAD_PARAM.echo, 0);
        echoLeft = rawEcho >= 0.25 ? Math.max(1, Math.round(rawEcho)) : 0;
        scopeMode = paramAt(info.params, THREAD_PARAM.scopeMode, THREAD_SCOPE.HOPS);
        bandwidth = 15;
      }

      const vizId = session.nextVizId++;
      const threadId = `thread:${runId}:${info.channelId}`;
      const seedMix =
        ((session.seed * 0x9e3779b1 + runId * 197 + Number(info.channelId & 0xffffn) * 131) >>> 0) || 1;
      const thread: RumorThreadState = {
        vizId,
        threadId,
        runId,
        channelId: info.channelId,
        isProjectile,
        measureName,
        currentId: loc.actorId,
        fromId: loc.fromActor ?? loc.actorId,
        nextId: null,
        ...(loc.topic !== undefined ? { topic: loc.topic } : {}),
        hopDelay,
        timer: 0,
        hopsLeft: hops,
        minWeight,
        stealth,
        bias,
        echoLeft,
        scopeMode,
        visited: new Set([loc.actorId]),
        stopped: false,
        rng: new Rng(seedMix),
      };
      thread.nextId = pickNextActor(session.world, thread);
      if (!thread.nextId) thread.stopped = true;
      session.threads.set(key, thread);
      session.threadRecords.set(threadId, {
        id: threadId,
        runId,
        isProjectile,
        currentActorId: loc.actorId,
        fromActorId: loc.fromActor ?? loc.actorId,
        hopCount: 0,
        lastHopActorId: null,
        lastHopFromId: null,
        completed: false,
        haltedEarly: false,
        expiredNaturally: false,
      });
      session.latestThreadByRun.set(runId, threadId);
      syncThreadViz(session.world, thread);

      const taggedLoc: SocialLocusData = {
        kind: 'social',
        actorId: loc.actorId,
        ...(loc.fromActor !== undefined ? { fromActor: loc.fromActor } : {}),
        topic: packThreadTopic(threadId, loc.topic),
      };
      openCtx.setBandwidth(bandwidth);
      openCtx.setOutLocus(encodeLocus(taggedLoc));
      session.emitRipple({
        ttl: 0.55,
        actorId: loc.actorId,
        radius: 0.9,
        kind: 'spawn',
        concept: measureName,
        label: isProjectile ? 'bolt->thread' : 'thread',
      });
      session.pushEvent({
        run: runId,
        type: 'carrier-spawn',
        detail: `thread#${vizId} (${measureName}, hops=${hops}) launched from ${loc.actorId}`,
        node: Number(info.channelId),
        actorId: loc.actorId,
      });
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: isProjectile ? 'projectile' : 'thread',
        amount: 0,
      });
      return;
    }

    // ---- emit ----
    if (info.conceptId === conceptIds.emit) {
      const upkeepRate = paramAt(info.params, EMIT_PARAM.upkeepRate, 0);
      if (upkeepRate > 0) {
        openCtx.setBandwidth(upkeepRate);
      }
      const radius = paramAt(info.params, EMIT_PARAM.radius, 1.5);
      const sign = paramAt(info.params, EMIT_PARAM.sign, 1) < 0 ? -1 : 1;
      const vizId = session.nextVizId++;
      session.emitters.set(key, {
        vizId,
        runId,
        channelId: info.channelId,
        measureName,
        sign,
        radius,
        anchorId: loc.actorId,
        elapsed: 0,
      });
      openCtx.setOutLocus(encodeLocus(loc));
      return;
    }

    // ---- modulate ----
    if (info.conceptId === conceptIds.modulate) {
      const rawKind = Math.round(paramAt(info.params, MODULATE_PARAM.kind, MOD_KIND.SILENCE));
      const radius = paramAt(info.params, MODULATE_PARAM.radius, 3.5);
      const strength = paramAt(info.params, MODULATE_PARAM.strength, 1);
      const upkeepRate = Math.max(0.1, paramAt(info.params, MODULATE_PARAM.upkeepRate, 20));
      const shatterRatio = clamp(paramAt(info.params, MODULATE_PARAM.shatterRatio, 0), 0, 1);

      const isSilence =
        rawKind === MOD_KIND.SILENCE ||
        rawKind === MOD_KIND.FRICTION ||
        rawKind === MOD_KIND.SHIELD ||
        rawKind === MOD_KIND.WARD_SEAL ||
        rawKind === MOD_KIND.CONCEAL ||
        (rawKind === MOD_KIND.AMPLIFY && strength < 0);

      const modKind: 'silence' | 'amplify' = isSilence ? 'silence' : 'amplify';
      const scopeCfg = scopeForModulate(radius);
      const resolved = resolveSocialActors(session.world, loc.actorId, scopeCfg.scope, {
        depth: scopeCfg.depth,
      });
      const actors = resolved.map((r) => r.actor);
      const handle = session.nextModHandle++;
      const modVal =
        modKind === 'silence'
          ? clamp(Math.abs(strength), 0.1, 1)
          : clamp(strength > 0 ? 1 + strength : Math.max(0.25, 1 + strength * 0.5), 0.25, 4);

      for (const a of actors) {
        if (modKind === 'silence') a.silence.set(handle, modVal);
        else a.amplify.set(handle, modVal);
      }

      session.mods.set(key, {
        handle,
        runId,
        channelId: info.channelId,
        kind: modKind,
        strength: modVal,
        shatterRatio,
        elapsed: 0,
        anchorId: loc.actorId,
        actors,
      });

      openCtx.setBandwidth(upkeepRate);
      openCtx.setOutLocus(encodeLocus(loc));
      session.emitRipple({
        ttl: 0.8,
        actorId: loc.actorId,
        radius: Math.max(1, radius),
        kind: 'modulate',
        concept: modKind,
        label: `${modKind} (${actors.length})`,
      });
      session.pushEvent({
        run: runId,
        type: 'modifier-apply',
        detail: `${modKind}=${modVal.toFixed(2)} applied to ${actors.length} actor(s) from ${loc.actorId}`,
        node: Number(info.channelId),
        actorId: loc.actorId,
      });
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: 'modulate',
        amount: 0,
      });
      return;
    }

    // ---- sensor ----
    if (info.conceptId === conceptIds.sensor) {
      const kind = paramAt(info.params, SENSOR_PARAM.kind, SENSOR_KIND.RUMOR);
      const radius = paramAt(info.params, SENSOR_PARAM.radius, 3.0);
      const threshold = paramAt(info.params, SENSOR_PARAM.threshold, 1);
      const holdMode = paramAt(info.params, SENSOR_PARAM.holdMode, 0);
      const gain = clamp(paramAt(info.params, SENSOR_PARAM.gain, 1), 0, 1);

      if (holdMode > 0.5) {
        // Explicit B_eff = 0 sealed hold watch-trap!
        openCtx.setBandwidth(0);
      }

      const vizId = session.nextVizId++;
      session.sensors.set(key, {
        vizId,
        runId,
        channelId: info.channelId,
        kind,
        radius,
        threshold,
        holdMode,
        gain,
        anchorId: loc.actorId,
        ready: 0,
      });
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushEvent({
        run: runId,
        type: 'activate',
        detail: `sensor armed (${holdMode > 0.5 ? 'hold' : 'instant'}, thresh=${threshold.toFixed(1)}) at ${loc.actorId}`,
        node: Number(info.channelId),
        actorId: loc.actorId,
      });
      return;
    }

    // ---- periodic ----
    if (info.conceptId === conceptIds.periodic) {
      const rate = clamp(paramAt(info.params, PERIODIC_PARAM.rate, 30), 0.5, 500);
      const cooldown = clamp(paramAt(info.params, PERIODIC_PARAM.cooldown, 0.35), 0.04, 5);
      const radius = paramAt(info.params, PERIODIC_PARAM.radius, 2.5);
      const sweepRate = paramAt(info.params, PERIODIC_PARAM.sweepRate, 0);
      const orbitMode = paramAt(info.params, PERIODIC_PARAM.orbitMode, 0);

      const neighbors = session.world.neighbors(loc.actorId).map((n) => n.actor.id);
      const ringIds = neighbors.length > 0 ? [loc.actorId, ...neighbors] : [loc.actorId];
      const vizId = session.nextVizId++;
      session.periodics.set(key, {
        vizId,
        runId,
        channelId: info.channelId,
        rate,
        cooldown,
        radius,
        sweepRate,
        orbitMode,
        anchorId: loc.actorId,
        ringIds,
        ringCursor: 0,
        timer: cooldown,
        firedOnce: false,
      });
      openCtx.setBandwidth(rate);
      openCtx.setOutLocus(encodeLocus(loc));
      return;
    }

    // ---- delay ----
    if (info.conceptId === conceptIds.delay) {
      const duration = clamp(paramAt(info.params, DELAY_PARAM.duration, 1.0), 0.02, 20);
      const vizId = session.nextVizId++;
      session.delays.set(key, {
        vizId,
        runId,
        channelId: info.channelId,
        duration,
        elapsed: 0,
        anchorId: loc.actorId,
      });
      // 100% sealed hold until delay completes, unsealing cleanly into REST!
      openCtx.setBandwidth(0);
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushEvent({
        run: runId,
        type: 'activate',
        detail: `delay armed (${duration.toFixed(2)}s) at ${loc.actorId}`,
        node: Number(info.channelId),
        actorId: loc.actorId,
      });
      return;
    }

    // ---- contact (Concept #8: IMPACT / PIERCE / BOUNCE / EXPIRE) ----
    if (info.conceptId === conceptIds.contact) {
      const mode = Math.round(paramAt(info.params, CONTACT_PARAM.mode, CONTACT_MODE.IMPACT));
      const gain = clamp(paramAt(info.params, CONTACT_PARAM.gain, 1), 0, 1);
      const isHold = mode === CONTACT_MODE.PIERCE || mode === CONTACT_MODE.BOUNCE;
      if (isHold) {
        // Explicit B_eff = 0 sealed hold accumulating FLOW until a hop arrival!
        openCtx.setBandwidth(0);
        const rec = findThreadRecord(session, runId, loc);
        const vizId = session.nextVizId++;
        session.contacts.set(key, {
          vizId,
          runId,
          channelId: info.channelId,
          mode,
          gain,
          threadId: rec?.id ?? extractThreadIdFromTopic(loc.topic) ?? session.latestThreadByRun.get(runId) ?? null,
          lastSeenHop: rec?.hopCount ?? 0,
          anchorId: loc.actorId,
        });
      }
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: 'contact',
        amount: 0,
      });
    }
  });

  // ---- 5. outChannelPulse ----
  ab.setOutChannelPulse((session, info, outCtx) => {
    const runId = Number(info.sourceTag);
    const measureName = mName(info.measureId);
    if (info.conceptId === CONCEPT_ID_NONE || outCtx === null) {
      session.recordUnhandled(measureName, info.budget, runId);
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'unhandled',
        measure: measureName,
        concept: null,
        amount: info.budget,
      });
      return;
    }

    if (info.conceptId === conceptIds.emit) {
      deliverSocialEmit(
        session,
        runId,
        info.channelId,
        measureName,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
      );
      return;
    }

    if (info.conceptId === conceptIds.sensor) {
      const loc = resolveSocialLocus(session.world, info.inLocus);
      const kind = paramAt(info.params, SENSOR_PARAM.kind, SENSOR_KIND.RUMOR);
      const radius = paramAt(info.params, SENSOR_PARAM.radius, 3.0);
      const threshold = paramAt(info.params, SENSOR_PARAM.threshold, 1);
      const gain = clamp(paramAt(info.params, SENSOR_PARAM.gain, 1), 0, 1);
      const { value, peakActorId } = senseSocialSignal(session.world, loc.actorId, kind, radius);
      outCtx.consume(0);
      if (value >= threshold) {
        const hitLoc: SocialLocusData = { kind: 'social', actorId: peakActorId, fromActor: loc.actorId };
        outCtx.setOutLocus(encodeLocus(hitLoc));
        outCtx.addMatch(encodeLocus(hitLoc), gain);
        session.emitRipple({
          ttl: 0.65,
          actorId: peakActorId,
          radius: 1.0,
          kind: 'fire',
          concept: 'sensor',
          label: `sense>=${threshold.toFixed(0)}`,
        });
      }
      return;
    }

    if (info.conceptId === conceptIds.contact) {
      const mode = Math.round(paramAt(info.params, CONTACT_PARAM.mode, CONTACT_MODE.IMPACT));
      const gain = clamp(paramAt(info.params, CONTACT_PARAM.gain, 1), 0, 1);
      evaluateSocialContact(
        session,
        runId,
        info.channelId,
        measureName,
        mode,
        gain,
        info.inLocus,
        outCtx,
      );
      return;
    }

    // Fallback instant pulse consumption
    outCtx.consume(info.budget);
    session.recordAbsorbed(measureName, info.budget, runId);
  });

  // ---- 6. outChannelStream ----
  ab.setOutChannelStream((session, info, outCtx) => {
    const runId = Number(info.sourceTag);
    const measureName = mName(info.measureId);
    if (info.conceptId === CONCEPT_ID_NONE || outCtx === null) {
      session.recordUnhandled(measureName, info.budget, runId);
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'unhandled',
        measure: measureName,
        concept: null,
        amount: info.budget,
      });
      return;
    }

    const key = chKey(info.sourceTag, info.channelId);

    // ---- Continuous projectile stream (e.g. flamethrower in 0D) ----
    const jet = session.jets.get(key);
    if (jet !== undefined) {
      if (info.budget > 0) {
        deliverSocialEmit(
          session,
          runId,
          info.channelId,
          measureName,
          [jet.radius, SHAPE.SPHERE, 0, 0.8, 1, 0, 0, 0],
          info.budget,
          info.inLocus,
          outCtx,
          'hops',
        );
      }
      return;
    }

    // ---- thread (and ballistic projectile fallback) ----
    if (info.conceptId === conceptIds.thread || info.conceptId === conceptIds.projectile) {
      const th = session.threads.get(key);
      if (!th) {
        outCtx.consume(info.budget);
        session.recordAbsorbed(measureName, info.budget, runId);
        return;
      }
      if (info.dTau <= 0) return;

      const arrivedHops: Array<{ actorId: string; fromActor: string }> = [];
      if (!th.stopped) {
        th.timer += info.dTau;
        while (!th.stopped && th.timer >= th.hopDelay) {
          th.timer -= th.hopDelay;
          if (!th.nextId || th.hopsLeft <= 0) {
            th.stopped = true;
            break;
          }
          const prev = th.currentId;
          const arrived = th.nextId;
          if (th.visited.has(arrived)) {
            th.echoLeft = Math.max(0, th.echoLeft - 1);
          }
          th.visited.add(arrived);
          th.fromId = prev;
          th.currentId = arrived;
          th.hopsLeft--;
          arrivedHops.push({ actorId: arrived, fromActor: prev });

          if (th.hopsLeft <= 0) {
            th.nextId = null;
            th.stopped = true;
          } else {
            th.nextId = pickNextActor(session.world, th);
            if (!th.nextId) th.stopped = true;
          }
        }
      }

      syncThreadViz(session.world, th);
      const rec = session.threadRecords.get(th.threadId);
      if (rec) {
        rec.currentActorId = th.currentId;
        rec.fromActorId = th.fromId;
        if (arrivedHops.length > 0) {
          const lastHop = arrivedHops[arrivedHops.length - 1]!;
          rec.hopCount += arrivedHops.length;
          rec.lastHopActorId = lastHop.actorId;
          rec.lastHopFromId = lastHop.fromActor;
        }
        if (th.stopped) {
          rec.completed = true;
          rec.expiredNaturally = th.hopsLeft <= 0;
          rec.haltedEarly = th.hopsLeft > 0;
        }
      }

      const curLoc: SocialLocusData = {
        kind: 'social',
        actorId: th.currentId,
        fromActor: th.fromId,
        topic: packThreadTopic(th.threadId, th.topic),
      };
      outCtx.setOutLocus(encodeLocus(curLoc));

      if (th.stopped) {
        outCtx.consume(0);
        for (const h of arrivedHops) {
          session.emitRipple({
            ttl: 0.65,
            actorId: h.actorId,
            radius: 0.9,
            kind: 'contact',
            concept: measureName,
            label: `hop -> ${h.actorId}`,
          });
          session.pushEvent({
            run: runId,
            type: 'carrier-contact',
            detail: `thread#${th.vizId} reached ${h.actorId} from ${h.fromActor}`,
            node: Number(info.channelId),
            actorId: h.actorId,
          });
        }
        session.emitRipple({
          ttl: 0.75,
          actorId: th.currentId,
          radius: 1.1,
          kind: 'rest',
          concept: measureName,
          label: `end @ ${th.currentId}`,
        });
        session.pushEvent({
          run: runId,
          type: 'carrier-end',
          detail: `thread#${th.vizId} completed at ${th.currentId} (${th.visited.size - 1} hop(s))`,
          node: Number(info.channelId),
          actorId: th.currentId,
        });
        // Unseal 100% of remaining charge cleanly to REST (zero terminus MatchSpill!)
        outCtx.close();
        return;
      }

      if (arrivedHops.length > 0) {
        if (th.isProjectile) {
          // Pure decoupled projectile carrier: record hops for downstream `contact(PIERCE|BOUNCE)`,
          // consume upkeep slice without emitting MatchSpill on projectile's absent MATCH exit.
          outCtx.consume(info.budget);
          session.recordAbsorbed(measureName, info.budget, runId);
          for (const h of arrivedHops) {
            session.emitRipple({
              ttl: 0.6,
              actorId: h.actorId,
              radius: 0.85,
              kind: 'contact',
              concept: measureName,
              label: `hop -> ${h.actorId}`,
            });
            session.pushEvent({
              run: runId,
              type: 'carrier-contact',
              detail: `bolt-thread#${th.vizId} hopped ${h.fromActor} -> ${h.actorId}`,
              node: Number(info.channelId),
              actorId: h.actorId,
            });
          }
          return;
        }

        outCtx.consume(0);
        const share = 1.0 / arrivedHops.length;
        for (const h of arrivedHops) {
          const hopLoc: SocialLocusData = {
            kind: 'social',
            actorId: h.actorId,
            fromActor: h.fromActor,
            topic: packThreadTopic(th.threadId, th.topic),
          };
          outCtx.addMatch(encodeLocus(hopLoc), share);
          session.emitRipple({
            ttl: 0.6,
            actorId: h.actorId,
            radius: 0.85,
            kind: 'contact',
            concept: measureName,
            label: `hop -> ${h.actorId}`,
          });
          session.pushEvent({
            run: runId,
            type: 'carrier-contact',
            detail: `thread#${th.vizId} hopped ${h.fromActor} -> ${h.actorId}`,
            node: Number(info.channelId),
            actorId: h.actorId,
          });
          session.pushPulse({
            channelId: Number(info.channelId),
            runId,
            kind: 'stream',
            measure: measureName,
            concept: 'thread',
            amount: info.budget * share,
          });
        }
        return;
      }

      // Mid-edge travel tick: consume upkeep slice so REST does not leak prematurely
      outCtx.consume(info.budget);
      session.recordAbsorbed(measureName, info.budget, runId);
      return;
    }

    // ---- emit (continuous or finite-upkeep stream) ----
    if (info.conceptId === conceptIds.emit) {
      const em = session.emitters.get(key);
      if (em) em.elapsed += Math.max(0, info.dTau);
      deliverSocialEmit(
        session,
        runId,
        info.channelId,
        measureName,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
      );
      return;
    }

    // ---- modulate ----
    if (info.conceptId === conceptIds.modulate) {
      const mod = session.mods.get(key);
      if (!mod) {
        outCtx.consume(info.budget);
        session.recordAbsorbed(measureName, info.budget, runId);
        return;
      }
      if (info.dTau <= 0) return;

      mod.elapsed += info.dTau;
      if (mod.shatterRatio > 0 && mod.elapsed >= Math.max(0.25, (1 - mod.shatterRatio) * 1.5)) {
        outCtx.consume(0);
        outCtx.close();
        session.pushEvent({
          run: runId,
          type: 'modifier-revoke',
          detail: `${mod.kind} shattered at ${mod.anchorId}, unsealing recoil`,
          node: Number(info.channelId),
          actorId: mod.anchorId,
        });
        return;
      }

      if (info.budget > 0) {
        outCtx.consume(info.budget);
        session.recordAbsorbed(measureName, info.budget, runId);
        session.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure: measureName,
          concept: 'modulate',
          amount: info.budget,
        });
      }
      return;
    }

    // ---- sensor ----
    if (info.conceptId === conceptIds.sensor) {
      const sens = session.sensors.get(key);
      if (!sens) {
        outCtx.close();
        return;
      }
      const loc = resolveSocialLocus(session.world, info.inLocus);
      sens.anchorId = loc.actorId;
      const { value, peakActorId } = senseSocialSignal(
        session.world,
        sens.anchorId,
        sens.kind,
        sens.radius,
      );
      sens.ready = clamp(value / Math.max(sens.threshold, 1e-6), 0, 1);

      if (sens.holdMode > 0.5) {
        if (value >= sens.threshold) {
          const hitLoc: SocialLocusData = {
            kind: 'social',
            actorId: peakActorId,
            fromActor: sens.anchorId,
          };
          outCtx.consume(0);
          outCtx.setOutLocus(encodeLocus(hitLoc));
          outCtx.addMatch(encodeLocus(hitLoc), sens.gain);
          outCtx.close();
          session.emitRipple({
            ttl: 0.8,
            actorId: peakActorId,
            radius: 1.2,
            kind: 'fire',
            concept: 'sensor',
            label: `triggered (${value.toFixed(1)})`,
          });
          session.pushEvent({
            run: runId,
            type: 'fire',
            detail: `social watch triggered at ${peakActorId} (${value.toFixed(1)} >= ${sens.threshold.toFixed(1)})`,
            node: Number(info.channelId),
            actorId: peakActorId,
          });
        }
        return;
      }

      // Instant continuous sensor (holdMode == 0)
      outCtx.consume(0);
      if (value >= sens.threshold) {
        const hitLoc: SocialLocusData = {
          kind: 'social',
          actorId: peakActorId,
          fromActor: sens.anchorId,
        };
        outCtx.setOutLocus(encodeLocus(hitLoc));
        outCtx.addMatch(encodeLocus(hitLoc), sens.gain);
      }
      return;
    }

    // ---- periodic ----
    if (info.conceptId === conceptIds.periodic) {
      const per = session.periodics.get(key);
      if (!per) {
        outCtx.consume(info.budget);
        session.recordAbsorbed(measureName, info.budget, runId);
        return;
      }
      if (info.dTau <= 0) return;

      // Refresh anchor if upstream inLocus hopped (e.g. orbit satellite following a thread!)
      const inLoc = resolveSocialLocus(session.world, info.inLocus);
      if (inLoc.actorId !== per.anchorId) {
        per.anchorId = inLoc.actorId;
        const nb = session.world.neighbors(per.anchorId).map((n) => n.actor.id);
        per.ringIds = nb.length > 0 ? [per.anchorId, ...nb] : [per.anchorId];
        per.ringCursor = per.ringCursor % per.ringIds.length;
      }

      per.timer += info.dTau;
      if (per.timer >= per.cooldown || !per.firedOnce) {
        if (per.firedOnce) per.timer -= per.cooldown;
        else per.timer = 0;
        per.firedOnce = true;

        const targetId =
          per.orbitMode > 0.5 || Math.abs(per.sweepRate) > 0.01
            ? per.ringIds[per.ringCursor++ % per.ringIds.length]!
            : per.anchorId;
        const waveLoc: SocialLocusData = {
          kind: 'social',
          actorId: targetId,
          fromActor: per.anchorId,
        };
        outCtx.consume(0);
        outCtx.setOutLocus(encodeLocus(waveLoc));
        outCtx.addMatch(encodeLocus(waveLoc), 1.0);
        session.emitRipple({
          ttl: 0.55,
          actorId: targetId,
          radius: 0.9,
          kind: 'fire',
          concept: measureName,
          label: 'wave',
        });
        session.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure: measureName,
          concept: 'periodic',
          amount: info.budget,
        });
        return;
      }

      outCtx.consume(info.budget);
      session.recordAbsorbed(measureName, info.budget, runId);
      return;
    }

    // ---- delay (B_eff = 0 sealed hold) ----
    if (info.conceptId === conceptIds.delay) {
      const d = session.delays.get(key);
      if (!d) {
        outCtx.close();
        return;
      }
      if (info.dTau <= 0) return;

      d.elapsed += info.dTau;
      if (d.elapsed >= d.duration) {
        outCtx.consume(0);
        outCtx.close();
        session.emitRipple({
          ttl: 0.75,
          actorId: d.anchorId,
          radius: 1.1,
          kind: 'fire',
          concept: 'delay',
          label: 'scandal release',
        });
        session.pushEvent({
          run: runId,
          type: 'fire',
          detail: `delay expired (${d.duration.toFixed(2)}s) at ${d.anchorId}`,
          node: Number(info.channelId),
          actorId: d.anchorId,
        });
      }
      return;
    }

    // ---- contact (Concept #8: PIERCE/BOUNCE B_eff=0 sealed hold or continuous IMPACT/EXPIRE) ----
    if (info.conceptId === conceptIds.contact) {
      const mode = Math.round(paramAt(info.params, CONTACT_PARAM.mode, CONTACT_MODE.IMPACT));
      const gain = clamp(paramAt(info.params, CONTACT_PARAM.gain, 1), 0, 1);

      if (mode === CONTACT_MODE.PIERCE || mode === CONTACT_MODE.BOUNCE) {
        const hold = session.contacts.get(key);
        if (!hold) {
          outCtx.consume(0);
          outCtx.close();
          return;
        }
        const inLoc = resolveSocialLocus(session.world, info.inLocus);
        hold.anchorId = inLoc.actorId;
        if (!hold.threadId) {
          hold.threadId =
            extractThreadIdFromTopic(inLoc.topic) ??
            session.latestThreadByRun.get(runId) ??
            null;
        }
        const rec = hold.threadId ? session.threadRecords.get(hold.threadId) : undefined;
        if (rec && rec.hopCount > hold.lastSeenHop) {
          hold.lastSeenHop = rec.hopCount;
          const hopLoc: SocialLocusData = {
            kind: 'social',
            actorId: rec.lastHopActorId ?? rec.currentActorId,
            fromActor: rec.lastHopFromId ?? rec.fromActorId,
            topic: packThreadTopic(rec.id, inLoc.topic),
          };
          outCtx.consume(0);
          outCtx.setOutLocus(encodeLocus(hopLoc));
          outCtx.addMatch(encodeLocus(hopLoc), hold.gain);
          outCtx.close();
          session.emitRipple({
            ttl: 0.65,
            actorId: hopLoc.actorId,
            radius: 0.95,
            kind: 'match',
            concept: measureName,
            label: mode === CONTACT_MODE.PIERCE ? 'pierce-hop' : 'bounce-hop',
          });
          session.pushPulse({
            channelId: Number(info.channelId),
            runId,
            kind: 'pulse',
            measure: measureName,
            concept: 'contact',
            amount: hold.gain,
          });
          return;
        }
        // Close cleanly when parent thread completes so no orphaned sealed energy remains
        if (!rec || rec.completed) {
          outCtx.consume(0);
          outCtx.close();
        }
        return;
      }

      evaluateSocialContact(
        session,
        runId,
        info.channelId,
        measureName,
        mode,
        gain,
        info.inLocus,
        outCtx,
      );
      return;
    }

    outCtx.consume(info.budget);
    session.recordAbsorbed(measureName, info.budget, runId);
  });

  // ---- 7. outChannelClose ----
  ab.setOutChannelClose((session, info) => {
    const runId = Number(info.sourceTag);
    const key = chKey(info.sourceTag, info.channelId);

    const th = session.threads.get(key);
    if (th) {
      const rec = session.threadRecords.get(th.threadId);
      if (rec && !rec.completed) {
        rec.completed = true;
        rec.expiredNaturally = th.hopsLeft <= 0;
        rec.haltedEarly = th.hopsLeft > 0;
      }
      session.world.activeThreads.delete(th.vizId);
      session.threads.delete(key);
    }

    session.contacts.delete(key);
    session.jets.delete(key);
    session.emitters.delete(key);
    session.sensors.delete(key);
    session.periodics.delete(key);
    session.delays.delete(key);

    const mod = session.mods.get(key);
    if (mod) {
      for (const a of mod.actors) {
        if (mod.kind === 'silence') a.silence.delete(mod.handle);
        else a.amplify.delete(mod.handle);
      }
      session.mods.delete(key);
      const reasonStr =
        info.reason === CloseReason.CANCELLED
          ? 'cancelled'
          : info.reason === CloseReason.BY_WORLD
            ? 'by-world'
            : 'depleted';
      session.pushEvent({
        run: runId,
        type: 'modifier-revoke',
        detail: `${mod.kind} revoked (${reasonStr}) from ${mod.actors.length} actor(s)`,
        node: Number(info.channelId),
        actorId: mod.anchorId,
      });
    }
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: 'close',
      measure: mName(info.measureId),
      concept: bundle.conceptNames.get(info.conceptId) ?? null,
      amount: 0,
    });
    if (info.reason === CloseReason.CANCELLED) {
      session.activeRunIds.delete(runId);
    }
  });

  // ---- 8. mergeLoci (pure 0D, permutation-symmetric & scale-invariant) ----
  ab.setMergeLoci((session, entries: readonly LocusMergeEntry[], sink) => {
    const weightsByActor = new Map<string, number>();
    for (const entry of entries) {
      if (!Number.isFinite(entry.weight) || !(entry.weight > 0)) continue;
      const loc = decodeLocus(entry.locus);
      if (isSocialLocus(loc) && session.world.actor(loc.actorId)) {
        weightsByActor.set(loc.actorId, (weightsByActor.get(loc.actorId) ?? 0) + entry.weight);
      }
    }

    const uniqueIds = [...weightsByActor.keys()].sort();
    if (uniqueIds.length === 0) {
      const fallback = session.world.actorList()[0]?.id ?? 'tavern';
      sink.write(encodeLocus({ kind: 'social', actorId: fallback }));
      return true;
    }

    if (uniqueIds.length === 1) {
      sink.write(encodeLocus({ kind: 'social', actorId: uniqueIds[0]! }));
      return true;
    }

    // Find highest-centrality common trust neighbor (ties broken deterministically by trust sum, then ID)
    const sets = uniqueIds.map(
      (id) => new Set([id, ...session.world.neighbors(id).map((n) => n.actor.id)]),
    );
    const commonCandidates = [...sets[0]!].filter((cand) => sets.every((s) => s.has(cand))).sort();

    let bestId: string | null = null;
    let bestDegree = -1;
    let bestTrustSum = -1;
    for (const cand of commonCandidates) {
      const nb = session.world.neighbors(cand);
      const deg = nb.length;
      const trustSum = nb.reduce((s, x) => s + x.trust, 0);
      if (
        deg > bestDegree ||
        (deg === bestDegree && trustSum > bestTrustSum + 1e-12)
      ) {
        bestDegree = deg;
        bestTrustSum = trustSum;
        bestId = cand;
      }
    }

    if (bestId === null) {
      // Fallback: highest aggregated weight actor (ties broken lexicographically by sorted uniqueIds)
      let bestWeight = -1;
      for (const id of uniqueIds) {
        const w = weightsByActor.get(id) ?? 0;
        if (w > bestWeight) {
          bestWeight = w;
          bestId = id;
        }
      }
    }

    const chosen = bestId ?? uniqueIds[0]!;
    sink.write(encodeLocus({ kind: 'social', actorId: chosen }));
    session.emitRipple({
      ttl: 0.75,
      actorId: chosen,
      radius: 1.15,
      kind: 'join',
      label: `merge @ ${chosen}`,
    });
    session.pushEvent({
      run: session.currentRunId,
      type: 'join',
      detail: `0D merge [${uniqueIds.join(', ')}] -> ${chosen}`,
      actorId: chosen,
    });
    return true;
  });

  // ---- 9. diagnostic ----
  ab.setDiagnostic((session, diag) => {
    const runId = Number(diag.sourceTag);
    session.diagnostics.push(diag);
    session.pushEvent({
      run: runId,
      type: 'diagnostic',
      detail: `code=${diag.code} ch=${diag.channelId} reported=${diag.reported} clamped=${diag.clamped}`,
      node: Number(diag.channelId),
    });
  });

  // ---- 10. cancelResidual (Core-authoritative exact per-measure cancel drain) ----
  ab.setCancelResidual((session, info) => {
    const runId = Number(info.sourceTag);
    const measureName = mName(info.measureId);
    const decoded = decodeLocus(info.locus);
    const actorId = isSocialLocus(decoded) ? decoded.actorId : undefined;
    session.recordCancelResidual(measureName, info.amount, runId, actorId);
  });

  return ab.build();
}
