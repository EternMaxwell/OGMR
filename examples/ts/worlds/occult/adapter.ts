/**
 * Pure 0D OGMR v1.0.0 World-Adapter for `OccultWorld` (`worlds/occult/adapter.ts`).
 *
 * ZERO spatial coordinates, vectors, or layout hints are read or produced anywhere
 * in this adapter. Every locus is a pure 0D `OccultLocusData` (`entityId`, optional
 * `fromEntity` / `rite`) encoded via `kits/locus.ts`.
 *
 * Architecture:
 * - `createOccultAdapter(ctx, bundle)` builds ONE stateless immutable
 *   `Adapter<OccultSession>` using all 9 OGMR v1.0.0 callbacks (`inChannelOpen`,
 *   `inChannelStep`, `inChannelClose`, `outChannelOpen`, `outChannelPulse`,
 *   `outChannelStream`, `outChannelClose`, `mergeLoci`, `diagnostic`).
 * - Grounds all 7 sandbox concepts (`thread`, `projectile` fallback, `emit`,
 *   `modulate`, `sensor`, `periodic`, `delay`) in 0D sympathetic-causality rules
 *   (bloodline / covenant / sympathy ties, ward mitigation, concealment veils).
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
  isOccultLocus,
  type OccultLocusData,
} from '../../kits/locus.ts';
import { clamp, Rng } from '../../kits/util.ts';
import type { OccultEntity, OccultWorld, TieKind } from './world.ts';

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
/* 2. Occult Signal Mapping & 0D Sympathetic Scope Resolution                */
/* ========================================================================= */

type OccultSignalKey = 'spirit' | 'corruption' | 'resonance' | 'omen' | 'vitality';

interface OccultSignalSpec {
  readonly key: OccultSignalKey;
  readonly min: number;
  readonly max: number;
}

const OCCULT_SIGNAL_SPECS: Record<OccultSignalKey, { min: number; max: number }> = {
  spirit: { min: 0, max: 500 },
  corruption: { min: 0, max: 200 },
  resonance: { min: 0, max: 300 },
  omen: { min: 0, max: 200 },
  vitality: { min: 0, max: 250 },
};

/**
 * Maps all 34 `ogmr.sandbox.v1` measures naturally into 0D `OccultWorld`
 * sympathetic signals.
 */
function mapMeasureToOccultSignal(name: SandboxMeasureName | string): OccultSignalSpec {
  switch (name) {
    case 'spirit':
    case 'mana':
    case 'radiance':
    case 'attention':
    case 'influence':
      return { key: 'spirit', ...OCCULT_SIGNAL_SPECS.spirit };
    case 'corruption':
    case 'curse':
    case 'poison':
    case 'acid':
    case 'blood':
    case 'fear':
    case 'lava':
    case 'heat':
    case 'slime':
    case 'oil':
      return { key: 'corruption', ...OCCULT_SIGNAL_SPECS.corruption };
    case 'omen':
    case 'rumor':
    case 'reputation':
      return { key: 'omen', ...OCCULT_SIGNAL_SPECS.omen };
    case 'vitality':
    case 'healing':
    case 'shield':
    case 'cohesion':
    case 'trust':
    case 'creature':
      return { key: 'vitality', ...OCCULT_SIGNAL_SPECS.vitality };
    case 'resonance':
    case 'electricity':
    case 'kinetic':
    case 'frost':
    case 'transmute':
    case 'teleport':
    case 'solid':
    case 'liquid':
    case 'granular':
    case 'alcohol':
    default:
      return { key: 'resonance', ...OCCULT_SIGNAL_SPECS.resonance };
  }
}

type OccultScopeKind = 'true-name' | 'bloodline' | 'covenant' | 'circle';

function resolveOccultEntities(
  world: OccultWorld,
  entityId: string,
  scope: OccultScopeKind,
  opts: { generations?: number; circle?: number } = {},
): Array<{ entity: OccultEntity; w: number }> {
  const start = world.entity(entityId) ?? world.entityList()[0];
  if (!start) return [];

  if (scope === 'circle') {
    const maxCircle = clamp(Math.round(opts.circle ?? 3), 1, 3);
    return world.entityList().flatMap((entity) => {
      if (entity.id === start.id) return [{ entity, w: 1 }];
      if (entity.circle <= maxCircle) return [{ entity, w: 1 / entity.circle }];
      return [];
    });
  }

  if (scope === 'covenant') {
    const maxCircle = clamp(Math.round(opts.circle ?? 2), 1, 3);
    return world.entityList().flatMap((entity) => {
      if (entity.id === start.id) return [{ entity, w: 1 }];
      if (entity.circle <= maxCircle) return [{ entity, w: 1 / entity.circle }];
      return [];
    });
  }

  if (scope === 'bloodline') {
    const maxGen = Math.max(0, Math.round(opts.generations ?? 1));
    const best = new Map<string, number>([[start.id, 1]]);
    const queue: Array<{ id: string; depth: number; w: number }> = [
      { id: start.id, depth: 0, w: 1 },
    ];
    while (queue.length > 0) {
      const cur = queue.shift()!;
      if (cur.depth >= maxGen) continue;
      let links = world.linksOf(cur.id, ['bloodline', 'sympathy']);
      if (links.length === 0) {
        links = world.linksOf(cur.id, ['covenant']);
      }
      for (const l of links) {
        const nw = cur.w * Math.max(0.25, l.resonance);
        if (nw > (best.get(l.entity.id) ?? 0)) {
          best.set(l.entity.id, nw);
          queue.push({ id: l.entity.id, depth: cur.depth + 1, w: nw });
        }
      }
    }
    return [...best.entries()]
      .map(([id, w]) => ({ entity: world.entity(id)!, w }))
      .filter((x) => Boolean(x.entity));
  }

  return [{ entity: start, w: 1 }];
}

function scopeForOccultEmit(
  shape: number,
  radius: number,
): { scope: OccultScopeKind; generations: number; circle: number } {
  const s = Math.round(shape);
  if (s === SHAPE.POINT || radius <= 1.2) {
    return { scope: 'true-name', generations: 0, circle: 1 };
  }
  if (radius >= 6.0) {
    return { scope: 'circle', generations: 3, circle: 3 };
  }
  if (s === SHAPE.SHELL || s === SHAPE.WALL || radius >= 3.8) {
    return { scope: 'covenant', generations: 2, circle: clamp(Math.round(radius / 2), 1, 3) };
  }
  return {
    scope: 'bloodline',
    generations: clamp(Math.round(radius / 1.4), 1, 3),
    circle: 2,
  };
}

function scopeForOccultModulate(radius: number): { scope: OccultScopeKind; generations: number; circle: number } {
  if (radius <= 1.2) return { scope: 'true-name', generations: 0, circle: 1 };
  if (radius >= 5.5) return { scope: 'circle', generations: 3, circle: 3 };
  if (radius >= 3.2) return { scope: 'covenant', generations: 2, circle: 2 };
  return { scope: 'bloodline', generations: clamp(Math.round(radius), 1, 3), circle: 1 };
}

/* ========================================================================= */
/* 3. Per-World Mutable Session State (`OccultSession`)                      */
/* ========================================================================= */

export interface OccultRunConfig {
  readonly runId: number;
  readonly totalBudget: number;
  readonly entryCount: number;
  readonly streamTicks: number;
  readonly initialLocus?: OccultLocusData;
}

export interface OccultSessionOptions {
  seed?: number;
  defaultBudget?: number;
  defaultStreamTicks?: number;
}

interface InSupplyState {
  runId: number;
  remaining: number;
  perTick: number;
}

export interface OccultThreadRecord {
  readonly id: string;
  readonly runId: number;
  readonly isProjectile: boolean;
  currentEntityId: string;
  fromEntityId: string;
  hopCount: number;
  lastHopEntityId: string | null;
  lastHopFromId: string | null;
  completed: boolean;
  haltedEarly: boolean;
  expiredNaturally: boolean;
}

interface RitualThreadState {
  vizId: number;
  threadId: string;
  runId: number;
  channelId: ChannelId;
  isProjectile: boolean;
  measureName: string;
  currentId: string;
  fromId: string;
  nextId: string | null;
  rite?: string;
  stepDelay: number;
  timer: number;
  stepsLeft: number;
  resonanceMin: number;
  conceal: number;
  hexDrift: number;
  sympathyAmp: number;
  echoLeft: number;
  scopeMode: number;
  visited: Set<string>;
  stopped: boolean;
  rng: Rng;
}

interface ActiveOccultContact {
  vizId: number;
  runId: number;
  channelId: ChannelId;
  mode: number;
  gain: number;
  threadId: string | null;
  lastSeenHop: number;
  anchorId: string;
}

interface ActiveOccultMod {
  handle: number;
  runId: number;
  channelId: ChannelId;
  kind: 'ward-seal' | 'conceal' | 'sympathy';
  strength: number;
  shatterRatio: number;
  elapsed: number;
  anchorId: string;
  entities: OccultEntity[];
}

interface ActiveOccultSensor {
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

interface ActiveOccultPeriodic {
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

interface ActiveOccultDelay {
  vizId: number;
  runId: number;
  channelId: ChannelId;
  duration: number;
  elapsed: number;
  anchorId: string;
}

interface ActiveOccultEmitter {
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

export class OccultSession {
  readonly world: OccultWorld;
  readonly seed: number;
  defaultBudget: number;
  defaultStreamTicks: number;

  t = 0;
  currentRunId = 0;
  nextModHandle = 1;
  nextVizId = 1;

  readonly runConfigs = new Map<bigint, OccultRunConfig>();
  readonly inChannels = new Map<string, InSupplyState>();
  readonly threads = new Map<string, RitualThreadState>();
  readonly threadRecords = new Map<string, OccultThreadRecord>();
  readonly latestThreadByRun = new Map<number, string>();
  readonly contacts = new Map<string, ActiveOccultContact>();
  readonly jets = new Map<string, ContinuousJetState>();
  readonly mods = new Map<string, ActiveOccultMod>();
  readonly sensors = new Map<string, ActiveOccultSensor>();
  readonly periodics = new Map<string, ActiveOccultPeriodic>();
  readonly delays = new Map<string, ActiveOccultDelay>();
  readonly emitters = new Map<string, ActiveOccultEmitter>();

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

  constructor(world: OccultWorld, opts: OccultSessionOptions = {}) {
    this.world = world;
    this.seed = opts.seed ?? 1;
    this.defaultBudget = opts.defaultBudget ?? 300;
    this.defaultStreamTicks = Math.max(1, Math.round(opts.defaultStreamTicks ?? 1));
  }

  registerRun(
    runId: number,
    totalBudget: number,
    opts: { entryCount?: number; streamTicks?: number; initialLocus?: OccultLocusData } = {},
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
    entityId?: string,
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
      detail: `cancelled ${amount.toFixed(3)} ${measure}${entityId ? ` @ ${entityId}` : ''}`,
      ...(entityId !== undefined ? { actorId: entityId } : {}),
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
        trigger: s.holdMode > 0.5 ? 'omen-watch' : 'divine',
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
        trigger: p.orbitMode > 0.5 ? 'coven-orbit' : 'ritual-pulse',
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
        trigger: 'ritual-delay',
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

export function createOccultSession(
  world: OccultWorld,
  opts?: OccultSessionOptions,
): OccultSession {
  return new OccultSession(world, opts);
}

/* ========================================================================= */
/* 4. Internal Pure-0D Sympathetic Mechanics Helpers                         */
/* ========================================================================= */

const THREAD_ID_PREFIX_RE = /^(thread:\d+:\d+)(?:\|(.*))?$/;

function packThreadRite(threadId: string, rite?: string): string {
  if (!rite) return threadId;
  const m = THREAD_ID_PREFIX_RE.exec(rite);
  const raw = m ? (m[2] ?? '') : rite;
  return raw ? `${threadId}|${raw}` : threadId;
}

function extractThreadIdFromRite(rite?: string): string | null {
  if (!rite) return null;
  const m = THREAD_ID_PREFIX_RE.exec(rite);
  return m ? m[1]! : null;
}

function findOccultThreadRecord(
  session: OccultSession,
  runId: number,
  loc: OccultLocusData,
): OccultThreadRecord | undefined {
  const fromRite = extractThreadIdFromRite(loc.rite);
  if (fromRite) {
    const rec = session.threadRecords.get(fromRite);
    if (rec) return rec;
  }
  const latestId = session.latestThreadByRun.get(runId);
  return latestId ? session.threadRecords.get(latestId) : undefined;
}

function evaluateOccultContact(
  session: OccultSession,
  runId: number,
  channelId: ChannelId,
  measureName: string,
  mode: number,
  gain: number,
  inLocusBytes: Uint8Array,
  outCtx: OutChannelContext,
): void {
  const loc = resolveOccultLocus(session.world, inLocusBytes);
  const rec = findOccultThreadRecord(session, runId, loc);
  outCtx.consume(0);

  let matched = false;
  let hitEntityId = loc.entityId;
  let hitFromEntity = loc.fromEntity;

  if (mode === CONTACT_MODE.EXPIRE) {
    matched = rec !== undefined ? rec.completed && rec.expiredNaturally : true;
    hitEntityId = rec?.currentEntityId ?? loc.entityId;
    hitFromEntity = rec?.fromEntityId ?? loc.fromEntity;
  } else if (mode === CONTACT_MODE.IMPACT) {
    matched = rec !== undefined ? rec.hopCount > 0 : true;
    hitEntityId = rec?.lastHopEntityId ?? rec?.currentEntityId ?? loc.entityId;
    hitFromEntity = rec?.lastHopFromId ?? rec?.fromEntityId ?? loc.fromEntity;
  } else {
    matched = rec !== undefined ? rec.hopCount > 0 : false;
    hitEntityId = rec?.lastHopEntityId ?? loc.entityId;
    hitFromEntity = rec?.lastHopFromId ?? loc.fromEntity;
  }

  const outLoc: OccultLocusData = {
    kind: 'occult',
    entityId: hitEntityId,
    ...(hitFromEntity !== undefined ? { fromEntity: hitFromEntity } : {}),
    ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
  };
  outCtx.setOutLocus(encodeLocus(outLoc));

  if (matched && gain > 0) {
    outCtx.addMatch(encodeLocus(outLoc), gain);
    session.emitRipple({
      ttl: 0.65,
      actorId: hitEntityId,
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

function resolveOccultLocus(
  world: OccultWorld,
  bytes: Uint8Array,
  fallback?: OccultLocusData,
): OccultLocusData {
  const decoded = decodeLocus(bytes);
  if (isOccultLocus(decoded)) {
    const validId = world.entity(decoded.entityId)
      ? decoded.entityId
      : (world.entityList()[0]?.id ?? 'chalice');
    return {
      kind: 'occult',
      entityId: validId,
      ...(decoded.fromEntity !== undefined ? { fromEntity: decoded.fromEntity } : {}),
      ...(decoded.rite !== undefined ? { rite: decoded.rite } : {}),
    };
  }
  if (fallback && world.entity(fallback.entityId)) {
    return fallback;
  }
  return { kind: 'occult', entityId: world.entityList()[0]?.id ?? 'chalice' };
}

function preferredTieKinds(scopeMode: number): readonly TieKind[] | undefined {
  switch (Math.round(scopeMode)) {
    case THREAD_SCOPE.BLOODLINE:
      return ['bloodline', 'sympathy'];
    case THREAD_SCOPE.FACTION:
      return ['covenant', 'sympathy'];
    default:
      return undefined;
  }
}

function pickNextEntity(world: OccultWorld, t: RitualThreadState): string | null {
  const cur = world.entity(t.currentId);
  if (!cur) return null;

  // Positive hex-drift may leap directly to an unvisited resonant relic
  if (t.hexDrift > 0.1 && t.rng.next() < t.hexDrift * 0.45) {
    const relics = world
      .entityList()
      .filter((e) => e.kind === 'relic' && !t.visited.has(e.id));
    if (relics.length > 0) {
      return relics[Math.floor(t.rng.next() * relics.length)]!.id;
    }
  }

  const effectiveMin = t.resonanceMin / Math.max(t.sympathyAmp, 0.25);
  const preferred = preferredTieKinds(t.scopeMode);
  const allLinks = world.linksOf(cur.id, undefined, effectiveMin).filter((l) => {
    if (t.visited.has(l.entity.id)) return t.echoLeft > 0;
    return true;
  });
  if (allLinks.length === 0) return null;

  const scored = allLinks.map((l) => {
    const ward = world.wardOf(l.entity);
    const wardPenalty = Math.max(0.1, 1 - Math.max(0, ward - t.conceal));
    let tieWeight = 1;
    if (preferred && preferred.includes(l.kind)) {
      tieWeight = 1.9;
    } else if (preferred) {
      tieWeight = 0.55;
    }
    if (t.visited.has(l.entity.id)) tieWeight *= 0.35;
    const score = Math.max(
      1e-4,
      l.resonance * wardPenalty * world.sympathyOf(l.entity) * tieWeight,
    );
    return { id: l.entity.id, score };
  });

  const total = scored.reduce((s, x) => s + x.score, 0);
  let r = t.rng.next() * total;
  for (const s of scored) {
    r -= s.score;
    if (r <= 0) return s.id;
  }
  return scored[scored.length - 1]!.id;
}

function syncRitualViz(world: OccultWorld, t: RitualThreadState): void {
  if (t.stopped) {
    world.activeThreads.delete(t.vizId);
    return;
  }
  world.activeThreads.set(t.vizId, {
    id: t.vizId,
    fromId: t.currentId,
    toId: t.nextId ?? t.currentId,
    progress: clamp(t.timer / Math.max(t.stepDelay, 1e-4), 0, 1),
    steps: Math.max(0, t.visited.size - 1),
    concealed: t.conceal,
  });
}

function deliverOccultEmit(
  session: OccultSession,
  runId: number,
  channelId: ChannelId,
  measureName: SandboxMeasureName | string,
  params: readonly number[],
  budget: number,
  inLocusBytes: Uint8Array,
  outCtx: OutChannelContext,
  overrideScope?: OccultScopeKind,
): void {
  if (!(budget > 0)) return;
  const loc = resolveOccultLocus(session.world, inLocusBytes);
  const spec = mapMeasureToOccultSignal(measureName);
  const radius = paramAt(params, EMIT_PARAM.radius, 1.5);
  const shape = paramAt(params, EMIT_PARAM.shape, SHAPE.SPHERE);
  const rawSign = paramAt(params, EMIT_PARAM.sign, 1);
  const sign = rawSign < 0 ? -1 : 1;

  const resolvedScope = overrideScope
    ? { scope: overrideScope, generations: 1, circle: 2 }
    : scopeForOccultEmit(shape, radius);
  const targets = resolveOccultEntities(session.world, loc.entityId, resolvedScope.scope, resolvedScope);
  if (targets.length === 0) {
    outCtx.consume(0);
    return;
  }
  const wsum = targets.reduce((s, x) => s + x.w, 0);
  if (!(wsum > 0)) {
    outCtx.consume(0);
    return;
  }

  const isHostile =
    (spec.key === 'corruption' && sign > 0) || (spec.key === 'vitality' && sign < 0);

  let absorbed = 0;
  for (const { entity, w } of targets) {
    const share = (budget * w) / wsum;
    const ward = session.world.wardOf(entity);
    const pass = isHostile ? clamp(1 - ward, 0.1, 1) : 1;
    const amp = session.world.sympathyOf(entity);
    const cur = entity[spec.key];
    const next = clamp(cur + sign * share * amp * pass, spec.min, spec.max);
    const moved = Math.abs(next - cur);
    entity[spec.key] = next;
    const effGain = amp * pass;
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
      actorId: loc.entityId,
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

function senseOccultSignal(
  world: OccultWorld,
  anchorId: string,
  sensorKind: number,
  radius: number,
): { value: number; peakEntityId: string } {
  const scopeCfg = scopeForOccultModulate(radius);
  const targets = resolveOccultEntities(world, anchorId, scopeCfg.scope, scopeCfg);
  if (targets.length === 0) return { value: 0, peakEntityId: anchorId };

  const readEntity = (e: OccultEntity): number => {
    switch (Math.round(sensorKind)) {
      case SENSOR_KIND.OMEN:
      case SENSOR_KIND.RUMOR:
        return e.omen;
      case SENSOR_KIND.BURNING:
      case SENSOR_KIND.POISONED:
      case SENSOR_KIND.BLOODY:
      case SENSOR_KIND.OILED:
      case SENSOR_KIND.SLIMED:
        return e.corruption;
      case SENSOR_KIND.LOW_HP:
        return Math.max(0, 120 - e.vitality);
      case SENSOR_KIND.FROZEN:
        return world.wardOf(e) * 100;
      case SENSOR_KIND.WET:
        return e.spirit;
      case SENSOR_KIND.PROXIMITY:
      default:
        return e.omen + e.resonance * 0.25;
    }
  };

  let sum = 0;
  let peakVal = -1;
  let peakEntityId = targets[0]!.entity.id;
  for (const { entity, w } of targets) {
    // Concealment veils entities from occult divination
    const visibility = 1 - 0.85 * world.concealOf(entity);
    const v = readEntity(entity) * visibility;
    sum += v * w;
    if (v > peakVal) {
      peakVal = v;
      peakEntityId = entity.id;
    }
  }
  return { value: sum, peakEntityId };
}

/* ========================================================================= */
/* 5. Stateless Immutable 9-Callback OGMR v1.0.0 Adapter                     */
/* ========================================================================= */

/**
 * Creates ONE stateless immutable `Adapter<OccultSession>` for `OccultWorld`.
 * Safe to reuse across arbitrary executions and `OccultSession` instances; all
 * mutable world state is supplied per call through `session`.
 */
export function createOccultAdapter(
  ctx: Context,
  bundle: SandboxLexicon,
): Adapter<OccultSession> {
  const { conceptIds, measureNames } = bundle;
  const mName = (id: MeasureId): SandboxMeasureName | string => measureNames.get(id) ?? `m#${id}`;

  using ab = new AdapterBuilder<OccultSession>(ctx);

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

    const loc = resolveOccultLocus(session.world, info.inLocus, cfg?.initialLocus);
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
        detail: `entry ${info.entryIndex + 1}/${info.entryCount} (${mName(info.measureId)}) opened at ${loc.entityId}`,
        node: Number(info.channelId),
        actorId: loc.entityId,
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
    const loc = resolveOccultLocus(session.world, info.inLocus);

    // ---- thread (native 0D ritual thread) & projectile (0D sympathetic fallback) ----
    if (info.conceptId === conceptIds.thread || info.conceptId === conceptIds.projectile) {
      const isProjectile = info.conceptId === conceptIds.projectile;
      const projUpkeep = isProjectile ? paramAt(info.params, PROJECTILE_PARAM.upkeepRate, 6) : 0;

      // Continuous unthrottled projectile (e.g., flamethrower jet) streams directly across bloodline
      if (isProjectile && info.flowKind === FlowKind.CONTINUOUS && projUpkeep <= 0) {
        const radius = paramAt(info.params, PROJECTILE_PARAM.radius, 0.35) * 6;
        session.jets.set(key, {
          runId,
          channelId: info.channelId,
          anchorId: loc.entityId,
          radius: clamp(radius, 1.5, 5.0),
        });
        openCtx.setOutLocus(encodeLocus(loc));
        session.pushEvent({
          run: runId,
          type: 'activate',
          detail: `continuous occult invocation (${measureName}) at ${loc.entityId}`,
          node: Number(info.channelId),
          actorId: loc.entityId,
        });
        return;
      }

      let steps: number;
      let stepDelay: number;
      let resonanceMin: number;
      let conceal: number;
      let hexDrift: number;
      let sympathyAmp: number;
      let echoLeft: number;
      let scopeMode: number;
      let bandwidth: number;

      if (isProjectile) {
        const dur = paramAt(info.params, PROJECTILE_PARAM.duration, 1.2);
        const pierce = paramAt(info.params, PROJECTILE_PARAM.pierce, 0);
        const bounce = paramAt(info.params, PROJECTILE_PARAM.bounce, 0);
        const homing = paramAt(info.params, PROJECTILE_PARAM.homing, 0);
        steps = clamp(Math.round(dur * 3) + Math.round(pierce) + Math.round(bounce), 2, 8);
        stepDelay = clamp(dur / steps, 0.12, 0.8);
        resonanceMin = 0.15;
        conceal = clamp(homing / 15, 0, 0.85);
        hexDrift = clamp(bounce * 0.12, 0, 0.7);
        sympathyAmp = 1;
        echoLeft = Math.min(4, Math.round(bounce));
        scopeMode = THREAD_SCOPE.BLOODLINE;
        bandwidth = clamp(projUpkeep > 0 ? projUpkeep : 14, 6, 36);
      } else {
        steps = Math.max(1, Math.round(paramAt(info.params, THREAD_PARAM.hops, 4)));
        stepDelay = clamp(paramAt(info.params, THREAD_PARAM.hopDelay, 0.4), 0.05, 5);
        resonanceMin = clamp(paramAt(info.params, THREAD_PARAM.minWeight, 0.2), 0, 1);
        conceal = clamp(paramAt(info.params, THREAD_PARAM.stealth, 0), 0, 1);
        const rawBias = clamp(paramAt(info.params, THREAD_PARAM.bias, 0), -1, 1);
        hexDrift = Math.max(0, rawBias);
        const rawEcho = clamp(paramAt(info.params, THREAD_PARAM.echo, 0), 0, 4);
        sympathyAmp = clamp(1 + rawEcho * 0.35, 0.25, 4);
        echoLeft = rawEcho >= 1 ? Math.round(rawEcho) : 0;
        scopeMode = paramAt(info.params, THREAD_PARAM.scopeMode, THREAD_SCOPE.BLOODLINE);
        bandwidth = 15;
      }

      const vizId = session.nextVizId++;
      const threadId = `thread:${runId}:${info.channelId}`;
      const seedMix =
        ((session.seed * 0x9e3779b1 + runId * 211 + Number(info.channelId & 0xffffn) * 197) >>> 0) || 1;
      const thread: RitualThreadState = {
        vizId,
        threadId,
        runId,
        channelId: info.channelId,
        isProjectile,
        measureName,
        currentId: loc.entityId,
        fromId: loc.fromEntity ?? loc.entityId,
        nextId: null,
        ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
        stepDelay,
        timer: 0,
        stepsLeft: steps,
        resonanceMin,
        conceal,
        hexDrift,
        sympathyAmp,
        echoLeft,
        scopeMode,
        visited: new Set([loc.entityId]),
        stopped: false,
        rng: new Rng(seedMix),
      };
      thread.nextId = pickNextEntity(session.world, thread);
      if (!thread.nextId) thread.stopped = true;
      session.threads.set(key, thread);
      session.threadRecords.set(threadId, {
        id: threadId,
        runId,
        isProjectile,
        currentEntityId: loc.entityId,
        fromEntityId: loc.fromEntity ?? loc.entityId,
        hopCount: 0,
        lastHopEntityId: null,
        lastHopFromId: null,
        completed: false,
        haltedEarly: false,
        expiredNaturally: false,
      });
      session.latestThreadByRun.set(runId, threadId);
      syncRitualViz(session.world, thread);

      const taggedLoc: OccultLocusData = {
        kind: 'occult',
        entityId: loc.entityId,
        ...(loc.fromEntity !== undefined ? { fromEntity: loc.fromEntity } : {}),
        rite: packThreadRite(threadId, loc.rite),
      };
      openCtx.setBandwidth(bandwidth);
      openCtx.setOutLocus(encodeLocus(taggedLoc));
      session.emitRipple({
        ttl: 0.55,
        actorId: loc.entityId,
        radius: 0.9,
        kind: 'spawn',
        concept: measureName,
        label: isProjectile ? 'bolt->rite' : 'rite',
      });
      session.pushEvent({
        run: runId,
        type: 'carrier-spawn',
        detail: `ritual#${vizId} (${measureName}, steps=${steps}) invoked at ${loc.entityId}`,
        node: Number(info.channelId),
        actorId: loc.entityId,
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
        anchorId: loc.entityId,
        elapsed: 0,
      });
      openCtx.setOutLocus(encodeLocus(loc));
      return;
    }

    // ---- modulate (`ward-seal`, `conceal`, `sympathy`) ----
    if (info.conceptId === conceptIds.modulate) {
      const rawKind = Math.round(paramAt(info.params, MODULATE_PARAM.kind, MOD_KIND.WARD_SEAL));
      const radius = paramAt(info.params, MODULATE_PARAM.radius, 3.5);
      const strength = paramAt(info.params, MODULATE_PARAM.strength, 1);
      const upkeepRate = Math.max(0.1, paramAt(info.params, MODULATE_PARAM.upkeepRate, 20));
      const shatterRatio = clamp(paramAt(info.params, MODULATE_PARAM.shatterRatio, 0), 0, 1);

      let modKind: 'ward-seal' | 'conceal' | 'sympathy';
      if (rawKind === MOD_KIND.CONCEAL) {
        modKind = 'conceal';
      } else if (
        rawKind === MOD_KIND.WARD_SEAL ||
        rawKind === MOD_KIND.SHIELD ||
        rawKind === MOD_KIND.SILENCE ||
        rawKind === MOD_KIND.FRICTION
      ) {
        modKind = 'ward-seal';
      } else {
        modKind = 'sympathy';
      }

      const scopeCfg = scopeForOccultModulate(radius);
      const resolved = resolveOccultEntities(session.world, loc.entityId, scopeCfg.scope, scopeCfg);
      const entities = resolved.map((r) => r.entity);
      const handle = session.nextModHandle++;
      const modVal =
        modKind === 'sympathy'
          ? clamp(strength > 0 ? 1 + strength : Math.max(0.2, 1 + strength * 0.5), 0.2, 4)
          : clamp(Math.abs(strength), 0.1, 1);

      for (const e of entities) {
        if (modKind === 'ward-seal') e.wardSeal.set(handle, modVal);
        else if (modKind === 'conceal') e.conceal.set(handle, modVal);
        else e.sympathy.set(handle, modVal);
      }

      session.mods.set(key, {
        handle,
        runId,
        channelId: info.channelId,
        kind: modKind,
        strength: modVal,
        shatterRatio,
        elapsed: 0,
        anchorId: loc.entityId,
        entities,
      });

      openCtx.setBandwidth(upkeepRate);
      openCtx.setOutLocus(encodeLocus(loc));
      session.emitRipple({
        ttl: 0.8,
        actorId: loc.entityId,
        radius: Math.max(1, radius),
        kind: 'modulate',
        concept: modKind,
        label: `${modKind} (${entities.length})`,
      });
      session.pushEvent({
        run: runId,
        type: 'modifier-apply',
        detail: `${modKind}=${modVal.toFixed(2)} bound on ${entities.length} entity(ies) from ${loc.entityId}`,
        node: Number(info.channelId),
        actorId: loc.entityId,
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
      const kind = paramAt(info.params, SENSOR_PARAM.kind, SENSOR_KIND.OMEN);
      const radius = paramAt(info.params, SENSOR_PARAM.radius, 3.0);
      const threshold = paramAt(info.params, SENSOR_PARAM.threshold, 1);
      const holdMode = paramAt(info.params, SENSOR_PARAM.holdMode, 0);
      const gain = clamp(paramAt(info.params, SENSOR_PARAM.gain, 1), 0, 1);

      if (holdMode > 0.5) {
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
        anchorId: loc.entityId,
        ready: 0,
      });
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushEvent({
        run: runId,
        type: 'activate',
        detail: `divination sensor (${holdMode > 0.5 ? 'hold' : 'instant'}, thresh=${threshold.toFixed(1)}) at ${loc.entityId}`,
        node: Number(info.channelId),
        actorId: loc.entityId,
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

      const linked = session.world.linksOf(loc.entityId).map((l) => l.entity.id);
      const ringIds = linked.length > 0 ? [loc.entityId, ...linked] : [loc.entityId];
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
        anchorId: loc.entityId,
        ringIds,
        ringCursor: 0,
        timer: cooldown,
        firedOnce: false,
      });
      openCtx.setBandwidth(rate);
      openCtx.setOutLocus(encodeLocus(loc));
      return;
    }

    // ---- delay (B_eff = 0 sealed hold) ----
    if (info.conceptId === conceptIds.delay) {
      const duration = clamp(paramAt(info.params, DELAY_PARAM.duration, 1.0), 0.02, 20);
      const vizId = session.nextVizId++;
      session.delays.set(key, {
        vizId,
        runId,
        channelId: info.channelId,
        duration,
        elapsed: 0,
        anchorId: loc.entityId,
      });
      openCtx.setBandwidth(0);
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushEvent({
        run: runId,
        type: 'activate',
        detail: `ritual delay armed (${duration.toFixed(2)}s) at ${loc.entityId}`,
        node: Number(info.channelId),
        actorId: loc.entityId,
      });
      return;
    }

    // ---- contact (Concept #8: IMPACT / PIERCE / BOUNCE / EXPIRE) ----
    if (info.conceptId === conceptIds.contact) {
      const mode = Math.round(paramAt(info.params, CONTACT_PARAM.mode, CONTACT_MODE.IMPACT));
      const gain = clamp(paramAt(info.params, CONTACT_PARAM.gain, 1), 0, 1);
      const isHold = mode === CONTACT_MODE.PIERCE || mode === CONTACT_MODE.BOUNCE;
      if (isHold) {
        // Explicit B_eff = 0 sealed hold accumulating FLOW until a tie-hop arrival!
        openCtx.setBandwidth(0);
        const rec = findOccultThreadRecord(session, runId, loc);
        const vizId = session.nextVizId++;
        session.contacts.set(key, {
          vizId,
          runId,
          channelId: info.channelId,
          mode,
          gain,
          threadId: rec?.id ?? extractThreadIdFromRite(loc.rite) ?? session.latestThreadByRun.get(runId) ?? null,
          lastSeenHop: rec?.hopCount ?? 0,
          anchorId: loc.entityId,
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
      deliverOccultEmit(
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
      const loc = resolveOccultLocus(session.world, info.inLocus);
      const kind = paramAt(info.params, SENSOR_PARAM.kind, SENSOR_KIND.OMEN);
      const radius = paramAt(info.params, SENSOR_PARAM.radius, 3.0);
      const threshold = paramAt(info.params, SENSOR_PARAM.threshold, 1);
      const gain = clamp(paramAt(info.params, SENSOR_PARAM.gain, 1), 0, 1);
      const { value, peakEntityId } = senseOccultSignal(session.world, loc.entityId, kind, radius);
      outCtx.consume(0);
      if (value >= threshold) {
        const hitLoc: OccultLocusData = {
          kind: 'occult',
          entityId: peakEntityId,
          fromEntity: loc.entityId,
        };
        outCtx.setOutLocus(encodeLocus(hitLoc));
        outCtx.addMatch(encodeLocus(hitLoc), gain);
        session.emitRipple({
          ttl: 0.65,
          actorId: peakEntityId,
          radius: 1.0,
          kind: 'fire',
          concept: 'sensor',
          label: `omen>=${threshold.toFixed(0)}`,
        });
      }
      return;
    }

    if (info.conceptId === conceptIds.contact) {
      const mode = Math.round(paramAt(info.params, CONTACT_PARAM.mode, CONTACT_MODE.IMPACT));
      const gain = clamp(paramAt(info.params, CONTACT_PARAM.gain, 1), 0, 1);
      evaluateOccultContact(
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

    // ---- Continuous projectile stream in 0D ----
    const jet = session.jets.get(key);
    if (jet !== undefined) {
      if (info.budget > 0) {
        deliverOccultEmit(
          session,
          runId,
          info.channelId,
          measureName,
          [jet.radius, SHAPE.SPHERE, 0, 0.8, 1, 0, 0, 0],
          info.budget,
          info.inLocus,
          outCtx,
          'bloodline',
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

      const arrivedSteps: Array<{ entityId: string; fromEntity: string }> = [];
      if (!th.stopped) {
        th.timer += info.dTau;
        while (!th.stopped && th.timer >= th.stepDelay) {
          th.timer -= th.stepDelay;
          if (!th.nextId || th.stepsLeft <= 0) {
            th.stopped = true;
            break;
          }
          const prev = th.currentId;
          const arrived = th.nextId;
          const target = session.world.entity(arrived);
          if (th.visited.has(arrived)) {
            th.echoLeft = Math.max(0, th.echoLeft - 1);
          }
          th.visited.add(arrived);
          th.fromId = prev;
          th.currentId = arrived;
          th.stepsLeft--;
          arrivedSteps.push({ entityId: arrived, fromEntity: prev });

          // Strong unconcealed ward seal halts the ritual thread upon arrival
          const ward = target ? session.world.wardOf(target) : 0;
          if (ward > 0.6 && th.conceal < ward * 0.7) {
            th.nextId = null;
            th.stopped = true;
          } else if (th.stepsLeft <= 0) {
            th.nextId = null;
            th.stopped = true;
          } else {
            th.nextId = pickNextEntity(session.world, th);
            if (!th.nextId) th.stopped = true;
          }
        }
      }

      syncRitualViz(session.world, th);
      const rec = session.threadRecords.get(th.threadId);
      if (rec) {
        rec.currentEntityId = th.currentId;
        rec.fromEntityId = th.fromId;
        if (arrivedSteps.length > 0) {
          const lastStep = arrivedSteps[arrivedSteps.length - 1]!;
          rec.hopCount += arrivedSteps.length;
          rec.lastHopEntityId = lastStep.entityId;
          rec.lastHopFromId = lastStep.fromEntity;
        }
        if (th.stopped) {
          rec.completed = true;
          rec.expiredNaturally = th.stepsLeft <= 0;
          rec.haltedEarly = th.stepsLeft > 0;
        }
      }

      const curLoc: OccultLocusData = {
        kind: 'occult',
        entityId: th.currentId,
        fromEntity: th.fromId,
        rite: packThreadRite(th.threadId, th.rite),
      };
      outCtx.setOutLocus(encodeLocus(curLoc));

      if (th.stopped) {
        outCtx.consume(0);
        for (const st of arrivedSteps) {
          session.emitRipple({
            ttl: 0.65,
            actorId: st.entityId,
            radius: 0.9,
            kind: 'contact',
            concept: measureName,
            label: `rite -> ${st.entityId}`,
          });
          session.pushEvent({
            run: runId,
            type: 'carrier-contact',
            detail: `ritual#${th.vizId} reached ${st.entityId} from ${st.fromEntity}`,
            node: Number(info.channelId),
            actorId: st.entityId,
          });
        }
        session.emitRipple({
          ttl: 0.75,
          actorId: th.currentId,
          radius: 1.1,
          kind: 'rest',
          concept: measureName,
          label: `unseal @ ${th.currentId}`,
        });
        session.pushEvent({
          run: runId,
          type: 'carrier-end',
          detail: `ritual#${th.vizId} concluded at ${th.currentId} (${th.visited.size - 1} step(s))`,
          node: Number(info.channelId),
          actorId: th.currentId,
        });
        // Unseal 100% of remaining charge cleanly to REST (zero terminus MatchSpill!)
        outCtx.close();
        return;
      }

      if (arrivedSteps.length > 0) {
        if (th.isProjectile) {
          // Pure decoupled projectile carrier: record hops for downstream `contact(PIERCE|BOUNCE)`,
          // consume upkeep slice without emitting MatchSpill on projectile's absent MATCH exit.
          outCtx.consume(info.budget);
          session.recordAbsorbed(measureName, info.budget, runId);
          for (const st of arrivedSteps) {
            session.emitRipple({
              ttl: 0.6,
              actorId: st.entityId,
              radius: 0.85,
              kind: 'contact',
              concept: measureName,
              label: `rite -> ${st.entityId}`,
            });
            session.pushEvent({
              run: runId,
              type: 'carrier-contact',
              detail: `bolt-ritual#${th.vizId} traversed ${st.fromEntity} -> ${st.entityId}`,
              node: Number(info.channelId),
              actorId: st.entityId,
            });
          }
          return;
        }

        outCtx.consume(0);
        const share = 1.0 / arrivedSteps.length;
        for (const st of arrivedSteps) {
          const hopLoc: OccultLocusData = {
            kind: 'occult',
            entityId: st.entityId,
            fromEntity: st.fromEntity,
            rite: packThreadRite(th.threadId, th.rite),
          };
          outCtx.addMatch(encodeLocus(hopLoc), share);
          session.emitRipple({
            ttl: 0.6,
            actorId: st.entityId,
            radius: 0.85,
            kind: 'contact',
            concept: measureName,
            label: `rite -> ${st.entityId}`,
          });
          session.pushEvent({
            run: runId,
            type: 'carrier-contact',
            detail: `ritual#${th.vizId} traversed ${st.fromEntity} -> ${st.entityId}`,
            node: Number(info.channelId),
            actorId: st.entityId,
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

      // Mid-tie propagation tick: consume upkeep slice with zero premature REST leak
      outCtx.consume(info.budget);
      session.recordAbsorbed(measureName, info.budget, runId);
      return;
    }

    // ---- emit ----
    if (info.conceptId === conceptIds.emit) {
      const em = session.emitters.get(key);
      if (em) em.elapsed += Math.max(0, info.dTau);
      deliverOccultEmit(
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
      const loc = resolveOccultLocus(session.world, info.inLocus);
      sens.anchorId = loc.entityId;
      const { value, peakEntityId } = senseOccultSignal(
        session.world,
        sens.anchorId,
        sens.kind,
        sens.radius,
      );
      sens.ready = clamp(value / Math.max(sens.threshold, 1e-6), 0, 1);

      if (sens.holdMode > 0.5) {
        if (value >= sens.threshold) {
          const hitLoc: OccultLocusData = {
            kind: 'occult',
            entityId: peakEntityId,
            fromEntity: sens.anchorId,
          };
          outCtx.consume(0);
          outCtx.setOutLocus(encodeLocus(hitLoc));
          outCtx.addMatch(encodeLocus(hitLoc), sens.gain);
          outCtx.close();
          session.emitRipple({
            ttl: 0.8,
            actorId: peakEntityId,
            radius: 1.2,
            kind: 'fire',
            concept: 'sensor',
            label: `omen (${value.toFixed(1)})`,
          });
          session.pushEvent({
            run: runId,
            type: 'fire',
            detail: `divination triggered at ${peakEntityId} (${value.toFixed(1)} >= ${sens.threshold.toFixed(1)})`,
            node: Number(info.channelId),
            actorId: peakEntityId,
          });
        }
        return;
      }

      outCtx.consume(0);
      if (value >= sens.threshold) {
        const hitLoc: OccultLocusData = {
          kind: 'occult',
          entityId: peakEntityId,
          fromEntity: sens.anchorId,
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

      const inLoc = resolveOccultLocus(session.world, info.inLocus);
      if (inLoc.entityId !== per.anchorId) {
        per.anchorId = inLoc.entityId;
        const linked = session.world.linksOf(per.anchorId).map((l) => l.entity.id);
        per.ringIds = linked.length > 0 ? [per.anchorId, ...linked] : [per.anchorId];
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
        const pulseLoc: OccultLocusData = {
          kind: 'occult',
          entityId: targetId,
          fromEntity: per.anchorId,
        };
        outCtx.consume(0);
        outCtx.setOutLocus(encodeLocus(pulseLoc));
        outCtx.addMatch(encodeLocus(pulseLoc), 1.0);
        session.emitRipple({
          ttl: 0.55,
          actorId: targetId,
          radius: 0.9,
          kind: 'fire',
          concept: measureName,
          label: 'rite-pulse',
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
          label: 'omen release',
        });
        session.pushEvent({
          run: runId,
          type: 'fire',
          detail: `ritual delay expired (${d.duration.toFixed(2)}s) at ${d.anchorId}`,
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
        const inLoc = resolveOccultLocus(session.world, info.inLocus);
        hold.anchorId = inLoc.entityId;
        if (!hold.threadId) {
          hold.threadId =
            extractThreadIdFromRite(inLoc.rite) ??
            session.latestThreadByRun.get(runId) ??
            null;
        }
        const rec = hold.threadId ? session.threadRecords.get(hold.threadId) : undefined;
        if (rec && rec.hopCount > hold.lastSeenHop) {
          hold.lastSeenHop = rec.hopCount;
          const hopLoc: OccultLocusData = {
            kind: 'occult',
            entityId: rec.lastHopEntityId ?? rec.currentEntityId,
            fromEntity: rec.lastHopFromId ?? rec.fromEntityId,
            rite: packThreadRite(rec.id, inLoc.rite),
          };
          outCtx.consume(0);
          outCtx.setOutLocus(encodeLocus(hopLoc));
          outCtx.addMatch(encodeLocus(hopLoc), hold.gain);
          outCtx.close();
          session.emitRipple({
            ttl: 0.65,
            actorId: hopLoc.entityId,
            radius: 0.95,
            kind: 'match',
            concept: measureName,
            label: mode === CONTACT_MODE.PIERCE ? 'pierce-rite' : 'bounce-rite',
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

      evaluateOccultContact(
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
        rec.expiredNaturally = th.stepsLeft <= 0;
        rec.haltedEarly = th.stepsLeft > 0;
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
      for (const e of mod.entities) {
        if (mod.kind === 'ward-seal') e.wardSeal.delete(mod.handle);
        else if (mod.kind === 'conceal') e.conceal.delete(mod.handle);
        else e.sympathy.delete(mod.handle);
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
        detail: `${mod.kind} revoked (${reasonStr}) from ${mod.entities.length} entity(ies)`,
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
    const weightsByEntity = new Map<string, number>();
    for (const entry of entries) {
      if (!Number.isFinite(entry.weight) || !(entry.weight > 0)) continue;
      const loc = decodeLocus(entry.locus);
      if (isOccultLocus(loc) && session.world.entity(loc.entityId)) {
        weightsByEntity.set(
          loc.entityId,
          (weightsByEntity.get(loc.entityId) ?? 0) + entry.weight,
        );
      }
    }

    const uniqueIds = [...weightsByEntity.keys()].sort();
    if (uniqueIds.length === 0) {
      const fallback = session.world.entityList()[0]?.id ?? 'altar';
      sink.write(encodeLocus({ kind: 'occult', entityId: fallback }));
      return true;
    }

    if (uniqueIds.length === 1) {
      sink.write(encodeLocus({ kind: 'occult', entityId: uniqueIds[0]! }));
      return true;
    }

    // Prefer a common resonant / altar anchor shared by all arriving sympathetic threads
    const sets = uniqueIds.map(
      (id) => new Set([id, ...session.world.linksOf(id).map((l) => l.entity.id)]),
    );
    const commonCandidates = [...sets[0]!].filter((cand) => sets.every((s) => s.has(cand))).sort();

    let bestId: string | null = null;
    let bestScore = -1;
    for (const cand of commonCandidates) {
      const ent = session.world.entity(cand);
      const score = (ent?.resonance ?? 0) + (ent?.kind === 'altar' ? 50 : 0);
      if (score > bestScore + 1e-12) {
        bestScore = score;
        bestId = cand;
      }
    }

    if (bestId === null) {
      let bestWeight = -1;
      for (const id of uniqueIds) {
        const w = weightsByEntity.get(id) ?? 0;
        if (w > bestWeight) {
          bestWeight = w;
          bestId = id;
        }
      }
    }

    const chosen = bestId ?? uniqueIds[0]!;
    sink.write(encodeLocus({ kind: 'occult', entityId: chosen }));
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
    const entityId = isOccultLocus(decoded) ? decoded.entityId : undefined;
    session.recordCancelResidual(measureName, info.amount, runId, entityId);
  });

  return ab.build();
}
