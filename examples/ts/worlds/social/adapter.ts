/**
 * Pure 0D OGMR Specialized World-Adapter for `SocialWorld`
 * (`worlds/social/adapter.ts` -- `ogmr.social.v1`).
 *
 * ZERO spatial coordinates, vectors, or layout hints are read or produced anywhere in this
 * adapter. Every locus is a pure 0D `SocialLocusData` (`scope`, `actorId`, optional
 * `targetActorId`, `factionId`, `depth`, `fromActor`, `topic`) encoded via `kits/locus.ts`.
 *
 * Uses OGMR native Adapter Specialization with zero global IN/OUT fallbacks:
 * - Strict coverage (`IN | OUT_CONCEPT | OUT_NONE | LOCUS_TOTAL`) + `UnhandledLocusPolicy.REST`
 * - Strict codec-validated `classifySocialLocus` dispatching across all 6 `SOCIAL_LOCUS_TAG`
 *   scopes (matching `decodeLocus`)
 * - Per-measure `setInHandler` and `OUT(NONE)` `setOutHandler` across all 12 native measures
 * - Modular per-concept `setOutHandler` covering all 22 `ogmr.social.v1` concepts, with native
 *   per-scope (`RIVALS` mobilize, `EDGE` forge_pact) and per-measure (`express`, `propagate`,
 *   `sense_measure`) specializations
 * - Homogeneous per-scope `setMergeLociForLocus` for all 6 `SOCIAL_LOCUS_TAG` values +
 *   heterogeneous global `setMergeLoci` fallback
 * - Exact open-system conservation (`0.0e+0` imbalance, zero diagnostics, honest saturation,
 *   and full `cancelResidual` tracking).
 */
import {
  Adapter,
  AdapterBuilder,
  AdapterStrictFlags,
  CloseReason,
  CONCEPT_ID_NONE,
  Context,
  FlowKind,
  LOCUS_TAG_ANY,
  MEASURE_ID_NONE,
  UnhandledLocusPolicy,
  type CancelResidualInfo,
  type ChannelId,
  type DiagnosticInfo,
  type InHandler,
  type LocusMergeEntry,
  type LocusSink,
  type MeasureId,
  type OutChannelCloseInfo,
  type OutChannelContext,
  type OutConceptHandler,
  type OutNoneHandler,
} from '@ogmr/node';
import type { CompiledLexicon } from '../../presets/lexicon.ts';
import {
  classifySocialLocus,
  decodeLocus,
  encodeLocus,
  isSocialLocus,
  makeSocialLocusData,
  SOCIAL_LOCUS_TAG,
  withSocialScope,
  type SocialLocusData,
  type SocialScope,
} from '../../kits/locus.ts';
import { clamp } from '../../kits/util.ts';
import type {
  ChannelPulse,
  LedgerTotals,
  LiveWorldView,
  WorldEvent,
  WorldRipple,
} from '../spatial-adapter.ts';
import {
  HOSTILE_SOCIAL_MEASURES,
  isSocialMeasure,
  type Faction,
  type SocialInstitutionKind,
  type SocialInstitutionSpec,
  type SocialMeasureName,
  type SocialWorld,
} from './world.ts';

export type {
  ChannelPulse,
  LedgerTotals,
  LiveWorldView,
  WorldEvent,
  WorldRipple,
};

/* ========================================================================= */
/* 1. Exact 106-bit Compensated Ledger Primitives                            */
/* ========================================================================= */

export interface CompSum {
  sum: number;
  comp: number;
}

function makeCompSum(): CompSum {
  return { sum: 0, comp: 0 };
}

function compAdd(acc: CompSum, x: number): void {
  if (x === 0 || !Number.isFinite(x)) return;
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

function compDiff5(
  a: Readonly<CompSum>,
  b: Readonly<CompSum>,
  c: Readonly<CompSum>,
  d: Readonly<CompSum>,
  e: Readonly<CompSum>,
): number {
  return compSumExact([
    a.sum,
    a.comp,
    -b.sum,
    -b.comp,
    -c.sum,
    -c.comp,
    -d.sum,
    -d.comp,
    -e.sum,
    -e.comp,
  ]);
}

interface RunLedgerBucket {
  inflow: CompSum;
  absorbed: CompSum;
  unhandled: CompSum;
  cancelled: CompSum;
  conversionLoss: CompSum;
  entryMeasures: Set<MeasureId>;
}

export type SocialLedgerSnapshot = LedgerTotals & {
  held: number;
  cancelled: number;
  cancelledByMeasure: Record<string, number>;
  dissipated: Record<string, number>;
  maxImbalance: number;
};

/**
 * Computes exact Core conversion rate-shrinkage per unit of destination measure
 * along each optimal conversion path `(fromId -> toId)` in the compiled lexicon.
 */
function buildConversionShrinkTable(lexicon: CompiledLexicon): Map<string, { rate: number; shrinkPerOut: number }> {
  const out = new Map<string, { rate: number; shrinkPerOut: number }>();
  const adj = new Map<MeasureId, Array<{ to: MeasureId; rate: number; loss: number }>>();
  const allIds = new Set<MeasureId>();

  for (const id of lexicon.measureNames.keys()) {
    allIds.add(id);
  }
  for (const c of lexicon.doc.conversions ?? []) {
    const fromId = Object.hasOwn(lexicon.measures, c.from) ? lexicon.measures[c.from] : undefined;
    const toId = Object.hasOwn(lexicon.measures, c.to) ? lexicon.measures[c.to] : undefined;
    if (fromId === undefined || toId === undefined) continue;
    allIds.add(fromId);
    allIds.add(toId);
    let edges = adj.get(fromId);
    if (!edges) {
      edges = [];
      adj.set(fromId, edges);
    }
    edges.push({ to: toId, rate: c.rate, loss: c.loss ?? 0 });
  }

  for (const src of allIds) {
    const bestRate = new Map<MeasureId, number>([[src, 1]]);
    const bestShrink = new Map<MeasureId, number>([[src, 0]]);
    const visited = new Set<MeasureId>();

    while (visited.size < allIds.size) {
      let cur: MeasureId | null = null;
      let curRate = -1;
      for (const [id, r] of bestRate.entries()) {
        if (!visited.has(id) && r > curRate) {
          curRate = r;
          cur = id;
        }
      }
      if (cur === null || curRate <= 0) break;
      visited.add(cur);

      const curShrink = bestShrink.get(cur) ?? 0;
      for (const e of adj.get(cur) ?? []) {
        const nextRate = curRate * e.rate;
        if (!(nextRate > 0)) continue;
        const nextShrink = curShrink + curRate * Math.max(0, 1 - e.rate - e.loss);
        const prev = bestRate.get(e.to) ?? 0;
        if (nextRate > prev + 1e-15) {
          bestRate.set(e.to, nextRate);
          bestShrink.set(e.to, nextShrink);
        }
      }
    }

    for (const [dst, rate] of bestRate.entries()) {
      if (dst === src || !(rate > 0)) continue;
      const shrink = bestShrink.get(dst) ?? 0;
      out.set(`${src}:${dst}`, { rate, shrinkPerOut: shrink / rate });
    }
  }

  return out;
}

/* ========================================================================= */
/* 2. Internal State & Pure-0D Helpers                                       */
/* ========================================================================= */

const MAX_RIPPLES = 240;
const MAX_EVENTS = 400;
const MAX_PULSES = 512;

interface SocialRunConfig {
  readonly runId: number;
  readonly totalBudget: number;
  readonly initialLocus: SocialLocusData;
  readonly streamTicks: number;
}

interface InSupplyState {
  readonly runId: number;
  remaining: number;
  readonly perTick: number;
  ticksLeft: number;
}

interface HoldState {
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly duration: number;
  elapsed: number;
  anchorId: string;
}

interface PulseRepeatState {
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly totalBursts: number;
  remainingBursts: number;
  readonly interval: number;
  readonly totalDuration: number;
  elapsed: number;
  timer: number;
  anchorId: string;
  readonly firedLoci: SocialLocusData[];
}

interface PropagateState {
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly measureName: string;
  readonly originId: string;
  currentId: string;
  fromId: string;
  previewNextId: string | null;
  readonly topic?: string;
  readonly maxHops: number;
  readonly minTrust: number;
  readonly hopDelay: number;
  hopsDone: number;
  timer: number;
  readonly visited: Set<string>;
  readonly reached: SocialLocusData[];
  blockedByCensor: boolean;
  stopped: boolean;
}

interface ActiveInstitutionState {
  readonly handle: number;
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly kind: SocialInstitutionKind;
  readonly measureName: string;
  strength: number;
  anchorId: string;
  actorIds: string[];
  locus: SocialLocusData;
  spec: SocialInstitutionSpec;
}

interface ActiveSensorState {
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly conceptName: 'sense_measure' | 'sense_leader' | 'sense_swing';
  readonly timeout: number;
  elapsed: number;
  ready: number;
  anchorId: string;
}

interface ActiveEmitterState {
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly conceptName: string;
  readonly measureName: string;
  anchorId: string;
  elapsed: number;
}

interface GraphRippleInput {
  ttl: number;
  actorId?: string;
  radius: number;
  kind: WorldRipple['kind'];
  concept?: string;
  sign?: number;
  label?: string;
}

interface GraphEventInput {
  run: number;
  type: string;
  detail: string;
  instance?: number;
  node?: number;
  actorId?: string;
}

function setOwnNumber(rec: Record<string, number>, key: string, value: number): void {
  Object.defineProperty(rec, key, {
    value,
    enumerable: true,
    writable: true,
    configurable: true,
  });
}

function chKey(sourceTag: bigint, channelId: ChannelId): string {
  return `${sourceTag}:${channelId}`;
}

function paramAt(params: readonly number[], index: number, fallback: number): number {
  const v = params[index];
  return v !== undefined && Number.isFinite(v) ? v : fallback;
}

function runIdOf(session: SocialSession, sourceTag: bigint): number {
  return sourceTag !== 0n ? Number(sourceTag) : session.activeRunId;
}

const DYADIC_UNIT = 1125899906842624; // 2^50 exact in IEEE-754 binary64

/**
 * Produces `n` equal positive match gains quantized on the exact binary64 dyadic
 * grid `u / 2^50` (`0 <= u <= 2^50`), guaranteeing zero IEEE-754 rounding error
 * per gain and exact rational sum `sum(u_i) / 2^50 === capUnits / 2^50 <= 1.0`.
 */
function makeExactEqualGains(n: number, totalFraction = 1): number[] {
  const count = Math.floor(n);
  if (
    !Number.isFinite(count) ||
    count <= 0 ||
    !Number.isFinite(totalFraction) ||
    totalFraction <= 0
  ) {
    return [];
  }
  const capUnits = Math.min(DYADIC_UNIT, Math.floor(Math.min(1, totalFraction) * DYADIC_UNIT));
  if (capUnits <= 0) return [];
  const base = Math.floor(capUnits / count);
  const rem = capUnits - base * count;
  const out: number[] = [];
  for (let i = 0; i < count; i++) {
    const u = base + (i < rem ? 1 : 0);
    out.push(u / DYADIC_UNIT);
  }
  return out;
}

/**
 * Produces `count` geometrically decaying gains (`g_{k+1} / g_k ~ decay`) quantized
 * on the exact binary64 dyadic grid `u / 2^50` so every gain is exact in IEEE-754
 * binary64 and the exact rational sum is guaranteed `<= min(1, targetTotal) <= 1.0`
 * (leaving `1 - sum` cleanly for `REST` without ever triggering `MATCH_GAIN_CLAMPED`).
 */
function makeExactGeometricGains(count: number, decay: number, targetTotal = 0.9): number[] {
  const n = Math.max(1, Math.floor(count));
  const r = clamp(decay, 0.1, 0.95);
  const cap = clamp(targetTotal, 0.1, 1.0);
  const capUnits = Math.min(DYADIC_UNIT, Math.floor(cap * DYADIC_UNIT));
  if (capUnits <= 0) return [];
  const raw: number[] = [];
  let rawSum = 0;
  let cur = 1;
  for (let i = 0; i < n; i++) {
    raw.push(cur);
    rawSum += cur;
    cur *= r;
  }
  if (!(rawSum > 0) || !Number.isFinite(rawSum)) return [];

  let usedUnits = 0;
  const units: number[] = [];
  for (let i = 0; i < n; i++) {
    const remUnits = capUnits - usedUnits;
    if (remUnits <= 0) break;
    const u = Math.min(remUnits, Math.floor((raw[i]! / rawSum) * capUnits));
    if (u <= 0) continue;
    usedUnits += u;
    units.push(u);
  }
  const slack = capUnits - usedUnits;
  if (slack > 0 && units.length > 0) {
    units[0] = units[0]! + slack;
  }
  const out: number[] = [];
  for (let i = 0; i < units.length; i++) {
    out.push(units[i]! / DYADIC_UNIT);
  }
  return out;
}

function resolveSocialLocus(
  world: SocialWorld,
  bytes: Uint8Array,
  fallback?: SocialLocusData,
): SocialLocusData {
  const decoded = decodeLocus(bytes);
  if (isSocialLocus(decoded)) {
    const actorId = world.actor(decoded.actorId)
      ? decoded.actorId
      : fallback && world.actor(fallback.actorId)
        ? fallback.actorId
        : world.actorList()[0]?.id ?? decoded.actorId;
    return {
      ...decoded,
      actorId,
    };
  }
  if (fallback && world.actor(fallback.actorId)) {
    return { ...fallback };
  }
  const firstId = world.actorList()[0]?.id ?? 'tavern';
  return makeSocialLocusData(firstId, { scope: 'actor', fromActor: firstId });
}

const BRIDGE_SCOPE_MARKER = '__bridge__';

function resolveSocialTargets(world: SocialWorld, loc: SocialLocusData): string[] {
  if (loc.scope === 'edge' && loc.factionId === BRIDGE_SCOPE_MARKER) {
    return world.resolveScope('bridge', loc.actorId);
  }
  if (loc.scope === 'edge') {
    return world.resolveScope('edge', loc.actorId, loc.targetActorId);
  }
  if (loc.scope === 'faction' || loc.scope === 'rivals') {
    return world.resolveScope(loc.scope, loc.actorId, loc.factionId);
  }
  if (loc.scope === 'neighbors') {
    return world.resolveScope('neighbors', loc.actorId, undefined, loc.depth ?? 1);
  }
  return world.resolveScope(loc.scope, loc.actorId);
}

function pickPactEndpoints(
  world: SocialWorld,
  loc: SocialLocusData,
  actorIds: readonly string[],
): { fromId: string; toId: string } {
  const fromId = world.actor(loc.actorId) ? loc.actorId : actorIds[0] ?? 'tavern';
  if (loc.targetActorId && loc.targetActorId !== fromId && world.actor(loc.targetActorId)) {
    return { fromId, toId: loc.targetActorId };
  }
  if (loc.fromActor && loc.fromActor !== fromId && world.actor(loc.fromActor)) {
    return { fromId: loc.fromActor, toId: fromId };
  }
  const secondFromScope = actorIds.find((id) => id !== fromId && world.actor(id));
  if (secondFromScope) {
    return { fromId, toId: secondFromScope };
  }
  const bridge = world.resolveScope('bridge', fromId).find((id) => id !== fromId);
  if (bridge) {
    return { fromId, toId: bridge };
  }
  const fromActor = world.actor(fromId);
  const crossFaction = world
    .actorList()
    .find((a) => a.id !== fromId && a.faction !== fromActor?.faction);
  const fallback = crossFaction?.id ?? world.actorList().find((a) => a.id !== fromId)?.id ?? fromId;
  return { fromId, toId: fallback };
}

function evaluateMeasureSensorFallback(
  world: SocialWorld,
  measureName: string,
  params: readonly number[],
  loc: SocialLocusData,
): SocialSensorEvalResult {
  if (!isSocialMeasure(measureName)) {
    return {
      matched: false,
      peakActorId: loc.actorId,
      matchedIds: [],
      readiness: 0,
      label: 'unsupported',
    };
  }
  return evaluateTypedMeasureSensor(world, measureName, params, loc);
}

function evaluateLeaderSensor(
  world: SocialWorld,
  loc: SocialLocusData,
): SocialSensorEvalResult {
  const actorIds = resolveSocialTargets(world, loc);
  const res = world.senseLeader(actorIds);
  return {
    matched: res.leaderId !== null,
    peakActorId: res.leaderId ?? loc.actorId,
    matchedIds: res.leaderId ? [res.leaderId] : [],
    readiness: res.leaderId !== null ? 1 : 0,
    label: res.leaderId ? `leader:${res.leaderId}` : 'no-leader',
  };
}

function evaluateSwingSensor(
  world: SocialWorld,
  loc: SocialLocusData,
): SocialSensorEvalResult {
  const actorIds = resolveSocialTargets(world, loc);
  const res = world.senseSwing(actorIds);
  const swingTarget = res.swingIds[0] ?? res.lowestConvictionId ?? loc.actorId;
  return {
    matched: res.triggered,
    peakActorId: swingTarget,
    matchedIds: res.swingIds,
    readiness: res.triggered ? 1 : clamp(res.score / 100, 0, 0.9),
    label: res.triggered ? `swing:${swingTarget}` : 'no-swing',
  };
}

function emitSocialSensorMatches(
  world: SocialWorld,
  loc: SocialLocusData,
  matchedIds: readonly string[],
  peakActorId: string,
  outCtx: OutChannelContext,
): void {
  const targets = matchedIds.length > 0 ? [...matchedIds] : [peakActorId];
  const gains = makeExactEqualGains(targets.length, 1.0);
  const originSpeaker = loc.fromActor ?? loc.actorId;

  for (let i = 0; i < targets.length; i++) {
    const targetId = targets[i]!;
    const targetActor = world.actor(targetId);
    let peerId: string | undefined;
    if (targets.length >= 2) {
      peerId =
        targets.find((id) => id !== targetId && world.actor(id)?.faction !== targetActor?.faction) ??
        targets[(i + 1) % targets.length];
    }
    const hitLoc = makeSocialLocusData(targetId, {
      scope: 'actor',
      fromActor: originSpeaker,
      ...(peerId !== undefined && peerId !== targetId ? { targetActorId: peerId } : {}),
      ...(loc.topic !== undefined ? { topic: loc.topic } : {}),
    });
    const encoded = encodeLocus(hitLoc);
    if (i === 0 || targetId === peakActorId) {
      outCtx.setOutLocus(encoded);
    }
    outCtx.addMatch(encoded, gains[i]!);
  }
}

function syncPropagationThreadViz(world: SocialWorld, st: PropagateState): void {
  if (st.stopped || !st.previewNextId) {
    world.activeThreads.delete(st.vizId);
  } else {
    world.activeThreads.set(st.vizId, {
      id: st.vizId,
      fromId: st.currentId,
      toId: st.previewNextId,
      progress: clamp(st.timer / Math.max(st.hopDelay, 1e-4), 0, 1),
      hops: st.hopsDone,
      stealth: 0,
      measure: st.measureName,
    });
  }
  world.syncThreadArray();
}

/* ========================================================================= */
/* 3. Per-World Mutable `SocialSession`                                      */
/* ========================================================================= */

export class SocialSession {
  readonly world: SocialWorld;
  readonly lexicon: CompiledLexicon;

  time = 0;
  activeRunId = 1;
  defaultBudget = 100;

  readonly runConfigs = new Map<bigint, SocialRunConfig>();
  readonly inChannels = new Map<string, InSupplyState>();
  readonly holds = new Map<string, HoldState>();
  readonly repeats = new Map<string, PulseRepeatState>();
  readonly propagations = new Map<string, PropagateState>();
  readonly institutions = new Map<string, ActiveInstitutionState>();
  readonly sensors = new Map<string, ActiveSensorState>();
  readonly emitters = new Map<string, ActiveEmitterState>();

  readonly inflow = new Map<string, number>();
  readonly absorbed = new Map<string, number>();
  readonly unhandled = new Map<string, number>();
  readonly compCancelledByMeasure = new Map<string, CompSum>();
  readonly compTotalInflow: CompSum = makeCompSum();
  readonly compTotalAbsorbed: CompSum = makeCompSum();
  readonly compTotalUnhandled: CompSum = makeCompSum();
  readonly compTotalCancelled: CompSum = makeCompSum();
  readonly compFallbackCancelled: CompSum = makeCompSum();
  readonly compTotalConversionLoss: CompSum = makeCompSum();
  readonly runLedgers = new Map<number, RunLedgerBucket>();
  readonly activeRunIds = new Set<number>();
  readonly diagnostics: DiagnosticInfo[] = [];
  maxImbalance = 0;

  private readonly conversionShrink: Map<string, { rate: number; shrinkPerOut: number }>;
  private readonly rawRipples: WorldRipple[] = [];
  private readonly rawEvents: WorldEvent[] = [];
  private readonly rawPulses: ChannelPulse[] = [];
  private nextVizId = 1;
  private nextHandleId = 1;

  constructor(world: SocialWorld, lexicon: CompiledLexicon) {
    this.world = world;
    this.lexicon = lexicon;
    this.conversionShrink = buildConversionShrinkTable(lexicon);
  }

  allocVizId(): number {
    return this.nextVizId++;
  }

  allocHandle(): number {
    return this.nextHandleId++;
  }

  registerRun(
    runId: number,
    budget: number,
    locus: SocialLocusData,
    streamTicks = 1,
  ): void {
    const cleanBudget = Number.isFinite(budget) && budget > 0 ? budget : 0;
    const cleanTicks = Math.max(1, Math.round(Number.isFinite(streamTicks) ? streamTicks : 1));
    this.runConfigs.set(BigInt(runId), {
      runId,
      totalBudget: cleanBudget,
      initialLocus: { ...locus },
      streamTicks: cleanTicks,
    });
    this.runLedgers.delete(runId);
    this.activeRunIds.add(runId);
  }

  unregisterRun(runId: number, cancelled = false, cancelThrew = false): void {
    this.activeRunIds.delete(runId);
    const b = this.runLedgers.get(runId);
    if (b) {
      this.runLedgers.delete(runId);
      const diff = compDiff4(b.inflow, b.absorbed, b.unhandled, b.cancelled);
      const netResidual = compDiff5(
        b.inflow,
        b.absorbed,
        b.unhandled,
        b.cancelled,
        b.conversionLoss,
      );
      const coreDrained = compValue(b.cancelled);
      if (cancelled && (cancelThrew || coreDrained === 0) && netResidual > 0) {
        compAdd(this.compFallbackCancelled, netResidual);
      } else if (diff < 0 && -diff > this.maxImbalance) {
        this.maxImbalance = -diff;
      }
    }
    this.runConfigs.delete(BigInt(runId));
  }

  hasActiveChannels(runId: number): boolean {
    for (const s of this.inChannels.values()) if (s.runId === runId) return true;
    for (const s of this.holds.values()) if (s.runId === runId) return true;
    for (const s of this.repeats.values()) if (s.runId === runId) return true;
    for (const s of this.propagations.values()) if (s.runId === runId) return true;
    for (const s of this.institutions.values()) if (s.runId === runId) return true;
    for (const s of this.sensors.values()) if (s.runId === runId) return true;
    for (const s of this.emitters.values()) if (s.runId === runId) return true;
    return false;
  }

  stepVisuals(dt: number): void {
    if (!(dt > 0) || !Number.isFinite(dt)) return;
    this.time += dt;
    for (let i = this.rawRipples.length - 1; i >= 0; i--) {
      const r = this.rawRipples[i]!;
      if (this.time - r.t >= r.ttl) {
        this.rawRipples.splice(i, 1);
      }
    }
    this.world.syncThreadArray();
  }

  private ensureRunLedger(runId: number): RunLedgerBucket {
    let b = this.runLedgers.get(runId);
    if (!b) {
      b = {
        inflow: makeCompSum(),
        absorbed: makeCompSum(),
        unhandled: makeCompSum(),
        cancelled: makeCompSum(),
        conversionLoss: makeCompSum(),
        entryMeasures: new Set<MeasureId>(),
      };
      this.runLedgers.set(runId, b);
    }
    return b;
  }

  recordInflow(
    measure: string,
    amount: number,
    runId = this.activeRunId,
    measureId?: MeasureId,
  ): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    this.inflow.set(measure, (this.inflow.get(measure) ?? 0) + amount);
    compAdd(this.compTotalInflow, amount);
    this.activeRunIds.add(runId);
    const b = this.ensureRunLedger(runId);
    compAdd(b.inflow, amount);
    if (measureId !== undefined) {
      b.entryMeasures.add(measureId);
    }
  }

  recordConversionTraffic(outMeasureId: MeasureId, amount: number, runId = this.activeRunId): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    const b = this.runLedgers.get(runId);
    if (!b || b.entryMeasures.size === 0 || b.entryMeasures.has(outMeasureId)) return;
    let bestRate = -1;
    let bestShrinkPerOut = 0;
    for (const fromId of b.entryMeasures) {
      const entry = this.conversionShrink.get(`${fromId}:${outMeasureId}`);
      if (entry && entry.rate > bestRate) {
        bestRate = entry.rate;
        bestShrinkPerOut = entry.shrinkPerOut;
      }
    }
    if (bestShrinkPerOut > 0) {
      const loss = amount * bestShrinkPerOut;
      compAdd(b.conversionLoss, loss);
      compAdd(this.compTotalConversionLoss, loss);
    }
  }

  recordAbsorbed(measure: string, amount: number, runId = this.activeRunId): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    this.absorbed.set(measure, (this.absorbed.get(measure) ?? 0) + amount);
    compAdd(this.compTotalAbsorbed, amount);
    this.activeRunIds.add(runId);
    compAdd(this.ensureRunLedger(runId).absorbed, amount);
  }

  recordUnhandled(measure: string, amount: number, runId = this.activeRunId): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    this.unhandled.set(measure, (this.unhandled.get(measure) ?? 0) + amount);
    compAdd(this.compTotalUnhandled, amount);
    this.activeRunIds.add(runId);
    compAdd(this.ensureRunLedger(runId).unhandled, amount);
  }

  recordCancelResidual(
    measure: string,
    amount: number,
    runId = this.activeRunId,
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
    compAdd(this.ensureRunLedger(runId).cancelled, amount);
    this.pushEvent({
      run: runId,
      type: 'cancel-residual',
      detail: `cancelled ${amount.toFixed(3)} ${measure}${actorId ? ` @ ${actorId}` : ''}`,
      ...(actorId !== undefined ? { actorId } : {}),
    });
  }

  getRunResidual(runId: number): number {
    if (!this.activeRunIds.has(runId)) return 0;
    const b = this.runLedgers.get(runId);
    if (!b) return 0;
    return Math.max(
      0,
      compDiff5(b.inflow, b.absorbed, b.unhandled, b.cancelled, b.conversionLoss),
    );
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
      if (v > 0) setOwnNumber(out, m, v);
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
      cancelled: compMerge(this.compTotalCancelled, this.compFallbackCancelled),
    };
  }

  emitRipple(r: GraphRippleInput): void {
    const ripple = {
      t: this.time,
      ttl: r.ttl,
      radius: r.radius,
      kind: r.kind,
      ...(r.actorId !== undefined ? { actorId: r.actorId } : {}),
      ...(r.concept !== undefined ? { concept: r.concept } : {}),
      ...(r.sign !== undefined ? { sign: r.sign } : {}),
      ...(r.label !== undefined ? { label: r.label } : {}),
    } as WorldRipple;
    this.rawRipples.push(ripple);
    if (this.rawRipples.length > MAX_RIPPLES) {
      this.rawRipples.splice(0, this.rawRipples.length - MAX_RIPPLES);
    }
  }

  pushEvent(ev: GraphEventInput): void {
    const event = {
      t: this.time,
      run: ev.run,
      type: ev.type,
      detail: ev.detail,
      ...(ev.instance !== undefined ? { instance: ev.instance } : {}),
      ...(ev.node !== undefined ? { node: ev.node } : {}),
      ...(ev.actorId !== undefined ? { actorId: ev.actorId } : {}),
    } as WorldEvent;
    this.rawEvents.push(event);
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
    const carriers: LiveWorldView['carriers'] = [];
    for (const p of this.propagations.values()) {
      carriers.push({
        id: p.vizId,
        run: p.runId,
        instance: 1,
        node: Number(p.channelId),
        actorId: p.currentId,
        radius: 0.14,
        concept: p.measureName,
      });
    }

    const emitters: LiveWorldView['emitters'] = [];
    for (const em of this.emitters.values()) {
      emitters.push({
        id: em.vizId,
        run: em.runId,
        instance: 1,
        node: Number(em.channelId),
        actorId: em.anchorId,
        radius: 1.0,
        coneCos: -1,
        parts: [{ concept: em.measureName, sign: 1 }],
        progress: clamp(em.elapsed / 1.5, 0, 1),
      });
    }

    const modifiers: LiveWorldView['modifiers'] = [];
    for (const inst of this.institutions.values()) {
      modifiers.push({
        id: inst.vizId,
        run: inst.runId,
        instance: 1,
        node: Number(inst.channelId),
        actorId: inst.anchorId,
        radius: 1.35,
        coneCos: -1,
        concept: inst.kind,
        strength: inst.strength,
      });
    }

    const gates: LiveWorldView['gates'] = [];
    for (const h of this.holds.values()) {
      gates.push({
        id: h.vizId,
        run: h.runId,
        instance: 1,
        node: Number(h.channelId),
        actorId: h.anchorId,
        radius: 0.9,
        coneCos: -1,
        trigger: 'hold',
        ready: clamp(h.elapsed / Math.max(h.duration, 1e-4), 0, 1),
      });
    }
    for (const r of this.repeats.values()) {
      gates.push({
        id: r.vizId,
        run: r.runId,
        instance: 1,
        node: Number(r.channelId),
        actorId: r.anchorId,
        radius: 0.95,
        coneCos: -1,
        trigger: 'pulse_repeat',
        ready: clamp(
          (r.totalBursts - r.remainingBursts + clamp(r.timer / Math.max(r.interval, 1e-4), 0, 1)) /
            Math.max(r.totalBursts, 1),
          0,
          1,
        ),
      });
    }
    for (const s of this.sensors.values()) {
      gates.push({
        id: s.vizId,
        run: s.runId,
        instance: 1,
        node: Number(s.channelId),
        actorId: s.anchorId,
        radius: 1.0,
        coneCos: -1,
        trigger: s.conceptName,
        ready: s.ready,
      });
    }

    return { carriers, emitters, modifiers, gates, joins: [] };
  }

  getRipples(): WorldRipple[] {
    return this.rawRipples.filter((r) => this.time - r.t < r.ttl);
  }

  getEvents(): WorldEvent[] {
    return this.rawEvents.slice();
  }

  getPulses(): ChannelPulse[] {
    return this.rawPulses.slice();
  }

  drainPulses(): ChannelPulse[] {
    return this.rawPulses.splice(0, this.rawPulses.length);
  }

  getLedger(): SocialLedgerSnapshot {
    const toObj = (m: Map<string, number>): Record<string, number> => {
      const rec: Record<string, number> = {};
      for (const [k, v] of m) setOwnNumber(rec, k, v);
      return rec;
    };
    const inflow = toObj(this.inflow);
    const absorbed = toObj(this.absorbed);
    const unhandled = toObj(this.unhandled);
    const heldAcc = makeCompSum();
    let perRunMaxExcess = 0;
    for (const runId of this.activeRunIds) {
      const rHeld = this.getRunResidual(runId);
      if (rHeld > 0) compAdd(heldAcc, rHeld);
      const rExcess = this.getRunExcess(runId);
      if (rExcess > perRunMaxExcess) perRunMaxExcess = rExcess;
    }
    const compCancelled = compMerge(this.compTotalCancelled, this.compFallbackCancelled);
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
    const convLoss = compValue(this.compTotalConversionLoss);
    return {
      inflow,
      absorbed,
      unhandled,
      held: compValue(heldAcc),
      cancelled: compValue(compCancelled),
      cancelledByMeasure: this.getCancelledByMeasure(),
      dissipated: convLoss > 1e-9 ? { conversion: convLoss } : {},
      diagnostics: this.diagnostics.length,
      maxImbalance: this.maxImbalance,
    };
  }

  reset(): void {
    for (const inst of this.institutions.values()) {
      this.world.removeInstitution(inst.handle);
    }
    for (const p of this.propagations.values()) {
      this.world.activeThreads.delete(p.vizId);
    }
    this.world.syncThreadArray();

    this.runConfigs.clear();
    this.inChannels.clear();
    this.holds.clear();
    this.repeats.clear();
    this.propagations.clear();
    this.institutions.clear();
    this.sensors.clear();
    this.emitters.clear();

    this.inflow.clear();
    this.absorbed.clear();
    this.unhandled.clear();
    this.compCancelledByMeasure.clear();
    this.compTotalInflow.sum = 0;
    this.compTotalInflow.comp = 0;
    this.compTotalAbsorbed.sum = 0;
    this.compTotalAbsorbed.comp = 0;
    this.compTotalUnhandled.sum = 0;
    this.compTotalUnhandled.comp = 0;
    this.compTotalCancelled.sum = 0;
    this.compTotalCancelled.comp = 0;
    this.compFallbackCancelled.sum = 0;
    this.compFallbackCancelled.comp = 0;
    this.compTotalConversionLoss.sum = 0;
    this.compTotalConversionLoss.comp = 0;
    this.runLedgers.clear();
    this.activeRunIds.clear();
    this.diagnostics.length = 0;
    this.rawRipples.length = 0;
    this.rawEvents.length = 0;
    this.rawPulses.length = 0;
    this.maxImbalance = 0;
    this.time = 0;
    this.activeRunId = 1;
  }
}

export function createSocialSession(
  world: SocialWorld,
  lexicon: CompiledLexicon,
): SocialSession {
  return new SocialSession(world, lexicon);
}

/* ========================================================================= */
/* 4. Modular OGMR Specialized Social Handlers                               */
/* ========================================================================= */

type MeasureNameLookup = (id: MeasureId) => string;

interface SocialSensorEvalResult {
  readonly matched: boolean;
  readonly peakActorId: string;
  readonly matchedIds: string[];
  readonly readiness: number;
  readonly label: string;
}

function finalizeSocialClose(
  session: SocialSession,
  info: OutChannelCloseInfo,
  measureName: string,
  conceptName: string,
): void {
  const runId = runIdOf(session, info.sourceTag);
  session.pushPulse({
    channelId: Number(info.channelId),
    runId,
    kind: 'close',
    measure: measureName,
    concept: conceptName,
    amount: 0,
  });
  if (info.reason === CloseReason.CANCELLED) {
    session.activeRunIds.delete(runId);
  }
}

/* ---- 4a. Per-Measure IN & OUT(NONE) Handlers ---------------------------- */

function makeSocialInHandler(measureName: string): InHandler<SocialSession> {
  return {
    open: (session, info, openCtx) => {
      const runId = runIdOf(session, info.sourceTag);
      const cfg = session.runConfigs.get(info.sourceTag);
      const totalBudget = cfg ? cfg.totalBudget : session.defaultBudget;
      const entryCount = Math.max(1, info.entryCount);
      const streamTicks = cfg ? cfg.streamTicks : 1;
      const perEntry = totalBudget / entryCount;
      const perTick = streamTicks <= 1 ? perEntry : perEntry / streamTicks;

      const key = chKey(info.sourceTag, info.channelId);
      session.activeRunIds.add(runId);
      session.inChannels.set(key, {
        runId,
        remaining: perEntry,
        perTick: Math.max(perTick, 1e-12),
        ticksLeft: streamTicks,
      });

      const loc = resolveSocialLocus(session.world, info.inLocus, cfg?.initialLocus);
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'in',
        measure: measureName,
        concept: null,
        amount: perEntry,
      });
    },
    step: (session, info, inCtx) => {
      const key = chKey(info.sourceTag, info.channelId);
      const st = session.inChannels.get(key);
      if (!st) {
        inCtx.close();
        return;
      }
      if (info.dTau <= 0) return;

      const rawSlice = st.ticksLeft <= 1 ? st.remaining : Math.min(st.remaining, st.perTick);
      const amount = Math.min(rawSlice, info.budget);
      if (amount > 0) {
        inCtx.supply(amount);
        session.recordInflow(measureName, amount, st.runId, info.measureId);
        st.remaining = Math.max(0, st.remaining - amount);
        st.ticksLeft = Math.max(0, st.ticksLeft - 1);
      }
      if (st.remaining <= 1e-12 || st.ticksLeft <= 0) {
        inCtx.close();
      }
    },
    close: (session, info) => {
      session.inChannels.delete(chKey(info.sourceTag, info.channelId));
      if (info.reason === CloseReason.CANCELLED) {
        session.activeRunIds.delete(runIdOf(session, info.sourceTag));
      }
    },
  };
}

function makeSocialOutNoneHandler(measureName: string): OutNoneHandler<SocialSession> {
  const record = (
    session: SocialSession,
    sourceTag: bigint,
    channelId: ChannelId,
    budget: number,
  ): void => {
    const runId = runIdOf(session, sourceTag);
    session.recordUnhandled(measureName, budget, runId);
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: 'unhandled',
      measure: measureName,
      concept: null,
      amount: budget,
    });
  };

  return {
    pulse: (session, info) => {
      record(session, info.sourceTag, info.channelId, info.budget);
    },
    stream: (session, info) => {
      record(session, info.sourceTag, info.channelId, info.budget);
    },
  };
}

/* ---- 4b. Core Timing & Echo Handlers (3) -------------------------------- */

function makeHoldHandler(mName: MeasureNameLookup): OutConceptHandler<SocialSession> {
  return {
    open: (session, info, openCtx) => {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const loc = resolveSocialLocus(session.world, info.inLocus);
      const duration = clamp(paramAt(info.params, 0, 1.0), 0.02, 60);
      session.holds.set(key, {
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        duration,
        elapsed: 0,
        anchorId: loc.actorId,
      });
      openCtx.setBandwidth(0);
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushEvent({
        run: runId,
        type: 'activate',
        detail: `hold armed (${duration.toFixed(2)}s) @ ${loc.actorId}`,
        node: Number(info.channelId),
        actorId: loc.actorId,
      });
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'hold',
        amount: 0,
      });
    },
    pulse: (_session, _info, outCtx) => {
      outCtx?.consume(0);
    },
    stream: (session, info, outCtx) => {
      if (outCtx === null) return;
      const key = chKey(info.sourceTag, info.channelId);
      const h = session.holds.get(key);
      if (!h) {
        outCtx.close();
        return;
      }
      if (info.dTau <= 0) return;
      h.elapsed += info.dTau;
      if (h.elapsed >= h.duration) {
        outCtx.consume(0);
        outCtx.close();
        session.emitRipple({
          ttl: 0.65,
          actorId: h.anchorId,
          radius: 1.0,
          kind: 'rest',
          concept: 'hold',
          label: 'unseal',
        });
      }
    },
    close: (session, info) => {
      session.holds.delete(chKey(info.sourceTag, info.channelId));
      finalizeSocialClose(session, info, mName(info.measureId), 'hold');
    },
  };
}

function makePulseRepeatHandler(mName: MeasureNameLookup): OutConceptHandler<SocialSession> {
  return {
    open: (session, info, openCtx) => {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const loc = resolveSocialLocus(session.world, info.inLocus);
      const count = Math.max(1, Math.floor(paramAt(info.params, 0, 3)));
      const interval = clamp(paramAt(info.params, 1, 0.25), 0.02, 10);
      const totalDuration = count * interval;
      session.repeats.set(key, {
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        totalBursts: count,
        remainingBursts: count,
        interval,
        totalDuration,
        elapsed: 0,
        timer: 0,
        anchorId: loc.actorId,
        firedLoci: [],
      });
      openCtx.setBandwidth(0);
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushEvent({
        run: runId,
        type: 'activate',
        detail: `pulse_repeat (${count}x every ${interval.toFixed(2)}s) @ ${loc.actorId}`,
        node: Number(info.channelId),
        actorId: loc.actorId,
      });
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'pulse_repeat',
        amount: 0,
      });
    },
    pulse: (_session, _info, outCtx) => {
      // Sealed carrier: bursts advance strictly on timed stream ticks.
      outCtx?.consume(0);
    },
    stream: (session, info, outCtx) => {
      if (outCtx === null) return;
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const rep = session.repeats.get(key);
      if (!rep) {
        outCtx.close();
        return;
      }
      const loc = resolveSocialLocus(session.world, info.inLocus);
      const encoded = encodeLocus(loc);
      rep.anchorId = loc.actorId;
      outCtx.setOutLocus(encoded);
      if (info.dTau <= 0) return;

      rep.elapsed += info.dTau;
      const targetBursts = Math.min(
        rep.totalBursts,
        Math.floor((rep.elapsed + 1e-9) / rep.interval),
      );
      while (rep.firedLoci.length < targetBursts) {
        rep.firedLoci.push(loc);
        rep.remainingBursts = Math.max(0, rep.totalBursts - rep.firedLoci.length);
        const burstNum = rep.firedLoci.length;
        session.emitRipple({
          ttl: 0.5,
          actorId: rep.anchorId,
          radius: 0.9,
          kind: 'pulse',
          concept: 'pulse_repeat',
          label: `burst ${burstNum}/${rep.totalBursts}`,
        });
        session.pushEvent({
          run: runId,
          type: 'fire',
          detail: `pulse_repeat burst ${burstNum}/${rep.totalBursts} @ ${rep.anchorId}`,
          node: Number(info.channelId),
          actorId: rep.anchorId,
        });
      }
      rep.timer = Math.max(0, rep.elapsed - rep.firedLoci.length * rep.interval);

      if (rep.firedLoci.length >= rep.totalBursts) {
        const lastLoc = rep.firedLoci[rep.firedLoci.length - 1] ?? loc;
        outCtx.consume(0);
        outCtx.setOutLocus(encodeLocus(lastLoc));
        const gains = makeExactEqualGains(rep.firedLoci.length, 0.85);
        for (let i = 0; i < rep.firedLoci.length; i++) {
          outCtx.addMatch(encodeLocus(rep.firedLoci[i]!), gains[i]!);
        }
        outCtx.close();
        session.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure: mName(info.measureId),
          concept: 'pulse_repeat',
          amount: info.budget,
        });
      }
    },
    close: (session, info) => {
      session.repeats.delete(chKey(info.sourceTag, info.channelId));
      finalizeSocialClose(session, info, mName(info.measureId), 'pulse_repeat');
    },
  };
}

function makeSplitEchoHandler(mName: MeasureNameLookup): OutConceptHandler<SocialSession> {
  const settle = (
    session: SocialSession,
    sourceTag: bigint,
    channelId: ChannelId,
    measureId: MeasureId,
    params: readonly number[],
    budget: number,
    inLocus: Uint8Array,
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (outCtx === null) return;
    const runId = runIdOf(session, sourceTag);
    const loc = resolveSocialLocus(session.world, inLocus);
    const count = Math.max(1, Math.floor(paramAt(params, 0, 3)));
    const decay = clamp(paramAt(params, 1, 0.65), 0.1, 0.95);
    const gains = makeExactGeometricGains(count, decay, 0.9);
    const encoded = encodeLocus(loc);
    outCtx.setOutLocus(encoded);
    outCtx.consume(0);
    for (const g of gains) {
      outCtx.addMatch(encoded, g);
    }
    session.emitRipple({
      ttl: 0.55,
      actorId: loc.actorId,
      radius: 0.95,
      kind: 'match',
      concept: 'split_echo',
      label: `echo x${count}`,
    });
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: mName(measureId),
      concept: 'split_echo',
      amount: budget,
    });
  };

  return {
    open: (session, info, openCtx) => {
      const loc = resolveSocialLocus(session.world, info.inLocus);
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId: runIdOf(session, info.sourceTag),
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'split_echo',
        amount: 0,
      });
    },
    pulse: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'pulse',
      );
    },
    stream: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'stream',
      );
    },
    close: (session, info) => {
      finalizeSocialClose(session, info, mName(info.measureId), 'split_echo');
    },
  };
}

/* ---- 4c. 0D Relational Locus Scoper Handlers (6) ------------------------ */

type SocialScoperFn = (
  world: SocialWorld,
  params: readonly number[],
  loc: SocialLocusData,
) => SocialLocusData;

function makeSocialScoperHandler(
  conceptName: string,
  transform: SocialScoperFn,
  mName: MeasureNameLookup,
): OutConceptHandler<SocialSession> {
  const settle = (
    session: SocialSession,
    sourceTag: bigint,
    channelId: ChannelId,
    measureId: MeasureId,
    params: readonly number[],
    budget: number,
    inLocus: Uint8Array,
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (outCtx === null) return;
    const runId = runIdOf(session, sourceTag);
    const loc = resolveSocialLocus(session.world, inLocus);
    const scoped = transform(session.world, params, loc);
    outCtx.setOutLocus(encodeLocus(scoped));
    outCtx.consume(0);
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: mName(measureId),
      concept: conceptName,
      amount: budget,
    });
  };

  return {
    open: (session, info, openCtx) => {
      const runId = runIdOf(session, info.sourceTag);
      const loc = resolveSocialLocus(session.world, info.inLocus);
      const scoped = transform(session.world, info.params, loc);
      openCtx.setOutLocus(encodeLocus(scoped));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: conceptName,
        amount: 0,
      });
    },
    pulse: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'pulse',
      );
    },
    stream: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'stream',
      );
    },
    close: (session, info) => {
      finalizeSocialClose(session, info, mName(info.measureId), conceptName);
    },
  };
}

const SOCIAL_SCOPER_TRANSFORMS: ReadonlyMap<string, SocialScoperFn> = new Map<
  string,
  SocialScoperFn
>([
  [
    'scope_neighbors',
    (_world, params, loc) => {
      const depth = Math.max(1, Math.floor(paramAt(params, 0, 1)));
      return withSocialScope(loc, 'neighbors', {
        depth,
        targetActorId: undefined,
        fromActor: loc.fromActor ?? loc.actorId,
      });
    },
  ],
  [
    'scope_faction',
    (world, _params, loc) => {
      const factionId = world.actor(loc.actorId)?.faction ?? loc.factionId;
      return withSocialScope(loc, 'faction', {
        ...(factionId !== undefined ? { factionId } : {}),
        targetActorId: undefined,
        fromActor: loc.fromActor ?? loc.actorId,
      });
    },
  ],
  [
    'scope_rivals',
    (world, _params, loc) => {
      const factionId = world.actor(loc.actorId)?.faction ?? loc.factionId;
      return withSocialScope(loc, 'rivals', {
        ...(factionId !== undefined ? { factionId } : {}),
        targetActorId: undefined,
        fromActor: loc.fromActor ?? loc.actorId,
      });
    },
  ],
  [
    'scope_city',
    (_world, _params, loc) =>
      withSocialScope(loc, 'city', {
        targetActorId: undefined,
        fromActor: loc.fromActor ?? loc.actorId,
      }),
  ],
  [
    'scope_bridge',
    (_world, _params, loc) =>
      // Preserve multi-actor bridge scope losslessly across binary SocialLocusData encoding.
      withSocialScope(loc, 'edge', {
        factionId: BRIDGE_SCOPE_MARKER,
        targetActorId: undefined,
        fromActor: loc.fromActor ?? loc.actorId,
      }),
  ],
  [
    'bind_speaker',
    (world, _params, loc) => {
      const originSpeaker = loc.fromActor ?? loc.actorId;
      const speakerId = world.actor(originSpeaker) ? originSpeaker : loc.actorId;
      const speaker = world.actor(speakerId);
      return makeSocialLocusData(speakerId, {
        scope: 'actor',
        fromActor: speakerId,
        ...(speaker ? { factionId: speaker.faction } : {}),
        ...(loc.topic !== undefined ? { topic: loc.topic } : {}),
      });
    },
  ],
]);

/* ---- 4d. Speech & Political Action Handlers (5) ------------------------- */

function makeExpressHandler(
  resolveMeasureName: MeasureNameLookup,
): OutConceptHandler<SocialSession> {
  const settle = (
    session: SocialSession,
    sourceTag: bigint,
    channelId: ChannelId,
    measureId: MeasureId,
    budget: number,
    inLocus: Uint8Array,
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (outCtx === null) return;
    const runId = runIdOf(session, sourceTag);
    const measureName = resolveMeasureName(measureId);
    const loc = resolveSocialLocus(session.world, inLocus);
    session.recordConversionTraffic(measureId, budget, runId);
    const actorIds = resolveSocialTargets(session.world, loc);
    const res = session.world.express(actorIds, measureName, budget, { runId });
    const absorbed = clamp(res.absorbed, 0, budget);
    outCtx.consume(absorbed);
    session.recordAbsorbed(measureName, absorbed, runId);
    const focusId = res.affected[0] ?? loc.actorId;
    if (absorbed > 0) {
      session.emitRipple({
        ttl: 0.6,
        actorId: focusId,
        radius: Math.min(1.5, 0.65 + res.affected.length * 0.1),
        kind: 'emit',
        concept: measureName,
        label: `+${absorbed.toFixed(1)} ${measureName}`,
      });
      session.pushEvent({
        run: runId,
        type: 'emit',
        detail: `express ${absorbed.toFixed(1)} ${measureName} -> ${res.affected.length} actor(s)${res.saturated ? ' (saturated)' : ''}`,
        node: Number(channelId),
        actorId: focusId,
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'express',
      amount: absorbed,
    });
  };

  return {
    open: (session, info, openCtx) => {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = resolveMeasureName(info.measureId);
      const loc = resolveSocialLocus(session.world, info.inLocus);
      const rate = paramAt(info.params, 0, 0);
      if (rate > 0) {
        openCtx.setBandwidth(clamp(rate, 0.01, 500));
      }
      session.emitters.set(key, {
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        conceptName: 'express',
        measureName,
        anchorId: loc.actorId,
        elapsed: 0,
      });
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: 'express',
        amount: 0,
      });
    },
    pulse: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.budget,
        info.inLocus,
        outCtx,
        'pulse',
      );
    },
    stream: (session, info, outCtx) => {
      const em = session.emitters.get(chKey(info.sourceTag, info.channelId));
      if (em && info.dTau > 0) {
        em.elapsed += info.dTau;
      }
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.budget,
        info.inLocus,
        outCtx,
        'stream',
      );
    },
    close: (session, info) => {
      session.emitters.delete(chKey(info.sourceTag, info.channelId));
      finalizeSocialClose(session, info, resolveMeasureName(info.measureId), 'express');
    },
  };
}

function makePropagateHandler(
  resolveMeasureName: MeasureNameLookup,
  fixedIsHostile: boolean | null,
): OutConceptHandler<SocialSession> {
  return {
    open: (session, info, openCtx) => {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = resolveMeasureName(info.measureId);
      const loc = resolveSocialLocus(session.world, info.inLocus);
      const maxHops = Math.max(1, Math.floor(paramAt(info.params, 0, 4)));
      const minTrust = clamp(paramAt(info.params, 1, 0.2), 0, 1);
      const hopDelay = clamp(paramAt(info.params, 2, 0.35), 0.05, 5.0);
      const isHostile =
        fixedIsHostile !== null
          ? fixedIsHostile
          : isSocialMeasure(measureName) && HOSTILE_SOCIAL_MEASURES.has(measureName);
      const visited = new Set<string>([loc.actorId]);
      const preview = session.world.stepPropagation(loc.actorId, minTrust, visited, {
        hostile: isHostile,
      });

      const st: PropagateState = {
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        measureName,
        originId: loc.fromActor ?? loc.actorId,
        currentId: loc.actorId,
        fromId: loc.fromActor ?? loc.actorId,
        previewNextId: preview.nextId,
        ...(loc.topic !== undefined ? { topic: loc.topic } : {}),
        maxHops,
        minTrust,
        hopDelay,
        hopsDone: 0,
        timer: 0,
        visited,
        reached: [],
        blockedByCensor: preview.blockedByCensor,
        stopped: preview.nextId === null,
      };
      session.propagations.set(key, st);
      syncPropagationThreadViz(session.world, st);
      openCtx.setBandwidth(0);
      openCtx.setOutLocus(encodeLocus(loc));
      session.emitRipple({
        ttl: 0.55,
        actorId: loc.actorId,
        radius: 0.9,
        kind: 'spawn',
        concept: 'propagate',
        label: `propagate (${maxHops} hops)`,
      });
      session.pushEvent({
        run: runId,
        type: 'carrier-spawn',
        detail: `propagate (${measureName}, maxHops=${maxHops}) started at ${loc.actorId}`,
        node: Number(info.channelId),
        actorId: loc.actorId,
      });
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: 'propagate',
        amount: 0,
      });
    },
    pulse: (_session, _info, outCtx) => {
      outCtx?.consume(0);
    },
    stream: (session, info, outCtx) => {
      if (outCtx === null) return;
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const st = session.propagations.get(key);
      if (!st) {
        outCtx.close();
        return;
      }
      if (info.dTau <= 0) return;

      const isHostile =
        fixedIsHostile !== null
          ? fixedIsHostile
          : isSocialMeasure(st.measureName) && HOSTILE_SOCIAL_MEASURES.has(st.measureName);

      if (!st.stopped) {
        st.timer += info.dTau;
        while (!st.stopped && st.timer >= st.hopDelay) {
          st.timer -= st.hopDelay;
          const step = session.world.stepPropagation(st.currentId, st.minTrust, st.visited, {
            hostile: isHostile,
          });
          if (step.nextId === null) {
            st.blockedByCensor = step.blockedByCensor;
            st.previewNextId = null;
            st.stopped = true;
            break;
          }

          const prev = st.currentId;
          const arrived = step.nextId;
          st.visited.add(arrived);
          st.fromId = prev;
          st.currentId = arrived;
          st.hopsDone++;

          const reachedLoc = makeSocialLocusData(arrived, {
            scope: 'actor',
            fromActor: st.originId,
            ...(st.topic !== undefined ? { topic: st.topic } : {}),
          });
          st.reached.push(reachedLoc);

          session.emitRipple({
            ttl: 0.6,
            actorId: arrived,
            radius: 0.9,
            kind: 'contact',
            concept: st.measureName,
            label: `hop -> ${arrived}`,
          });
          session.pushEvent({
            run: runId,
            type: 'carrier-contact',
            detail: `propagate hopped ${prev} -> ${arrived} (${st.hopsDone}/${st.maxHops})`,
            node: Number(info.channelId),
            actorId: arrived,
          });

          if (st.hopsDone >= st.maxHops) {
            st.previewNextId = null;
            st.stopped = true;
          } else {
            const nextPreview = session.world.stepPropagation(
              st.currentId,
              st.minTrust,
              st.visited,
              { hostile: isHostile },
            );
            st.previewNextId = nextPreview.nextId;
            if (nextPreview.nextId === null) {
              st.blockedByCensor = nextPreview.blockedByCensor;
              st.stopped = true;
            }
          }
        }
      }

      syncPropagationThreadViz(session.world, st);

      if (st.stopped) {
        const finalLoc = makeSocialLocusData(st.currentId, {
          scope: 'actor',
          fromActor: st.originId,
          ...(st.topic !== undefined ? { topic: st.topic } : {}),
        });
        outCtx.consume(0);
        outCtx.setOutLocus(encodeLocus(finalLoc));

        if (st.reached.length > 0) {
          const fullReach = !st.blockedByCensor && st.reached.length >= st.maxHops;
          const matchTotal = fullReach
            ? 0.85
            : Math.min(0.85, st.reached.length / Math.max(1, st.maxHops));
          const gains = makeExactEqualGains(st.reached.length, matchTotal);
          for (let i = 0; i < st.reached.length; i++) {
            outCtx.addMatch(encodeLocus(st.reached[i]!), gains[i]!);
          }
        }
        if (st.blockedByCensor) {
          session.world.logEvent(st.currentId, 'CENSORED -> REST!', '#94a3b8', 2.4);
        }

        session.emitRipple({
          ttl: 0.7,
          actorId: st.currentId,
          radius: 1.1,
          kind: st.blockedByCensor ? 'rest' : 'match',
          concept: 'propagate',
          label: st.blockedByCensor ? `censored @ ${st.currentId}` : `reached ${st.reached.length}`,
        });
        session.pushEvent({
          run: runId,
          type: 'carrier-end',
          detail: `propagate concluded @ ${st.currentId} (hops=${st.reached.length}/${st.maxHops}${st.blockedByCensor ? ', blocked-by-censor' : ''})`,
          node: Number(info.channelId),
          actorId: st.currentId,
        });
        outCtx.close();
      }
    },
    close: (session, info) => {
      const key = chKey(info.sourceTag, info.channelId);
      const prop = session.propagations.get(key);
      if (prop) {
        session.world.activeThreads.delete(prop.vizId);
        session.world.syncThreadArray();
        session.propagations.delete(key);
      }
      finalizeSocialClose(session, info, resolveMeasureName(info.measureId), 'propagate');
    },
  };
}

function makeDebateHandler(mName: MeasureNameLookup): OutConceptHandler<SocialSession> {
  const settle = (
    session: SocialSession,
    sourceTag: bigint,
    channelId: ChannelId,
    measureId: MeasureId,
    params: readonly number[],
    budget: number,
    inLocus: Uint8Array,
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (outCtx === null) return;
    const runId = runIdOf(session, sourceTag);
    const measureName = mName(measureId);
    const loc = resolveSocialLocus(session.world, inLocus);
    session.recordConversionTraffic(measureId, budget, runId);
    const rawPressure = paramAt(params, 0, 12);
    const effPressure = clamp(0.4 + rawPressure * 0.12, 0.2, 4);
    const actorIds = resolveSocialTargets(session.world, loc);
    const res = session.world.debate(actorIds, measureName, budget, effPressure);
    const absorbed = clamp(res.absorbed, 0, budget);
    outCtx.consume(absorbed);
    session.recordAbsorbed(measureName, absorbed, runId);
    if (res.debunked > 0) {
      const targetId = res.affected[0] ?? loc.actorId;
      const matchLoc = makeSocialLocusData(targetId, {
        scope: 'actor',
        fromActor: loc.fromActor ?? loc.actorId,
        ...(loc.topic !== undefined ? { topic: loc.topic } : {}),
      });
      const encoded = encodeLocus(matchLoc);
      outCtx.setOutLocus(encoded);
      outCtx.addMatch(encoded, 1.0);
      session.emitRipple({
        ttl: 0.65,
        actorId: targetId,
        radius: 1.05,
        kind: 'match',
        concept: 'debate',
        label: `debunk -${res.debunked.toFixed(1)}`,
      });
      session.pushEvent({
        run: runId,
        type: 'debate',
        detail: `debate cleared ${res.debunked.toFixed(1)} hostile narrative across ${res.affected.length} actor(s)`,
        node: Number(channelId),
        actorId: targetId,
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'debate',
      amount: absorbed,
    });
  };

  return {
    open: (session, info, openCtx) => {
      openCtx.setOutLocus(encodeLocus(resolveSocialLocus(session.world, info.inLocus)));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId: runIdOf(session, info.sourceTag),
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'debate',
        amount: 0,
      });
    },
    pulse: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'pulse',
      );
    },
    stream: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'stream',
      );
    },
    close: (session, info) => {
      finalizeSocialClose(session, info, mName(info.measureId), 'debate');
    },
  };
}

function makeLeakHandler(mName: MeasureNameLookup): OutConceptHandler<SocialSession> {
  const settle = (
    session: SocialSession,
    sourceTag: bigint,
    channelId: ChannelId,
    measureId: MeasureId,
    params: readonly number[],
    budget: number,
    inLocus: Uint8Array,
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (outCtx === null) return;
    const runId = runIdOf(session, sourceTag);
    const measureName = mName(measureId);
    const loc = resolveSocialLocus(session.world, inLocus);
    session.recordConversionTraffic(measureId, budget, runId);
    const virality = paramAt(params, 0, 2);
    const actorIds = resolveSocialTargets(session.world, loc);
    const res = session.world.leak(actorIds, measureName, budget, virality);
    const absorbed = clamp(res.absorbed, 0, budget);
    outCtx.consume(absorbed);
    session.recordAbsorbed(measureName, absorbed, runId);
    if (res.leaked > 0) {
      const targetId = res.affected[0] ?? loc.actorId;
      const matchLoc = makeSocialLocusData(targetId, {
        scope: 'actor',
        fromActor: loc.fromActor ?? loc.actorId,
        ...(loc.topic !== undefined ? { topic: loc.topic } : {}),
      });
      const encoded = encodeLocus(matchLoc);
      outCtx.setOutLocus(encoded);
      outCtx.addMatch(encoded, 1.0);
      session.emitRipple({
        ttl: 0.65,
        actorId: targetId,
        radius: 1.05,
        kind: 'match',
        concept: 'leak',
        label: `leak +${res.leaked.toFixed(1)}`,
      });
      session.pushEvent({
        run: runId,
        type: 'leak',
        detail: `covert leak injected ${res.leaked.toFixed(1)} into ${res.affected.length} actor(s)`,
        node: Number(channelId),
        actorId: targetId,
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'leak',
      amount: absorbed,
    });
  };

  return {
    open: (session, info, openCtx) => {
      openCtx.setOutLocus(encodeLocus(resolveSocialLocus(session.world, info.inLocus)));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId: runIdOf(session, info.sourceTag),
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'leak',
        amount: 0,
      });
    },
    pulse: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'pulse',
      );
    },
    stream: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'stream',
      );
    },
    close: (session, info) => {
      finalizeSocialClose(session, info, mName(info.measureId), 'leak');
    },
  };
}

const SOCIAL_FACTIONS: ReadonlySet<string> = new Set<Faction>([
  'guild',
  'court',
  'watch',
  'shadow',
]);

function isSocialFaction(value: string | undefined): value is Faction {
  return value !== undefined && SOCIAL_FACTIONS.has(value);
}

type MobilizeFactionResolver = (
  world: SocialWorld,
  loc: SocialLocusData,
) => Faction | undefined;

const baselineMobilizeFaction: MobilizeFactionResolver = (world, loc) =>
  world.actor(loc.fromActor ?? loc.actorId)?.faction;

// Native dispatch pins the opening locus tag, while continuous stream refills
// can update `inLocus` to a different scope (e.g. `rivals` -> `faction`).
// Always check the current decoded `loc.scope === 'rivals'` before using
// `loc.factionId`, falling back to baseline origin-actor faction logic otherwise.
const resolveMobilizeFaction: MobilizeFactionResolver = (world, loc) =>
  loc.scope === 'rivals' && isSocialFaction(loc.factionId)
    ? loc.factionId
    : baselineMobilizeFaction(world, loc);

function makeMobilizeHandler(
  mName: MeasureNameLookup,
  resolveSourceFaction: MobilizeFactionResolver = resolveMobilizeFaction,
): OutConceptHandler<SocialSession> {
  const settle = (
    session: SocialSession,
    sourceTag: bigint,
    channelId: ChannelId,
    measureId: MeasureId,
    params: readonly number[],
    budget: number,
    inLocus: Uint8Array,
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (outCtx === null) return;
    const runId = runIdOf(session, sourceTag);
    const measureName = mName(measureId);
    const loc = resolveSocialLocus(session.world, inLocus);
    session.recordConversionTraffic(measureId, budget, runId);
    const threshold = paramAt(params, 0, 20);
    const actorIds = resolveSocialTargets(session.world, loc);
    const sourceFaction = resolveSourceFaction(session.world, loc);
    const res = session.world.mobilize(actorIds, measureName, budget, threshold, sourceFaction);
    const absorbed = clamp(res.absorbed, 0, budget);
    outCtx.consume(absorbed);
    session.recordAbsorbed(measureName, absorbed, runId);

    const matchedIds = res.flippedIds.length > 0 ? res.flippedIds : res.ralliedIds;
    if (matchedIds.length > 0) {
      const gains = makeExactEqualGains(matchedIds.length);
      for (let i = 0; i < matchedIds.length; i++) {
        const targetId = matchedIds[i]!;
        const targetLoc = makeSocialLocusData(targetId, {
          scope: 'actor',
          fromActor: loc.fromActor ?? loc.actorId,
          ...(sourceFaction !== undefined ? { factionId: sourceFaction } : {}),
          ...(loc.topic !== undefined ? { topic: loc.topic } : {}),
        });
        const encoded = encodeLocus(targetLoc);
        if (i === matchedIds.length - 1) outCtx.setOutLocus(encoded);
        outCtx.addMatch(encoded, gains[i]!);
        session.emitRipple({
          ttl: 0.75,
          actorId: targetId,
          radius: 1.15,
          kind: 'fire',
          concept: 'mobilize',
          label: res.flippedIds.includes(targetId)
            ? `flipped -> ${sourceFaction ?? 'ally'}`
            : 'rallied',
        });
      }
      session.pushEvent({
        run: runId,
        type: 'mobilize',
        detail: `mobilize flipped=${res.flippedIds.length} rallied=${res.ralliedIds.length} (${absorbed.toFixed(1)} ${measureName})`,
        node: Number(channelId),
        actorId: matchedIds[0],
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'mobilize',
      amount: absorbed,
    });
  };

  return {
    open: (session, info, openCtx) => {
      openCtx.setOutLocus(encodeLocus(resolveSocialLocus(session.world, info.inLocus)));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId: runIdOf(session, info.sourceTag),
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'mobilize',
        amount: 0,
      });
    },
    pulse: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'pulse',
      );
    },
    stream: (session, info, outCtx) => {
      settle(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'stream',
      );
    },
    close: (session, info) => {
      finalizeSocialClose(session, info, mName(info.measureId), 'mobilize');
    },
  };
}

/* ---- 4e. Reversible Civic Institution Handlers (5) ---------------------- */

type InstitutionSpecBuilder = (
  session: SocialSession,
  loc: SocialLocusData,
  actorIds: string[],
  rawParam0: number,
  runId: number,
) => { spec: SocialInstitutionSpec; effectiveStrength: number };

function sameStringArray(
  a: readonly string[] | undefined,
  b: readonly string[] | undefined,
): boolean {
  const la = a?.length ?? 0;
  const lb = b?.length ?? 0;
  if (la !== lb) return false;
  for (let i = 0; i < la; i++) {
    if (a![i] !== b![i]) return false;
  }
  return true;
}

function sameInstitutionSpec(a: SocialInstitutionSpec, b: SocialInstitutionSpec): boolean {
  return (
    a.fromId === b.fromId &&
    a.toId === b.toId &&
    a.faction === b.faction &&
    a.strength === b.strength &&
    sameStringArray(a.actorIds, b.actorIds)
  );
}

function makeInstitutionHandler(
  kind: SocialInstitutionKind,
  defaultParam0: number,
  buildSpec: InstitutionSpecBuilder,
  mName: MeasureNameLookup,
  syncOnStream = false,
): OutConceptHandler<SocialSession> {
  return {
    open: (session, info, openCtx) => {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = mName(info.measureId);
      const loc = resolveSocialLocus(session.world, info.inLocus);
      const rawParam0 = paramAt(info.params, 0, defaultParam0);
      const upkeep = clamp(paramAt(info.params, 1, 8), 0.5, 200);
      const actorIds = resolveSocialTargets(session.world, loc);
      const handle = session.allocHandle();
      const { spec, effectiveStrength } = buildSpec(session, loc, actorIds, rawParam0, runId);

      session.world.setInstitution(handle, kind, spec);
      session.institutions.set(key, {
        handle,
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        kind,
        measureName,
        strength: effectiveStrength,
        anchorId: loc.actorId,
        actorIds,
        locus: loc,
        spec,
      });
      openCtx.setBandwidth(upkeep);
      openCtx.setOutLocus(encodeLocus(loc));
      session.emitRipple({
        ttl: 0.75,
        actorId: loc.actorId,
        radius: 1.15,
        kind: 'modulate',
        concept: kind,
        label: `${kind} (${actorIds.length})`,
      });
      session.pushEvent({
        run: runId,
        type: 'institution-open',
        detail: `${kind} opened (strength=${effectiveStrength.toFixed(2)}, upkeep=${upkeep.toFixed(1)}/s) @ ${loc.actorId}`,
        node: Number(info.channelId),
        actorId: loc.actorId,
      });
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: kind,
        amount: 0,
      });
    },
    pulse: (session, info, outCtx) => {
      outCtx?.consume(0);
      session.pushPulse({
        channelId: Number(info.channelId),
        runId: runIdOf(session, info.sourceTag),
        kind: 'pulse',
        measure: mName(info.measureId),
        concept: kind,
        amount: 0,
      });
    },
    stream: (session, info, outCtx) => {
      if (outCtx === null) return;
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const inst = session.institutions.get(key);
      if (!inst) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      if (syncOnStream) {
        const loc = resolveSocialLocus(session.world, info.inLocus);
        if (compareSocialLocus(loc, inst.locus) !== 0) {
          const rawParam0 = paramAt(info.params, 0, defaultParam0);
          const nextActorIds = resolveSocialTargets(session.world, loc);
          const { spec: nextSpec } = buildSpec(session, loc, nextActorIds, rawParam0, runId);
          inst.locus = loc;
          outCtx.setOutLocus(encodeLocus(loc));
          if (!sameInstitutionSpec(inst.spec, nextSpec)) {
            session.world.removeInstitution(inst.handle);
            // Recompute after rollback so the previous reversible pact edge
            // cannot influence graph-scoped targets or endpoint selection.
            const cleanActorIds = resolveSocialTargets(session.world, loc);
            const rebuilt = buildSpec(session, loc, cleanActorIds, rawParam0, runId);
            session.world.setInstitution(inst.handle, kind, rebuilt.spec);
            inst.strength = rebuilt.effectiveStrength;
            inst.anchorId = loc.actorId;
            inst.actorIds = cleanActorIds;
            inst.spec = rebuilt.spec;
          } else {
            inst.anchorId = loc.actorId;
          }
        }
      }
      if (info.budget > 0) {
        const measureName = mName(info.measureId);
        session.recordConversionTraffic(info.measureId, info.budget, runId);
        outCtx.consume(info.budget);
        session.recordAbsorbed(measureName, info.budget, runId);
        session.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure: measureName,
          concept: inst.kind,
          amount: info.budget,
        });
      }
    },
    close: (session, info) => {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const inst = session.institutions.get(key);
      if (inst) {
        session.world.removeInstitution(inst.handle);
        session.institutions.delete(key);
        const reasonStr =
          info.reason === CloseReason.CANCELLED
            ? 'cancelled'
            : info.reason === CloseReason.BY_WORLD
              ? 'by-world'
              : 'depleted';
        session.pushEvent({
          run: runId,
          type: 'institution-close',
          detail: `${inst.kind} removed (${reasonStr}) @ ${inst.anchorId}`,
          node: Number(info.channelId),
          actorId: inst.anchorId,
        });
      }
      finalizeSocialClose(session, info, mName(info.measureId), kind);
    },
  };
}

function buildForgePactSpec(
  session: SocialSession,
  loc: SocialLocusData,
  actorIds: string[],
  rawParam0: number,
  runId: number,
): { spec: SocialInstitutionSpec; effectiveStrength: number } {
  const effectiveStrength = clamp(rawParam0, 0.05, 1.0);
  const directEdge = loc.scope === 'edge' && loc.factionId !== BRIDGE_SCOPE_MARKER;
  const allowTargetPeer = loc.scope === 'actor' || directEdge;
  const pactPool =
    allowTargetPeer &&
    loc.targetActorId &&
    loc.targetActorId !== loc.actorId &&
    session.world.actor(loc.targetActorId) &&
    !actorIds.includes(loc.targetActorId)
      ? [...actorIds, loc.targetActorId]
      : actorIds;
  if (
    directEdge &&
    loc.targetActorId &&
    loc.targetActorId !== loc.actorId &&
    session.world.actor(loc.targetActorId)
  ) {
    return {
      effectiveStrength,
      spec: {
        fromId: loc.actorId,
        toId: loc.targetActorId,
        actorIds: pactPool,
        strength: effectiveStrength,
        ownerRunId: runId,
      },
    };
  }
  if (pactPool.length >= 2) {
    return {
      effectiveStrength,
      spec: { actorIds: pactPool, strength: effectiveStrength, ownerRunId: runId },
    };
  }
  const { fromId, toId } = pickPactEndpoints(session.world, loc, pactPool);
  return {
    effectiveStrength,
    spec: { fromId, toId, actorIds: pactPool, strength: effectiveStrength, ownerRunId: runId },
  };
}

/* ---- 4f. Social Sensor Handlers (3) ------------------------------------- */

function makeSocialSensorHandler(
  sensorKind: 'sense_measure' | 'sense_leader' | 'sense_swing',
  timeoutIdx: number,
  resolveMeasureName: MeasureNameLookup,
  evaluateFn: (
    world: SocialWorld,
    measureName: string,
    params: readonly number[],
    loc: SocialLocusData,
  ) => SocialSensorEvalResult,
): OutConceptHandler<SocialSession> {
  const settleInstant = (
    session: SocialSession,
    sourceTag: bigint,
    channelId: ChannelId,
    measureId: MeasureId,
    params: readonly number[],
    budget: number,
    inLocus: Uint8Array,
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (outCtx === null) return;
    const runId = runIdOf(session, sourceTag);
    const measureName = resolveMeasureName(measureId);
    const loc = resolveSocialLocus(session.world, inLocus);
    const evalRes = evaluateFn(session.world, measureName, params, loc);
    outCtx.consume(0);
    if (evalRes.matched) {
      emitSocialSensorMatches(session.world, loc, evalRes.matchedIds, evalRes.peakActorId, outCtx);
      session.emitRipple({
        ttl: 0.65,
        actorId: evalRes.peakActorId,
        radius: 1.0,
        kind: 'fire',
        concept: sensorKind,
        label: evalRes.label,
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: sensorKind,
      amount: budget,
    });
  };

  return {
    open: (session, info, openCtx) => {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = resolveMeasureName(info.measureId);
      const loc = resolveSocialLocus(session.world, info.inLocus);
      const timeout = clamp(paramAt(info.params, timeoutIdx, 0), 0, 30);
      if (timeout > 0) {
        openCtx.setBandwidth(0);
        session.sensors.set(key, {
          vizId: session.allocVizId(),
          runId,
          channelId: info.channelId,
          conceptName: sensorKind,
          timeout,
          elapsed: 0,
          ready: 0,
          anchorId: loc.actorId,
        });
      }
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: sensorKind,
        amount: 0,
      });
    },
    pulse: (session, info, outCtx) => {
      settleInstant(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'pulse',
      );
    },
    stream: (session, info, outCtx) => {
      if (outCtx === null) return;
      const key = chKey(info.sourceTag, info.channelId);
      const sens = session.sensors.get(key);
      if (sens) {
        const measureName = resolveMeasureName(info.measureId);
        const loc = resolveSocialLocus(session.world, info.inLocus);
        sens.anchorId = loc.actorId;
        const evalRes = evaluateFn(session.world, measureName, info.params, loc);
        if (evalRes.matched) {
          outCtx.consume(0);
          emitSocialSensorMatches(
            session.world,
            loc,
            evalRes.matchedIds,
            evalRes.peakActorId,
            outCtx,
          );
          outCtx.close();
          session.emitRipple({
            ttl: 0.75,
            actorId: evalRes.peakActorId,
            radius: 1.15,
            kind: 'fire',
            concept: sens.conceptName,
            label: evalRes.label,
          });
          return;
        }
        if (info.dTau > 0) {
          sens.elapsed += info.dTau;
          sens.ready = Math.max(
            evalRes.readiness,
            clamp(sens.elapsed / Math.max(sens.timeout, 1e-6), 0, 1),
          );
          if (sens.elapsed >= sens.timeout) {
            outCtx.consume(0);
            outCtx.close();
            session.emitRipple({
              ttl: 0.6,
              actorId: sens.anchorId,
              radius: 0.9,
              kind: 'rest',
              concept: sens.conceptName,
              label: 'timeout',
            });
          }
        }
        return;
      }

      settleInstant(
        session,
        info.sourceTag,
        info.channelId,
        info.measureId,
        info.params,
        info.budget,
        info.inLocus,
        outCtx,
        'stream',
      );
    },
    close: (session, info) => {
      session.sensors.delete(chKey(info.sourceTag, info.channelId));
      finalizeSocialClose(session, info, resolveMeasureName(info.measureId), sensorKind);
    },
  };
}

function evaluateTypedMeasureSensor(
  world: SocialWorld,
  measureName: SocialMeasureName,
  params: readonly number[],
  loc: SocialLocusData,
): SocialSensorEvalResult {
  const actorIds = resolveSocialTargets(world, loc);
  const threshold = paramAt(params, 0, 10);
  const res = world.senseMeasure(actorIds, measureName, threshold);
  let peakActorId = res.matchedIds[0] ?? loc.actorId;
  let peakVal = -1;
  for (const id of res.matchedIds.length > 0 ? res.matchedIds : actorIds) {
    const a = world.actor(id);
    if (a && a.stats[measureName] > peakVal) {
      peakVal = a.stats[measureName];
      peakActorId = a.id;
    }
  }
  return {
    matched: res.triggered,
    peakActorId,
    matchedIds: res.matchedIds,
    readiness: clamp(res.max / Math.max(threshold, 1e-6), 0, 1),
    label: `${measureName}>=${threshold.toFixed(0)}`,
  };
}

/* ---- 4g. Pure 0D Social Merge Helper (Per-Scope & Global Fallback) ------ */

const MERGE_TIE_REL_TOL = 1e-12;

function compareStrings(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0;
}

function compareOptionalStrings(a: string | undefined, b: string | undefined): number {
  const cmp = compareStrings(a ?? '', b ?? '');
  if (cmp !== 0) return cmp;
  return (a === undefined ? 0 : 1) - (b === undefined ? 0 : 1);
}

function compareOptionalNumbers(a: number | undefined, b: number | undefined): number {
  const cmp = (a ?? 0) - (b ?? 0);
  if (cmp !== 0) return cmp;
  return (a === undefined ? 0 : 1) - (b === undefined ? 0 : 1);
}

function compareSocialLocus(a: SocialLocusData, b: SocialLocusData): number {
  return (
    compareStrings(a.scope, b.scope) ||
    compareStrings(a.actorId, b.actorId) ||
    compareOptionalStrings(a.targetActorId, b.targetActorId) ||
    compareOptionalStrings(a.factionId, b.factionId) ||
    compareOptionalStrings(a.fromActor, b.fromActor) ||
    compareOptionalStrings(a.topic, b.topic) ||
    compareOptionalNumbers(a.depth, b.depth)
  );
}

interface GroupedSocialEntry {
  readonly loc: SocialLocusData;
  readonly weight: number;
}

function pickDominantLocus(sortedEntries: readonly GroupedSocialEntry[]): SocialLocusData {
  let maxW = -1;
  for (const e of sortedEntries) {
    if (e.weight > maxW) maxW = e.weight;
  }
  const tol = maxW * MERGE_TIE_REL_TOL;
  for (const e of sortedEntries) {
    if (maxW - e.weight <= tol) return e.loc;
  }
  return sortedEntries[0]!.loc;
}

function pickTopWeightedId(
  sortedIds: readonly string[],
  weights: ReadonlyMap<string, number>,
): string | undefined {
  if (sortedIds.length === 0) return undefined;
  let maxW = -1;
  for (const id of sortedIds) {
    const w = weights.get(id) ?? 0;
    if (w > maxW) maxW = w;
  }
  if (!(maxW > 0)) return sortedIds[0];
  const tol = maxW * MERGE_TIE_REL_TOL;
  for (const id of sortedIds) {
    const w = weights.get(id) ?? 0;
    if (maxW - w <= tol) return id;
  }
  return sortedIds[0];
}

function mergeSocialEntries(
  session: SocialSession,
  entries: readonly LocusMergeEntry[],
  sink: LocusSink,
  fixedScope?: SocialScope,
): boolean {
  const validEntries: Array<{ weight: number; loc: SocialLocusData }> = [];
  let maxRawWeight = 0;

  for (const entry of entries) {
    if (!Number.isFinite(entry.weight) || !(entry.weight > 0)) continue;
    const loc = decodeLocus(entry.locus);
    if (isSocialLocus(loc) && session.world.actor(loc.actorId)) {
      validEntries.push({ weight: entry.weight, loc });
      if (entry.weight > maxRawWeight) {
        maxRawWeight = entry.weight;
      }
    }
  }

  if (validEntries.length === 0) {
    const fallback = session.world.actorList()[0]?.id ?? 'tavern';
    sink.write(encodeLocus(makeSocialLocusData(fallback, { scope: fixedScope ?? 'actor' })));
    return true;
  }

  // Sort by complete total order over all locus metadata and group identical loci
  // using permutation-invariant compensated summation on weights normalized by the
  // exact global maximum raw weight.
  validEntries.sort((a, b) => compareSocialLocus(a.loc, b.loc));

  const grouped: GroupedSocialEntry[] = [];
  const rawWeightsByActor = new Map<string, number[]>();

  let i = 0;
  while (i < validEntries.length) {
    const base = validEntries[i]!;
    const groupWeights: number[] = [];
    while (i < validEntries.length && compareSocialLocus(base.loc, validEntries[i]!.loc) === 0) {
      const normW = maxRawWeight > 0 ? validEntries[i]!.weight / maxRawWeight : 1;
      groupWeights.push(normW);
      let actorWeights = rawWeightsByActor.get(base.loc.actorId);
      if (!actorWeights) {
        actorWeights = [];
        rawWeightsByActor.set(base.loc.actorId, actorWeights);
      }
      actorWeights.push(normW);
      i++;
    }
    grouped.push({ loc: base.loc, weight: compSumExact(groupWeights) });
  }

  const weightsByActor = new Map<string, number>();
  for (const [id, ws] of rawWeightsByActor) {
    weightsByActor.set(id, compSumExact(ws));
  }

  const dominantLoc = pickDominantLocus(grouped);
  const uniqueIds = [...weightsByActor.keys()].sort();
  let chosen: string;

  if (uniqueIds.length === 1) {
    chosen = uniqueIds[0]!;
  } else {
    // Common highest-centrality trust neighbor (ties broken deterministically by
    // exact global max degree, exact global max trust sum, then lexicographic ID).
    const sets = uniqueIds.map(
      (id) => new Set([id, ...session.world.neighbors(id).map((n) => n.actor.id)]),
    );
    const commonCandidates = [...sets[0]!].filter((cand) => sets.every((s) => s.has(cand))).sort();

    let bestId: string | undefined;
    if (commonCandidates.length > 0) {
      const scored = commonCandidates.map((cand) => {
        const nb = session.world.neighbors(cand);
        return {
          id: cand,
          deg: nb.length,
          trustSum: compSumExact(nb.map((x) => x.trust)),
        };
      });
      let maxDeg = -1;
      for (const s of scored) {
        if (s.deg > maxDeg) maxDeg = s.deg;
      }
      const maxDegCandidates = scored.filter((s) => s.deg === maxDeg);
      let maxTrustSum = -1;
      for (const s of maxDegCandidates) {
        if (s.trustSum > maxTrustSum) maxTrustSum = s.trustSum;
      }
      const trustTol = Math.max(1, maxTrustSum) * MERGE_TIE_REL_TOL;
      bestId =
        maxDegCandidates.find((s) => maxTrustSum - s.trustSum <= trustTol)?.id ??
        maxDegCandidates[0]!.id;
    }

    chosen = bestId ?? pickTopWeightedId(uniqueIds, weightsByActor) ?? uniqueIds[0]!;
  }

  const mergedScope: SocialScope = fixedScope ?? dominantLoc.scope;
  let metaSource = dominantLoc;
  let mergedFactionId: string | undefined;
  let mergedTargetActorId: string | undefined;

  if (mergedScope === 'edge') {
    const edgeEntries = grouped.filter((g) => g.loc.scope === 'edge');
    const bridgeEntries = edgeEntries.filter((g) => g.loc.factionId === BRIDGE_SCOPE_MARKER);
    const directEdgeEntries = edgeEntries.filter((g) => g.loc.factionId !== BRIDGE_SCOPE_MARKER);

    const bridgeWeight = compSumExact(bridgeEntries.map((g) => g.weight));
    const directWeight = compSumExact(directEdgeEntries.map((g) => g.weight));
    const edgeMaxWeight = Math.max(bridgeWeight, directWeight);
    const edgeTol = edgeMaxWeight * MERGE_TIE_REL_TOL;

    let isBridge: boolean;
    if (bridgeEntries.length === 0) {
      isBridge = false;
    } else if (directEdgeEntries.length === 0) {
      isBridge = true;
    } else if (bridgeWeight - directWeight > edgeTol) {
      isBridge = true;
    } else if (directWeight - bridgeWeight > edgeTol) {
      isBridge = false;
    } else {
      isBridge = dominantLoc.factionId === BRIDGE_SCOPE_MARKER;
    }

    if (isBridge) {
      metaSource = pickDominantLocus(bridgeEntries);
      mergedFactionId = BRIDGE_SCOPE_MARKER;
      mergedTargetActorId = undefined;
    } else {
      metaSource =
        directEdgeEntries.length > 0 ? pickDominantLocus(directEdgeEntries) : dominantLoc;
      mergedFactionId =
        metaSource.factionId !== BRIDGE_SCOPE_MARKER ? metaSource.factionId : undefined;

      const rawTargetWeights = new Map<string, number[]>();
      let hadExplicitTarget = false;
      for (const g of directEdgeEntries) {
        const target = g.loc.targetActorId;
        if (target === undefined || !session.world.actor(target)) continue;
        hadExplicitTarget = true;
        if (target === chosen) continue;
        let ws = rawTargetWeights.get(target);
        if (!ws) {
          ws = [];
          rawTargetWeights.set(target, ws);
        }
        ws.push(g.weight);
      }

      if (rawTargetWeights.size > 0) {
        const targetWeights = new Map<string, number>();
        for (const [id, ws] of rawTargetWeights) {
          targetWeights.set(id, compSumExact(ws));
        }
        mergedTargetActorId = pickTopWeightedId([...targetWeights.keys()].sort(), targetWeights);
      } else if (hadExplicitTarget) {
        const otherInputActors = uniqueIds.filter((id) => id !== chosen);
        mergedTargetActorId = pickTopWeightedId(otherInputActors, weightsByActor);
      }
    }
  } else {
    mergedFactionId =
      metaSource.factionId !== BRIDGE_SCOPE_MARKER ? metaSource.factionId : undefined;
    if (
      metaSource.targetActorId !== undefined &&
      metaSource.targetActorId !== chosen &&
      session.world.actor(metaSource.targetActorId)
    ) {
      mergedTargetActorId = metaSource.targetActorId;
    }
  }

  const merged = makeSocialLocusData(chosen, {
    scope: mergedScope,
    ...(mergedTargetActorId !== undefined ? { targetActorId: mergedTargetActorId } : {}),
    ...(metaSource.fromActor !== undefined ? { fromActor: metaSource.fromActor } : {}),
    ...(mergedFactionId !== undefined ? { factionId: mergedFactionId } : {}),
    ...(metaSource.depth !== undefined ? { depth: metaSource.depth } : {}),
    ...(metaSource.topic !== undefined ? { topic: metaSource.topic } : {}),
  });
  sink.write(encodeLocus(merged));

  if (uniqueIds.length > 1) {
    session.emitRipple({
      ttl: 0.7,
      actorId: chosen,
      radius: 1.1,
      kind: 'join',
      label: `merge @ ${chosen}`,
    });
    session.pushEvent({
      run: session.activeRunId,
      type: 'join',
      detail: `0D social merge [${uniqueIds.join(', ')}] -> ${chosen}`,
      actorId: chosen,
    });
  }
  return true;
}

/* ========================================================================= */
/* 5. Stateless Immutable OGMR Specialized Social Adapter                    */
/* ========================================================================= */

const SOCIAL_SCOPE_MERGE_BINDINGS: ReadonlyArray<
  readonly [typeof SOCIAL_LOCUS_TAG[keyof typeof SOCIAL_LOCUS_TAG], SocialScope]
> = [
  [SOCIAL_LOCUS_TAG.ACTOR, 'actor'],
  [SOCIAL_LOCUS_TAG.NEIGHBORS, 'neighbors'],
  [SOCIAL_LOCUS_TAG.FACTION, 'faction'],
  [SOCIAL_LOCUS_TAG.RIVALS, 'rivals'],
  [SOCIAL_LOCUS_TAG.CITY, 'city'],
  [SOCIAL_LOCUS_TAG.EDGE, 'edge'],
];

/**
 * Builds ONE stateless immutable OGMR specialized `Adapter<SocialSession>`
 * implementing all 22 `ogmr.social.v1` concepts over pure 0D `SocialLocusData`
 * with zero global IN/OUT callbacks.
 */
export function createSocialAdapter(
  ctx: Context,
  lexicon: CompiledLexicon,
): Adapter<SocialSession> {
  const mName: MeasureNameLookup = (id: MeasureId): string =>
    lexicon.measureNames.get(id) ?? `m#${id}`;

  using ab = new AdapterBuilder<SocialSession>(ctx);

  // ---- 1. Strict Coverage, Unhandled-Locus Policy & Codec-Validated Classifier ----
  ab.setStrictFlags(
    AdapterStrictFlags.IN |
      AdapterStrictFlags.OUT_CONCEPT |
      AdapterStrictFlags.OUT_NONE |
      AdapterStrictFlags.LOCUS_TOTAL,
  );
  ab.setUnhandledLocusPolicy(UnhandledLocusPolicy.REST);
  ab.setClassifyLocus((_session, bytes) => classifySocialLocus(bytes));

  // ---- 2. Per-Measure IN & OUT(NONE) Handlers ----
  for (const [measureId, measureName] of lexicon.measureNames) {
    if (measureName === '__proto__' || measureName in Object.prototype) {
      throw new Error(`createSocialAdapter: unsupported prototype-key measure "${measureName}"`);
    }
    ab.setInHandler(LOCUS_TAG_ANY, measureId, makeSocialInHandler(measureName));
    ab.setOutHandler(
      LOCUS_TAG_ANY,
      measureId,
      CONCEPT_ID_NONE,
      makeSocialOutNoneHandler(measureName),
    );
  }

  // ---- 3. Modular Per-Concept (+ Per-Scope & Per-Measure) OUT Handlers ----
  const registerConcept = (conceptId: number, conceptName: string): void => {
    const scoperTransform = SOCIAL_SCOPER_TRANSFORMS.get(conceptName);
    if (scoperTransform !== undefined) {
      ab.setOutHandler(
        LOCUS_TAG_ANY,
        MEASURE_ID_NONE,
        conceptId,
        makeSocialScoperHandler(conceptName, scoperTransform, mName),
      );
      return;
    }

    switch (conceptName) {
      case 'hold':
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeHoldHandler(mName));
        return;

      case 'pulse_repeat':
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makePulseRepeatHandler(mName));
        return;

      case 'split_echo':
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeSplitEchoHandler(mName));
        return;

      case 'express':
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeExpressHandler(mName));
        for (const [measureId, measureName] of lexicon.measureNames) {
          ab.setOutHandler(
            LOCUS_TAG_ANY,
            measureId,
            conceptId,
            makeExpressHandler(() => measureName),
          );
        }
        return;

      case 'propagate':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makePropagateHandler(mName, null),
        );
        for (const [measureId, measureName] of lexicon.measureNames) {
          if (!isSocialMeasure(measureName)) continue;
          ab.setOutHandler(
            LOCUS_TAG_ANY,
            measureId,
            conceptId,
            makePropagateHandler(() => measureName, HOSTILE_SOCIAL_MEASURES.has(measureName)),
          );
        }
        return;

      case 'debate':
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeDebateHandler(mName));
        return;

      case 'leak':
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeLeakHandler(mName));
        return;

      case 'mobilize':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeMobilizeHandler(mName, resolveMobilizeFaction),
        );
        ab.setOutHandler(
          SOCIAL_LOCUS_TAG.RIVALS,
          MEASURE_ID_NONE,
          conceptId,
          makeMobilizeHandler(mName, (world, loc) =>
            loc.scope === 'rivals' && isSocialFaction(loc.factionId)
              ? loc.factionId
              : baselineMobilizeFaction(world, loc),
          ),
        );
        return;

      case 'censor':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeInstitutionHandler(
            'censor',
            15,
            (_s, _loc, actorIds, rawParam0, runId) => {
              const effectiveStrength = clamp(rawParam0 / 16, 0.1, 0.95);
              return {
                effectiveStrength,
                spec: { actorIds, strength: effectiveStrength, ownerRunId: runId },
              };
            },
            mName,
          ),
        );
        return;

      case 'amplify':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeInstitutionHandler(
            'amplify',
            1.6,
            (_s, _loc, actorIds, rawParam0, runId) => {
              const effectiveStrength = clamp(rawParam0, 1.05, 4.0);
              return {
                effectiveStrength,
                spec: { actorIds, strength: effectiveStrength, ownerRunId: runId },
              };
            },
            mName,
          ),
        );
        return;

      case 'forge_pact':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeInstitutionHandler(
            'forge_pact',
            0.35,
            (session, loc, actorIds, rawParam0, runId) =>
              buildForgePactSpec(session, loc, actorIds, rawParam0, runId),
            mName,
            true,
          ),
        );
        ab.setOutHandler(
          SOCIAL_LOCUS_TAG.EDGE,
          MEASURE_ID_NONE,
          conceptId,
          makeInstitutionHandler(
            'forge_pact',
            0.35,
            (session, loc, actorIds, rawParam0, runId) =>
              buildForgePactSpec(session, loc, actorIds, rawParam0, runId),
            mName,
            true,
          ),
        );
        return;

      case 'ostracize':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeInstitutionHandler(
            'ostracize',
            0.35,
            (_s, _loc, actorIds, rawParam0, runId) => {
              const effectiveStrength = clamp(rawParam0, 0.05, 1.0);
              return {
                effectiveStrength,
                spec: { actorIds, strength: effectiveStrength, ownerRunId: runId },
              };
            },
            mName,
          ),
        );
        return;

      case 'polarize':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeInstitutionHandler(
            'polarize',
            0.35,
            (_s, _loc, actorIds, rawParam0, runId) => {
              const effectiveStrength = clamp(rawParam0, 0.05, 1.0);
              return {
                effectiveStrength,
                spec: { actorIds, strength: effectiveStrength, ownerRunId: runId },
              };
            },
            mName,
          ),
        );
        return;

      case 'sense_measure':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeSocialSensorHandler('sense_measure', 1, mName, evaluateMeasureSensorFallback),
        );
        for (const [measureId, measureName] of lexicon.measureNames) {
          if (!isSocialMeasure(measureName)) continue;
          ab.setOutHandler(
            LOCUS_TAG_ANY,
            measureId,
            conceptId,
            makeSocialSensorHandler(
              'sense_measure',
              1,
              () => measureName,
              (world, _m, params, loc) =>
                evaluateTypedMeasureSensor(world, measureName, params, loc),
            ),
          );
        }
        return;

      case 'sense_leader':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeSocialSensorHandler('sense_leader', 0, mName, (world, _m, _p, loc) =>
            evaluateLeaderSensor(world, loc),
          ),
        );
        return;

      case 'sense_swing':
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeSocialSensorHandler('sense_swing', 0, mName, (world, _m, _p, loc) =>
            evaluateSwingSensor(world, loc),
          ),
        );
        return;

      default:
        throw new Error(
          `createSocialAdapter: unsupported concept "${conceptName}" (id=${conceptId}) in lexicon "${lexicon.id}"`,
        );
    }
  };

  for (const [conceptId, conceptName] of lexicon.conceptNames) {
    registerConcept(conceptId, conceptName);
  }

  // ---- 4. Homogeneous Per-Scope Merge Handlers (6) + Heterogeneous Global Fallback ----
  for (const [tag, scope] of SOCIAL_SCOPE_MERGE_BINDINGS) {
    ab.setMergeLociForLocus(tag, (session, entries, sink) =>
      mergeSocialEntries(session, entries, sink, scope),
    );
  }
  ab.setMergeLoci((session, entries, sink) => mergeSocialEntries(session, entries, sink));

  // ---- 5. Diagnostic & Cancel Residual Callbacks ----
  ab.setDiagnostic((session, diag) => {
    const runId = runIdOf(session, diag.sourceTag);
    session.diagnostics.push(diag);
    session.pushEvent({
      run: runId,
      type: 'diagnostic',
      detail: `code=${diag.code} ch=${diag.channelId} reported=${diag.reported} clamped=${diag.clamped}`,
      node: Number(diag.channelId),
    });
  });

  ab.setCancelResidual((session, info: CancelResidualInfo) => {
    const runId = runIdOf(session, info.sourceTag);
    const measureName = mName(info.measureId);
    const decoded = decodeLocus(info.locus);
    const actorId = isSocialLocus(decoded) ? decoded.actorId : undefined;
    session.recordConversionTraffic(info.measureId, info.amount, runId);
    session.recordCancelResidual(measureName, info.amount, runId, actorId);
  });

  return ab.build();
}
