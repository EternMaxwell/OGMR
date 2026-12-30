/**
 * Pure 0D OGMR v1.0.0 World-Adapter for `OccultWorld` (`worlds/occult/adapter.ts` -- `ogmr.occult.v1`).
 *
 * ZERO spatial coordinates, vectors, or layout hints are read or produced anywhere in this
 * adapter. Every locus is a pure 0D `OccultLocusData` (`scope`, `entityId`, optional
 * `targetEntityId`, `groupId`, `fromEntity`, `rite`) encoded via `kits/locus.ts`.
 *
 * Grounds all 25 `ogmr.occult.v1` concepts (3 core + 5 ritual ops + 4 classical sympathetic
 * conduit walkers + 5 reversible persistent bindings + 5 locus scopers + 3 veil-respecting
 * divination sensors) across all 12 native occult measures with exact open-system conservation
 * (`0.0e+0` imbalance, zero diagnostics, honest saturation, ward interception & shatter recoil,
 * full `cancelResidual` tracking, `OUT(NONE)` unhandled tracking, and 0-homogeneous `mergeLoci`).
 */
import {
  Adapter,
  AdapterBuilder,
  CloseReason,
  CONCEPT_ID_NONE,
  Context,
  type CancelResidualInfo,
  type ChannelId,
  type DiagnosticInfo,
  type LocusMergeEntry,
  type MeasureId,
  type OutChannelContext,
} from '../../../../bindings/node/src/index.ts';
import type { CompiledLexicon } from '../../presets/lexicon.ts';
import {
  decodeLocus,
  encodeLocus,
  isOccultLocus,
  makeOccultLocusData,
  withOccultScope,
  type OccultLocusData,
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
  HOSTILE_OCCULT_MEASURES,
  isOccultMeasure,
  type OccultMeasureName,
  type OccultWorld,
  type TieKind,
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

export type OccultLedgerSnapshot = LedgerTotals & {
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
    const fromId = lexicon.measures[c.from];
    const toId = lexicon.measures[c.to];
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

interface OccultRunConfig {
  readonly runId: number;
  readonly totalBudget: number;
  readonly initialLocus: OccultLocusData;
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
  timer: number;
  anchorId: string;
}

interface ConduitWalkState {
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly conceptName: WalkConceptName;
  readonly tieKind: TieKind;
  readonly measureName: string;
  readonly originId: string;
  currentId: string;
  fromId: string;
  previewNextId: string | null;
  readonly rite?: string;
  readonly maxHops: number;
  readonly hopDelay: number;
  readonly carriedEstimate: number;
  readonly preferredIds?: ReadonlySet<string>;
  hopsDone: number;
  timer: number;
  readonly visited: Set<string>;
  readonly reached: OccultLocusData[];
  repelledByWard: boolean;
  wardedNodeId?: string;
  stopped: boolean;
}

type WalkConceptName = 'walk_bloodline' | 'walk_covenant' | 'walk_resonance' | 'walk_curse';
type BindingConceptName = 'ward' | 'veil' | 'summon' | 'bind_vow' | 'consecrate';
type DivinationConceptName = 'divine_entity' | 'divine_measure' | 'divine_tie';

interface ActiveBindingState {
  readonly handle: number;
  readonly handles: number[];
  readonly entityIds: string[];
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly kind: BindingConceptName;
  readonly measureName: string;
  readonly strength: number;
  readonly anchorId: string;
  readonly summonId?: string;
}

interface ActiveDivinationState {
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly conceptName: DivinationConceptName;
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

const WALK_CONCEPT_TO_TIE: Readonly<Record<WalkConceptName, TieKind>> = {
  walk_bloodline: 'bloodline',
  walk_covenant: 'covenant',
  walk_resonance: 'resonance',
  walk_curse: 'curse',
};

const SCOPER_CONCEPTS: ReadonlySet<string> = new Set([
  'scope_sanctum',
  'scope_bloodline',
  'scope_covenant',
  'scope_relic',
  'bind_ritualist',
]);

const BINDING_CONCEPTS: ReadonlySet<string> = new Set([
  'ward',
  'veil',
  'summon',
  'bind_vow',
  'consecrate',
]);

const DIVINATION_CONCEPTS: ReadonlySet<string> = new Set([
  'divine_entity',
  'divine_measure',
  'divine_tie',
]);

function isWalkConcept(name: string): name is WalkConceptName {
  return (
    name === 'walk_bloodline' ||
    name === 'walk_covenant' ||
    name === 'walk_resonance' ||
    name === 'walk_curse'
  );
}

function chKey(sourceTag: bigint, channelId: ChannelId): string {
  return `${sourceTag}:${channelId}`;
}

function paramAt(params: readonly number[], index: number, fallback: number): number {
  const v = params[index];
  return v !== undefined && Number.isFinite(v) ? v : fallback;
}

function runIdOf(session: OccultSession, sourceTag: bigint): number {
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

function resolveOccultLocus(
  world: OccultWorld,
  bytes: Uint8Array,
  fallback?: OccultLocusData,
): OccultLocusData {
  const decoded = decodeLocus(bytes);
  if (isOccultLocus(decoded)) {
    const entityId = world.entity(decoded.entityId)
      ? decoded.entityId
      : fallback && world.entity(fallback.entityId)
        ? fallback.entityId
        : world.entityList()[0]?.id ?? decoded.entityId;
    return {
      ...decoded,
      entityId,
    };
  }
  if (fallback && world.entity(fallback.entityId)) {
    return { ...fallback };
  }
  const firstId = world.entityList()[0]?.id ?? 'altar';
  return makeOccultLocusData(firstId, { scope: 'entity', fromEntity: firstId });
}

function resolveOccultTargets(world: OccultWorld, loc: OccultLocusData): string[] {
  if (loc.scope === 'pair') {
    return world.resolveScope('pair', loc.entityId, loc.targetEntityId);
  }
  return world.resolveScope(loc.scope, loc.entityId, loc.groupId);
}

function applyOccultScoper(
  world: OccultWorld,
  conceptName: string,
  loc: OccultLocusData,
): OccultLocusData {
  const ritualistId = loc.fromEntity ?? loc.entityId;
  const currentEntity = world.entity(loc.entityId);

  switch (conceptName) {
    case 'scope_sanctum':
      return withOccultScope(loc, 'sanctum', {
        ...(currentEntity?.sanctumId !== undefined ? { groupId: currentEntity.sanctumId } : {}),
        fromEntity: ritualistId,
      });
    case 'scope_bloodline':
      return withOccultScope(loc, 'bloodline', {
        ...(currentEntity?.bloodlineId !== undefined ? { groupId: currentEntity.bloodlineId } : {}),
        fromEntity: ritualistId,
      });
    case 'scope_covenant':
      return withOccultScope(loc, 'covenant', {
        ...(currentEntity?.covenantId !== undefined ? { groupId: currentEntity.covenantId } : {}),
        fromEntity: ritualistId,
      });
    case 'scope_relic':
      return withOccultScope(loc, 'relic', {
        groupId: currentEntity?.relicId ?? undefined,
        fromEntity: ritualistId,
      });
    case 'bind_ritualist': {
      const boundId = world.entity(ritualistId) ? ritualistId : loc.entityId;
      return makeOccultLocusData(boundId, {
        scope: 'entity',
        fromEntity: boundId,
        ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
      });
    }
    default:
      return loc;
  }
}

function resolvePairEndpoints(
  world: OccultWorld,
  loc: OccultLocusData,
): { fromId: string; toId: string } {
  const rawFrom = loc.fromEntity ?? loc.entityId;
  const fromId = world.entity(rawFrom) ? rawFrom : loc.entityId;
  let toId = loc.targetEntityId ?? loc.entityId;
  if (toId === fromId || !world.entity(toId)) {
    const scopeTargets = resolveOccultTargets(world, loc).filter((id) => id !== fromId);
    if (scopeTargets.length > 0) {
      toId = scopeTargets[0]!;
    } else {
      const linked = world.linksOf(fromId).sort((a, b) => b.weight - a.weight);
      if (linked.length > 0) {
        toId = linked[0]!.entity.id;
      } else {
        toId = world.entityList().find((e) => e.id !== fromId)?.id ?? fromId;
      }
    }
  }
  return { fromId, toId };
}

const TIE_DIVINATION_PRIORITY: Readonly<Record<TieKind, number>> = {
  curse: 0,
  covenant: 1,
  resonance: 2,
  bloodline: 3,
};

function evaluateOccultDivination(
  world: OccultWorld,
  conceptName: DivinationConceptName,
  measureName: string,
  params: readonly number[],
  loc: OccultLocusData,
): {
  matched: boolean;
  hitEntityId: string;
  matchedIds: string[];
  masked: boolean;
  readiness: number;
  label: string;
} {
  const entityIds = resolveOccultTargets(world, loc);

  if (conceptName === 'divine_entity') {
    const pierce = clamp(paramAt(params, 0, 20), 0, 200);
    const res = world.divine_entity(entityIds, pierce);
    if (res.revealedIds.length > 0) {
      const targetId = res.revealedIds[0]!;
      return {
        matched: true,
        hitEntityId: targetId,
        matchedIds: res.revealedIds,
        masked: false,
        readiness: 1,
        label: `revealed:${res.revealedIds.length > 1 ? res.revealedIds.length : targetId}`,
      };
    }
    return {
      matched: false,
      hitEntityId: loc.entityId,
      matchedIds: [],
      masked: res.maskedIds.length > 0,
      readiness: 0,
      label: res.maskedIds.length > 0 ? 'veiled' : 'none',
    };
  }

  if (conceptName === 'divine_measure') {
    const threshold = paramAt(params, 0, 10);
    if (!isOccultMeasure(measureName)) {
      return {
        matched: false,
        hitEntityId: loc.entityId,
        matchedIds: [],
        masked: false,
        readiness: 0,
        label: 'unsupported',
      };
    }
    const res = world.divine_measure(entityIds, measureName, threshold, 0);
    let peakId = res.matchedIds[0] ?? loc.entityId;
    let peakVal = -1;
    for (const id of res.matchedIds) {
      const ent = world.entity(id);
      if (ent && ent.stats[measureName] > peakVal) {
        peakVal = ent.stats[measureName];
        peakId = ent.id;
      }
    }
    const matched = res.triggered && res.matchedIds.length > 0;
    return {
      matched,
      hitEntityId: peakId,
      matchedIds: res.matchedIds,
      masked: !matched && res.maskedIds.length > 0,
      readiness: clamp(res.max / Math.max(threshold, 1e-6), 0, 1),
      label: matched
        ? `${measureName}>=${threshold.toFixed(0)}`
        : res.maskedIds.length > 0
          ? 'veiled'
          : 'below',
    };
  }

  // divine_tie: prioritize active curse ties FIRST, then covenant/resonance/bloodline by weight, respecting veils.
  const originMasked =
    loc.fromEntity !== undefined &&
    loc.fromEntity !== loc.entityId &&
    world.isMaskedByVeil(loc.entityId, 0);
  if (originMasked) {
    return {
      matched: false,
      hitEntityId: loc.entityId,
      matchedIds: [],
      masked: true,
      readiness: 0,
      label: 'veiled',
    };
  }
  const allLinks = world.linksOf(loc.entityId);
  const links = allLinks
    .filter((l) => !world.isMaskedByVeil(l.entity.id, 0))
    .sort(
      (a, b) =>
        TIE_DIVINATION_PRIORITY[a.kind] - TIE_DIVINATION_PRIORITY[b.kind] ||
        b.weight - a.weight,
    );
  const best = links[0];
  if (!best) {
    return {
      matched: false,
      hitEntityId: loc.entityId,
      matchedIds: [],
      masked: allLinks.length > 0,
      readiness: 0,
      label: allLinks.length > 0 ? 'veiled' : 'no-tie',
    };
  }
  return {
    matched: true,
    hitEntityId: best.entity.id,
    matchedIds: [best.entity.id],
    masked: false,
    readiness: 1,
    label: `${best.kind}->${best.entity.id}`,
  };
}

function emitOccultDivinationMatches(
  divKind: DivinationConceptName,
  loc: OccultLocusData,
  matchedIds: readonly string[],
  hitEntityId: string,
  outCtx: OutChannelContext,
): void {
  const targets = matchedIds.length > 0 ? [...matchedIds] : [hitEntityId];
  const gains = makeExactEqualGains(targets.length, 1.0);
  const ritualistId = loc.fromEntity ?? loc.entityId;

  for (let i = 0; i < targets.length; i++) {
    const targetId = targets[i]!;
    const hitLoc = makeOccultLocusData(targetId, {
      scope: 'entity',
      fromEntity: ritualistId,
      ...(divKind === 'divine_tie' ? { targetEntityId: loc.entityId } : {}),
      ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
    });
    const encoded = encodeLocus(hitLoc);
    if (i === 0 || targetId === hitEntityId) {
      outCtx.setOutLocus(encoded);
    }
    outCtx.addMatch(encoded, gains[i]!);
  }
}

function syncConduitThreadViz(world: OccultWorld, st: ConduitWalkState): void {
  if (st.stopped || !st.previewNextId) {
    world.activeThreads.delete(st.vizId);
  } else {
    world.activeThreads.set(st.vizId, {
      id: st.vizId,
      fromId: st.currentId,
      toId: st.previewNextId,
      progress: clamp(st.timer / Math.max(st.hopDelay, 1e-4), 0, 1),
      steps: st.hopsDone,
      concealed: 0,
      tieKind: st.tieKind,
    });
  }
  world.syncThreadArray();
}

/* ========================================================================= */
/* 3. Per-World Mutable `OccultSession`                                      */
/* ========================================================================= */

export class OccultSession {
  readonly world: OccultWorld;
  readonly lexicon: CompiledLexicon;

  time = 0;
  activeRunId = 1;
  defaultBudget = 100;

  readonly runConfigs = new Map<bigint, OccultRunConfig>();
  readonly inChannels = new Map<string, InSupplyState>();
  readonly holds = new Map<string, HoldState>();
  readonly repeats = new Map<string, PulseRepeatState>();
  readonly walks = new Map<string, ConduitWalkState>();
  readonly bindings = new Map<string, ActiveBindingState>();
  readonly divinations = new Map<string, ActiveDivinationState>();
  readonly emitters = new Map<string, ActiveEmitterState>();
  readonly pendingBrokenWardChannels = new Set<number>();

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

  constructor(world: OccultWorld, lexicon: CompiledLexicon) {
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

  pollBrokenWards(): void {
    const broken = this.world.drainBrokenWards();
    for (const handle of broken) {
      this.pendingBrokenWardChannels.add(handle);
    }
  }

  registerRun(
    runId: number,
    budget: number,
    locus: OccultLocusData,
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
    for (const s of this.walks.values()) if (s.runId === runId) return true;
    for (const s of this.bindings.values()) if (s.runId === runId) return true;
    for (const s of this.divinations.values()) if (s.runId === runId) return true;
    for (const s of this.emitters.values()) if (s.runId === runId) return true;
    return false;
  }

  stepVisuals(dt: number): void {
    if (!(dt > 0) || !Number.isFinite(dt)) return;
    this.time += dt;
    this.pollBrokenWards();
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
    compAdd(this.ensureRunLedger(runId).cancelled, amount);
    this.pushEvent({
      run: runId,
      type: 'cancel-residual',
      detail: `cancelled ${amount.toFixed(3)} ${measure}${entityId ? ` @ ${entityId}` : ''}`,
      ...(entityId !== undefined ? { actorId: entityId } : {}),
    });
  }

  getRunResidual(runId: number): number {
    if (!this.hasActiveChannels(runId)) return 0;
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
    for (const w of this.walks.values()) {
      carriers.push({
        id: w.vizId,
        run: w.runId,
        instance: 1,
        node: Number(w.channelId),
        actorId: w.currentId,
        radius: 0.14,
        concept: w.conceptName,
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
    for (const b of this.bindings.values()) {
      modifiers.push({
        id: b.vizId,
        run: b.runId,
        instance: 1,
        node: Number(b.channelId),
        actorId: b.summonId ?? b.anchorId,
        radius: 1.35,
        coneCos: -1,
        concept: b.kind,
        strength: b.strength,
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
    for (const d of this.divinations.values()) {
      gates.push({
        id: d.vizId,
        run: d.runId,
        instance: 1,
        node: Number(d.channelId),
        actorId: d.anchorId,
        radius: 1.0,
        coneCos: -1,
        trigger: d.conceptName,
        ready: d.ready,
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

  getLedger(): OccultLedgerSnapshot {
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
    for (const b of this.bindings.values()) {
      if (b.kind === 'ward') {
        for (const h of b.handles) this.world.removeWard(h);
      } else if (b.kind === 'veil') {
        for (const h of b.handles) this.world.removeVeil(h);
      } else if (b.kind === 'summon') {
        this.world.banishSummon(b.handle);
      } else if (b.kind === 'bind_vow') {
        this.world.unbindVow(b.handle);
      } else if (b.kind === 'consecrate') {
        this.world.removeConsecration(b.handle);
      }
    }
    for (const w of this.walks.values()) {
      this.world.activeThreads.delete(w.vizId);
    }
    this.world.drainBrokenWards();
    this.world.syncThreadArray();

    this.runConfigs.clear();
    this.inChannels.clear();
    this.holds.clear();
    this.repeats.clear();
    this.walks.clear();
    this.bindings.clear();
    this.divinations.clear();
    this.emitters.clear();
    this.pendingBrokenWardChannels.clear();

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

export function createOccultSession(
  world: OccultWorld,
  lexicon: CompiledLexicon,
): OccultSession {
  return new OccultSession(world, lexicon);
}

/* ========================================================================= */
/* 4. Immediate Ritual Action Settlement (Shared by Pulse & Stream)          */
/* ========================================================================= */

function settleImmediateOccultConcept(
  session: OccultSession,
  runId: number,
  channelId: ChannelId,
  conceptName: string,
  measureId: MeasureId,
  measureName: string,
  params: readonly number[],
  budget: number,
  inLocusBytes: Uint8Array,
  outCtx: OutChannelContext,
  pulseKind: 'pulse' | 'stream',
): void {
  const loc = resolveOccultLocus(session.world, inLocusBytes);

  // ---- Scopers (forward 100% with updated outLocus, zero consumption) ----
  if (SCOPER_CONCEPTS.has(conceptName)) {
    const scoped = applyOccultScoper(session.world, conceptName, loc);
    outCtx.setOutLocus(encodeLocus(scoped));
    outCtx.consume(0);
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: conceptName,
      amount: budget,
    });
    return;
  }

  // ---- split_echo(count, decay) ----
  if (conceptName === 'split_echo') {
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
      actorId: loc.entityId,
      radius: 0.95,
      kind: 'match',
      concept: 'split_echo',
      label: `echo x${count}`,
    });
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'split_echo',
      amount: budget,
    });
    return;
  }

  // ---- channel(rate) ----
  if (conceptName === 'channel') {
    session.recordConversionTraffic(measureId, budget, runId);
    const entityIds = resolveOccultTargets(session.world, loc);
    const res = session.world.channel(entityIds, measureName, budget);
    if (res.brokenWards.length > 0) {
      session.pollBrokenWards();
    }
    const absorbed = clamp(res.absorbed, 0, budget);
    outCtx.consume(absorbed);
    session.recordAbsorbed(measureName, absorbed, runId);
    const focusId = res.affected[0] ?? loc.entityId;
    if (absorbed > 0) {
      session.emitRipple({
        ttl: 0.6,
        actorId: focusId,
        radius: Math.min(1.5, 0.65 + res.affected.length * 0.1),
        kind: 'emit',
        concept: measureName,
        label:
          res.intercepted > 0
            ? `warded ${res.intercepted.toFixed(1)}`
            : `+${absorbed.toFixed(1)} ${measureName}`,
      });
      session.pushEvent({
        run: runId,
        type: 'emit',
        detail: `channel ${absorbed.toFixed(1)} ${measureName} -> ${res.affected.length} entity(ies)${res.intercepted > 0 ? ` (ward=${res.intercepted.toFixed(1)})` : ''}${res.brokenWards.length > 0 ? ` (shattered=${res.brokenWards.length})` : ''}`,
        node: Number(channelId),
        actorId: focusId,
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'channel',
      amount: absorbed,
    });
    return;
  }

  // ---- purge(strength) ----
  if (conceptName === 'purge') {
    session.recordConversionTraffic(measureId, budget, runId);
    const rawStrength = paramAt(params, 0, 12);
    const effStrength = clamp(0.4 + rawStrength * 0.12, 0.25, 4);
    const entityIds = resolveOccultTargets(session.world, loc);
    const res = session.world.purge(entityIds, measureName, budget, effStrength);
    const absorbed = clamp(res.absorbed, 0, budget);
    outCtx.consume(absorbed);
    session.recordAbsorbed(measureName, absorbed, runId);
    if (res.purged > 0 || res.snappedTies.length > 0) {
      const targetId = res.affected[0] ?? loc.entityId;
      const matchLoc = makeOccultLocusData(targetId, {
        scope: 'entity',
        fromEntity: loc.fromEntity ?? loc.entityId,
        ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
      });
      const encoded = encodeLocus(matchLoc);
      outCtx.setOutLocus(encoded);
      outCtx.addMatch(encoded, 1.0);
      session.emitRipple({
        ttl: 0.65,
        actorId: targetId,
        radius: 1.1,
        kind: 'match',
        concept: 'purge',
        label: `purged ${res.purged.toFixed(1)}`,
      });
      session.pushEvent({
        run: runId,
        type: 'purge',
        detail: `purge cleansed ${res.purged.toFixed(1)}, snapped ${res.snappedTies.length} curse tie(s)`,
        node: Number(channelId),
        actorId: targetId,
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'purge',
      amount: absorbed,
    });
    return;
  }

  // ---- mark_true_name(strength) ----
  if (conceptName === 'mark_true_name') {
    session.recordConversionTraffic(measureId, budget, runId);
    const rawStrength = paramAt(params, 0, 12);
    const effStrength = clamp(0.4 + rawStrength * 0.12, 0.25, 4);
    const res = session.world.markTrueName(loc.entityId, measureName, budget, effStrength);
    const absorbed = clamp(res.absorbed, 0, budget);
    outCtx.consume(absorbed);
    session.recordAbsorbed(measureName, absorbed, runId);
    if (absorbed > 0) {
      const markedLoc = makeOccultLocusData(loc.entityId, {
        scope: 'entity',
        fromEntity: loc.fromEntity ?? loc.entityId,
        ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
      });
      const encoded = encodeLocus(markedLoc);
      outCtx.setOutLocus(encoded);
      outCtx.addMatch(encoded, 1.0);
      session.emitRipple({
        ttl: 0.65,
        actorId: loc.entityId,
        radius: 1.05,
        kind: 'match',
        concept: 'mark_true_name',
        label: `true-name ${res.trueNameMark.toFixed(0)}`,
      });
      session.pushEvent({
        run: runId,
        type: 'mark_true_name',
        detail: `inscribed true-name mark (${res.trueNameMark.toFixed(1)}) on ${loc.entityId}`,
        node: Number(channelId),
        actorId: loc.entityId,
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'mark_true_name',
      amount: absorbed,
    });
    return;
  }

  // ---- transfuse(ratio) ----
  if (conceptName === 'transfuse') {
    session.recordConversionTraffic(measureId, budget, runId);
    const ratio = clamp(paramAt(params, 0, 0.5), 0.1, 1.0);
    const { fromId, toId } = resolvePairEndpoints(session.world, loc);
    const res = session.world.transfuse(fromId, toId, measureName, budget, ratio);
    const absorbed = clamp(res.absorbed, 0, budget);
    outCtx.consume(absorbed);
    session.recordAbsorbed(measureName, absorbed, runId);
    if (res.transferred > 0) {
      const targetLoc = makeOccultLocusData(toId, {
        scope: 'entity',
        fromEntity: fromId,
        targetEntityId: toId,
        ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
      });
      const encoded = encodeLocus(targetLoc);
      outCtx.setOutLocus(encoded);
      outCtx.addMatch(encoded, 1.0);
      session.emitRipple({
        ttl: 0.65,
        actorId: toId,
        radius: 1.05,
        kind: 'match',
        concept: 'transfuse',
        label: `transfuse +${res.transferred.toFixed(1)}`,
      });
      session.pushEvent({
        run: runId,
        type: 'transfuse',
        detail: `transfused ${res.transferred.toFixed(1)} ${measureName} (${fromId} -> ${toId})`,
        node: Number(channelId),
        actorId: toId,
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'transfuse',
      amount: absorbed,
    });
    return;
  }

  // ---- sever_tie(strength) ----
  if (conceptName === 'sever_tie') {
    session.recordConversionTraffic(measureId, budget, runId);
    const rawStrength = paramAt(params, 0, 15);
    const effStrength = clamp(0.4 + rawStrength * 0.12, 0.25, 4);
    const res = session.world.severTie(
      loc.entityId,
      measureName,
      budget,
      effStrength,
      undefined,
      loc.targetEntityId,
    );
    const absorbed = clamp(res.absorbed, 0, budget);
    outCtx.consume(absorbed);
    session.recordAbsorbed(measureName, absorbed, runId);
    if (res.severedTie !== null) {
      const otherId =
        res.severedTie.from === loc.entityId ? res.severedTie.to : res.severedTie.from;
      const matchLoc = makeOccultLocusData(otherId, {
        scope: 'entity',
        fromEntity: loc.fromEntity ?? loc.entityId,
        targetEntityId: loc.entityId,
        ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
      });
      const encoded = encodeLocus(matchLoc);
      outCtx.setOutLocus(encoded);
      outCtx.addMatch(encoded, 1.0);
      session.emitRipple({
        ttl: 0.7,
        actorId: loc.entityId,
        radius: 1.1,
        kind: 'match',
        concept: 'sever_tie',
        label: `severed ${res.severedTie.kind}`,
      });
      session.pushEvent({
        run: runId,
        type: 'sever_tie',
        detail: `severed ${res.severedTie.kind} tie (${res.severedTie.from} <-> ${res.severedTie.to})`,
        node: Number(channelId),
        actorId: loc.entityId,
      });
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'sever_tie',
      amount: absorbed,
    });
    return;
  }

  // ---- Instant Divination Sensors (timeout === 0) ----
  if (DIVINATION_CONCEPTS.has(conceptName)) {
    const divKind = conceptName as DivinationConceptName;
    const evalRes = evaluateOccultDivination(session.world, divKind, measureName, params, loc);
    outCtx.consume(0);
    if (evalRes.matched) {
      emitOccultDivinationMatches(divKind, loc, evalRes.matchedIds, evalRes.hitEntityId, outCtx);
      session.emitRipple({
        ttl: 0.65,
        actorId: evalRes.hitEntityId,
        radius: 1.05,
        kind: 'fire',
        concept: conceptName,
        label: evalRes.label,
      });
    } else if (evalRes.masked) {
      session.world.logEvent(loc.entityId, 'VEIL MASKED!', '#818cf8', 2.4);
    }
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: conceptName,
      amount: budget,
    });
    return;
  }

  // Unknown or non-consuming concept fallback: leave unconsumed for honest accounting.
  outCtx.consume(0);
}

/* ========================================================================= */
/* 5. Stateless Immutable OGMR v1.0.0 Occult Adapter                         */
/* ========================================================================= */

/**
 * Builds ONE stateless immutable `Adapter<OccultSession>` implementing all 25
 * `ogmr.occult.v1` concepts over pure 0D `OccultLocusData`.
 */
export function createOccultAdapter(
  ctx: Context,
  lexicon: CompiledLexicon,
): Adapter<OccultSession> {
  const mName = (id: MeasureId): string => lexicon.measureNames.get(id) ?? `m#${id}`;
  const cName = (id: number): string | null => lexicon.conceptNames.get(id) ?? null;

  using ab = new AdapterBuilder<OccultSession>(ctx);

  // ---- 1. inChannelOpen ----
  ab.setInChannelOpen((session, info, openCtx) => {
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

    const rawSlice = st.ticksLeft <= 1 ? st.remaining : Math.min(st.remaining, st.perTick);
    const amount = Math.min(rawSlice, info.budget);
    if (amount > 0) {
      inCtx.supply(amount);
      session.recordInflow(mName(info.measureId), amount, st.runId, info.measureId);
      st.remaining = Math.max(0, st.remaining - amount);
      st.ticksLeft = Math.max(0, st.ticksLeft - 1);
    }
    if (st.remaining <= 1e-12 || st.ticksLeft <= 0) {
      inCtx.close();
    }
  });

  // ---- 3. inChannelClose ----
  ab.setInChannelClose((session, info) => {
    session.inChannels.delete(chKey(info.sourceTag, info.channelId));
    if (info.reason === CloseReason.CANCELLED) {
      session.activeRunIds.delete(runIdOf(session, info.sourceTag));
    }
  });

  // ---- 4. outChannelOpen ----
  ab.setOutChannelOpen((session, info, openCtx) => {
    const runId = runIdOf(session, info.sourceTag);
    const key = chKey(info.sourceTag, info.channelId);
    const measureName = mName(info.measureId);
    const conceptName = cName(info.conceptId);
    const loc = resolveOccultLocus(session.world, info.inLocus);

    if (!conceptName) {
      openCtx.setOutLocus(encodeLocus(loc));
      return;
    }

    // ---- Scopers: update outLocus at open so pre-split FLOW routes with scoped locus ----
    if (SCOPER_CONCEPTS.has(conceptName)) {
      const scoped = applyOccultScoper(session.world, conceptName, loc);
      openCtx.setOutLocus(encodeLocus(scoped));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: conceptName,
        amount: 0,
      });
      return;
    }

    // ---- hold(duration): B_eff = 0 sealed hold ----
    if (conceptName === 'hold') {
      const duration = clamp(paramAt(info.params, 0, 1.0), 0.02, 60);
      session.holds.set(key, {
        vizId: session.allocVizId(),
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
        detail: `hold armed (${duration.toFixed(2)}s) @ ${loc.entityId}`,
        node: Number(info.channelId),
        actorId: loc.entityId,
      });
      return;
    }

    // ---- pulse_repeat(count, interval): B_eff = 0 sealed timed bursts ----
    if (conceptName === 'pulse_repeat') {
      const count = Math.max(1, Math.floor(paramAt(info.params, 0, 3)));
      const interval = clamp(paramAt(info.params, 1, 0.25), 0.02, 10);
      session.repeats.set(key, {
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        totalBursts: count,
        remainingBursts: count,
        interval,
        timer: 0,
        anchorId: loc.entityId,
      });
      openCtx.setBandwidth(0);
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushEvent({
        run: runId,
        type: 'activate',
        detail: `pulse_repeat (${count}x every ${interval.toFixed(2)}s) @ ${loc.entityId}`,
        node: Number(info.channelId),
        actorId: loc.entityId,
      });
      return;
    }

    // ---- 4 Classical Sympathetic Conduit Walkers (walk_bloodline / covenant / resonance / curse) ----
    if (isWalkConcept(conceptName)) {
      const tieKind = WALK_CONCEPT_TO_TIE[conceptName];
      const maxHops = Math.max(1, Math.floor(paramAt(info.params, 0, 4)));
      const hopDelay = clamp(Math.min(paramAt(info.params, 1, 0.14), 0.14), 0.05, 0.14);
      const cfg = session.runConfigs.get(info.sourceTag);
      const carriedEstimate = cfg ? cfg.totalBudget : session.defaultBudget;
      const preferredIds =
        conceptName === 'walk_resonance' && loc.scope === 'relic'
          ? new Set(resolveOccultTargets(session.world, loc))
          : undefined;
      const visited = new Set<string>([loc.entityId]);
      const preview = session.world.stepConduit(loc.entityId, tieKind, visited, preferredIds);

      const st: ConduitWalkState = {
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        conceptName,
        tieKind,
        measureName,
        originId: loc.fromEntity ?? loc.entityId,
        currentId: loc.entityId,
        fromId: loc.fromEntity ?? loc.entityId,
        previewNextId: preview.nextId,
        ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
        maxHops,
        hopDelay,
        carriedEstimate,
        ...(preferredIds !== undefined ? { preferredIds } : {}),
        hopsDone: 0,
        timer: 0,
        visited,
        reached: [],
        repelledByWard: false,
        stopped: preview.nextId === null,
      };
      session.walks.set(key, st);
      syncConduitThreadViz(session.world, st);
      openCtx.setBandwidth(0);
      openCtx.setOutLocus(encodeLocus(loc));
      session.emitRipple({
        ttl: 0.55,
        actorId: loc.entityId,
        radius: 0.9,
        kind: 'spawn',
        concept: conceptName,
        label: `${tieKind} (${maxHops} hops)`,
      });
      session.pushEvent({
        run: runId,
        type: 'carrier-spawn',
        detail: `${conceptName} (${measureName}, maxHops=${maxHops}) launched at ${loc.entityId}`,
        node: Number(info.channelId),
        actorId: loc.entityId,
      });
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: conceptName,
        amount: 0,
      });
      return;
    }

    // ---- channel(rate): finite bandwidth when rate > 0 ----
    if (conceptName === 'channel') {
      const rate = paramAt(info.params, 0, 0);
      if (rate > 0) {
        openCtx.setBandwidth(clamp(rate, 0.01, 500));
      }
      session.emitters.set(key, {
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        conceptName: 'channel',
        measureName,
        anchorId: loc.entityId,
        elapsed: 0,
      });
      openCtx.setOutLocus(encodeLocus(loc));
      return;
    }

    // ---- Reversible Persistent Bindings (5): ward, veil, summon, bind_vow, consecrate ----
    if (BINDING_CONCEPTS.has(conceptName)) {
      const kind = conceptName as BindingConceptName;
      const handles: number[] = [];
      let entityIds: string[] = [loc.entityId];
      const upkeep = clamp(paramAt(info.params, 1, kind === 'summon' ? 12 : kind === 'ward' ? 10 : 8), 0.5, 200);
      let outLoc: OccultLocusData = loc;
      let strength = paramAt(info.params, 0, 1);
      let summonId: string | undefined;

      if (kind === 'ward') {
        strength = clamp(paramAt(info.params, 0, 40), 1, 500);
        entityIds = resolveOccultTargets(session.world, loc);
        for (const eid of entityIds) {
          const h = session.allocHandle();
          session.world.setWard(h, eid, strength, measureName);
          handles.push(h);
        }
      } else if (kind === 'veil') {
        strength = clamp(paramAt(info.params, 0, 25), 1, 200);
        entityIds = resolveOccultTargets(session.world, loc);
        for (const eid of entityIds) {
          const h = session.allocHandle();
          session.world.setVeil(h, eid, strength);
          handles.push(h);
        }
      } else if (kind === 'summon') {
        const h = session.allocHandle();
        handles.push(h);
        strength = clamp(paramAt(info.params, 0, 30), 1, 200);
        const anchor = session.world.entity(loc.entityId);
        const spawned = session.world.spawnSummon(h, loc.entityId, measureName, strength);
        summonId = spawned ? spawned.id : loc.entityId;
        entityIds = [summonId];
        // Radiate the summon's FLOW aura across the sanctum rather than self-saturating only the summon.
        outLoc = makeOccultLocusData(summonId, {
          scope: 'sanctum',
          ...(anchor?.sanctumId !== undefined ? { groupId: anchor.sanctumId } : {}),
          fromEntity: loc.fromEntity ?? loc.entityId,
          targetEntityId: loc.entityId,
          ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
        });
      } else if (kind === 'bind_vow') {
        const h = session.allocHandle();
        handles.push(h);
        strength = clamp(paramAt(info.params, 0, 0.5), 0.1, 1.0);
        const { fromId, toId } = resolvePairEndpoints(session.world, loc);
        entityIds = [fromId, toId];
        const tieKind: TieKind =
          measureName === 'blood'
            ? 'bloodline'
            : measureName === 'hex'
              ? 'curse'
              : 'covenant';
        const weight = clamp(0.4 + strength * 0.55, 0.2, 0.98);
        session.world.bindVow(h, fromId, toId, weight, tieKind);
        outLoc = makeOccultLocusData(fromId, {
          scope: 'pair',
          targetEntityId: toId,
          fromEntity: fromId,
          ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
        });
      } else if (kind === 'consecrate') {
        const h = session.allocHandle();
        handles.push(h);
        const rawStr = paramAt(info.params, 0, 1.5);
        strength = clamp(rawStr < 1 ? 1 + rawStr : rawStr, 1.05, 4.0);
        entityIds = resolveOccultTargets(session.world, loc);
        session.world.setConsecration(h, entityIds, measureName, strength);
      }

      const primaryHandle = handles[0] ?? session.allocHandle();
      session.bindings.set(key, {
        handle: primaryHandle,
        handles,
        entityIds,
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        kind,
        measureName,
        strength,
        anchorId: loc.entityId,
        ...(summonId !== undefined ? { summonId } : {}),
      });
      openCtx.setBandwidth(upkeep);
      openCtx.setOutLocus(encodeLocus(outLoc));
      session.emitRipple({
        ttl: 0.75,
        actorId: summonId ?? loc.entityId,
        radius: 1.15,
        kind: kind === 'summon' ? 'spawn' : 'modulate',
        concept: kind,
        label: kind === 'summon' ? `summon:${summonId ?? loc.entityId}` : `${kind} (${strength.toFixed(1)})`,
      });
      session.pushEvent({
        run: runId,
        type: 'binding-open',
        detail: `${kind} opened (strength=${strength.toFixed(2)}, upkeep=${upkeep.toFixed(1)}/s) @ ${summonId ?? loc.entityId}`,
        node: Number(info.channelId),
        actorId: summonId ?? loc.entityId,
      });
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: kind,
        amount: 0,
      });
      return;
    }

    // ---- Divination Sensors (3): timeout === 0 instant, timeout > 0 B_eff = 0 sealed wait ----
    if (DIVINATION_CONCEPTS.has(conceptName)) {
      const divKind = conceptName as DivinationConceptName;
      const timeoutIdx = divKind === 'divine_tie' ? 0 : 1;
      const timeout = clamp(paramAt(info.params, timeoutIdx, 0), 0, 30);
      if (timeout > 0) {
        openCtx.setBandwidth(0);
        session.divinations.set(key, {
          vizId: session.allocVizId(),
          runId,
          channelId: info.channelId,
          conceptName: divKind,
          timeout,
          elapsed: 0,
          ready: 0,
          anchorId: loc.entityId,
        });
      }
      openCtx.setOutLocus(encodeLocus(loc));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: divKind,
        amount: 0,
      });
      return;
    }

    openCtx.setOutLocus(encodeLocus(loc));
  });

  // ---- 5. outChannelPulse ----
  ab.setOutChannelPulse((session, info, outCtx) => {
    const runId = runIdOf(session, info.sourceTag);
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
    const conceptName = cName(info.conceptId);
    if (!conceptName) {
      outCtx.consume(0);
      return;
    }
    settleImmediateOccultConcept(
      session,
      runId,
      info.channelId,
      conceptName,
      info.measureId,
      measureName,
      info.params,
      info.budget,
      info.inLocus,
      outCtx,
      'pulse',
    );
  });

  // ---- 6. outChannelStream ----
  ab.setOutChannelStream((session, info, outCtx) => {
    const runId = runIdOf(session, info.sourceTag);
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
    const conceptName = cName(info.conceptId);
    if (!conceptName) {
      outCtx.consume(0);
      return;
    }

    // ---- hold(duration) ----
    if (conceptName === 'hold') {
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
      return;
    }

    // ---- pulse_repeat(count, interval) ----
    if (conceptName === 'pulse_repeat') {
      const rep = session.repeats.get(key);
      if (!rep) {
        outCtx.close();
        return;
      }
      if (info.dTau <= 0) return;
      const loc = resolveOccultLocus(session.world, info.inLocus);
      rep.anchorId = loc.entityId;
      rep.timer += info.dTau;

      while (rep.remainingBursts > 0 && rep.timer >= rep.interval) {
        rep.timer -= rep.interval;
        rep.remainingBursts--;
        session.emitRipple({
          ttl: 0.5,
          actorId: rep.anchorId,
          radius: 0.9,
          kind: 'pulse',
          concept: 'pulse_repeat',
          label: `burst ${rep.totalBursts - rep.remainingBursts}/${rep.totalBursts}`,
        });
      }

      if (rep.remainingBursts <= 0) {
        const encoded = encodeLocus(loc);
        const gains = makeExactEqualGains(rep.totalBursts, 0.85);
        outCtx.consume(0);
        outCtx.setOutLocus(encoded);
        for (const g of gains) {
          outCtx.addMatch(encoded, g);
        }
        outCtx.close();
        session.pushEvent({
          run: runId,
          type: 'fire',
          detail: `pulse_repeat released ${rep.totalBursts} burst(s) @ ${rep.anchorId}`,
          node: Number(info.channelId),
          actorId: rep.anchorId,
        });
      }
      return;
    }

    // ---- 4 Classical Sympathetic Conduit Walkers ----
    if (isWalkConcept(conceptName)) {
      const st = session.walks.get(key);
      if (!st) {
        outCtx.close();
        return;
      }
      if (info.dTau <= 0) return;

      const isHostile =
        st.tieKind === 'curse' ||
        (isOccultMeasure(st.measureName) &&
          HOSTILE_OCCULT_MEASURES.has(st.measureName as OccultMeasureName));

      if (!st.stopped) {
        st.timer += info.dTau;
        while (!st.stopped && st.timer >= st.hopDelay) {
          st.timer -= st.hopDelay;
          const step = session.world.stepConduit(
            st.currentId,
            st.tieKind,
            st.visited,
            st.preferredIds,
          );
          if (step.nextId === null) {
            st.previewNextId = null;
            st.stopped = true;
            break;
          }

          const prev = st.currentId;
          const arrived = step.nextId;
          const target = session.world.entity(arrived);

          // Check ward interception on hostile arrival at a warded entity using carried run mass.
          if (isHostile && target && session.world.wardOf(target) > 0) {
            const strike =
              info.budget > 0 ? info.budget : clamp(st.carriedEstimate * 0.3, 18, 220);
            const inter = session.world.interceptWard(arrived, st.measureName, strike);
            if (inter.brokenWards.length > 0) {
              session.pollBrokenWards();
              session.emitRipple({
                ttl: 0.75,
                actorId: arrived,
                radius: 1.2,
                kind: 'contact',
                concept: st.conceptName,
                label: 'ward-shatter',
              });
              session.pushEvent({
                run: runId,
                type: 'ward-shatter',
                detail: `${st.conceptName} shattered ward on ${arrived}`,
                node: Number(info.channelId),
                actorId: arrived,
              });
            }
            const repelled =
              inter.brokenWards.length === 0 || inter.remaining <= 1e-9;
            if (repelled) {
              st.repelledByWard = true;
              st.wardedNodeId = arrived;
              st.previewNextId = null;
              st.stopped = true;
              session.emitRipple({
                ttl: 0.75,
                actorId: arrived,
                radius: 1.15,
                kind: 'rest',
                concept: st.conceptName,
                label: `ward-repel @ ${arrived}`,
              });
              session.pushEvent({
                run: runId,
                type: 'ward-intercept',
                detail: `${st.conceptName} repelled by ward on ${arrived}; backlash to ${st.originId}`,
                node: Number(info.channelId),
                actorId: arrived,
              });
              break;
            }
          }

          st.visited.add(arrived);
          st.fromId = prev;
          st.currentId = arrived;
          st.hopsDone++;

          const reachedLoc = makeOccultLocusData(arrived, {
            scope: 'entity',
            fromEntity: st.originId,
            ...(st.rite !== undefined ? { rite: st.rite } : {}),
          });
          st.reached.push(reachedLoc);

          session.emitRipple({
            ttl: 0.6,
            actorId: arrived,
            radius: 0.9,
            kind: 'contact',
            concept: st.conceptName,
            label: `${st.tieKind} -> ${arrived}`,
          });
          session.pushEvent({
            run: runId,
            type: 'carrier-contact',
            detail: `${st.conceptName} traversed ${prev} -> ${arrived} (${st.hopsDone}/${st.maxHops})`,
            node: Number(info.channelId),
            actorId: arrived,
          });

          if (st.hopsDone >= st.maxHops) {
            st.previewNextId = null;
            st.stopped = true;
          } else {
            const nextPreview = session.world.stepConduit(
              st.currentId,
              st.tieKind,
              st.visited,
              st.preferredIds,
            );
            st.previewNextId = nextPreview.nextId;
            if (nextPreview.nextId === null) {
              st.stopped = true;
            }
          }
        }
      }

      syncConduitThreadViz(session.world, st);

      if (st.stopped) {
        const finalLoc = st.repelledByWard
          ? makeOccultLocusData(st.originId, {
              scope: 'entity',
              fromEntity: st.originId,
              ...(st.wardedNodeId !== undefined ? { targetEntityId: st.wardedNodeId } : {}),
              ...(st.rite !== undefined ? { rite: st.rite } : {}),
            })
          : makeOccultLocusData(st.currentId, {
              scope: 'entity',
              fromEntity: st.originId,
              ...(st.rite !== undefined ? { rite: st.rite } : {}),
            });
        outCtx.consume(0);
        outCtx.setOutLocus(encodeLocus(finalLoc));

        if (st.reached.length > 0) {
          const fullReach = !st.repelledByWard && st.reached.length >= st.maxHops;
          const matchTotal = fullReach
            ? 0.85
            : Math.min(0.85, st.reached.length / Math.max(1, st.maxHops));
          const gains = makeExactEqualGains(st.reached.length, matchTotal);
          for (let i = 0; i < st.reached.length; i++) {
            outCtx.addMatch(encodeLocus(st.reached[i]!), gains[i]!);
          }
        }

        session.emitRipple({
          ttl: 0.7,
          actorId: st.repelledByWard ? st.originId : st.currentId,
          radius: 1.1,
          kind: st.repelledByWard ? 'rest' : 'match',
          concept: st.conceptName,
          label: st.repelledByWard
            ? `backlash @ ${st.originId}`
            : `reached ${st.reached.length}`,
        });
        session.pushEvent({
          run: runId,
          type: 'carrier-end',
          detail: `${st.conceptName} ended @ ${st.repelledByWard ? st.originId : st.currentId} (hops=${st.reached.length}/${st.maxHops}${st.repelledByWard ? ', ward-backlash' : ''})`,
          node: Number(info.channelId),
          actorId: st.repelledByWard ? st.originId : st.currentId,
        });
        outCtx.close();
      }
      return;
    }

    // ---- Reversible Persistent Bindings (5) ----
    if (BINDING_CONCEPTS.has(conceptName)) {
      const b = session.bindings.get(key);
      if (!b) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }

      if (b.kind === 'ward') {
        session.pollBrokenWards();
        let anyBroken = false;
        for (const h of b.handles) {
          if (session.pendingBrokenWardChannels.delete(h)) {
            anyBroken = true;
          }
        }
        if (anyBroken) {
          outCtx.consume(0);
          outCtx.close();
          session.emitRipple({
            ttl: 0.8,
            actorId: b.anchorId,
            radius: 1.25,
            kind: 'rest',
            concept: 'ward',
            label: 'ward-broken -> REST',
          });
          session.pushEvent({
            run: runId,
            type: 'ward-break',
            detail: `ward on ${b.anchorId} shattered; unsealing remaining essence to REST`,
            node: Number(info.channelId),
            actorId: b.anchorId,
          });
          return;
        }
      }

      if (info.budget > 0) {
        session.recordConversionTraffic(info.measureId, info.budget, runId);
        outCtx.consume(info.budget);
        session.recordAbsorbed(measureName, info.budget, runId);
        session.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure: measureName,
          concept: b.kind,
          amount: info.budget,
        });
      }
      return;
    }

    // ---- Sealed-wait Divination Sensors (timeout > 0) ----
    if (DIVINATION_CONCEPTS.has(conceptName)) {
      const div = session.divinations.get(key);
      if (div) {
        const loc = resolveOccultLocus(session.world, info.inLocus);
        div.anchorId = loc.entityId;
        const evalRes = evaluateOccultDivination(
          session.world,
          div.conceptName,
          measureName,
          info.params,
          loc,
        );
        if (evalRes.matched) {
          outCtx.consume(0);
          emitOccultDivinationMatches(
            div.conceptName,
            loc,
            evalRes.matchedIds,
            evalRes.hitEntityId,
            outCtx,
          );
          outCtx.close();
          session.emitRipple({
            ttl: 0.75,
            actorId: evalRes.hitEntityId,
            radius: 1.15,
            kind: 'fire',
            concept: div.conceptName,
            label: evalRes.label,
          });
          return;
        }
        if (info.dTau > 0) {
          div.elapsed += info.dTau;
          div.ready = Math.max(
            evalRes.readiness,
            clamp(div.elapsed / Math.max(div.timeout, 1e-6), 0, 1),
          );
          if (div.elapsed >= div.timeout) {
            if (evalRes.masked) {
              session.world.logEvent(div.anchorId, 'VEIL MASKED!', '#818cf8', 2.4);
            }
            outCtx.consume(0);
            outCtx.close();
            session.emitRipple({
              ttl: 0.6,
              actorId: div.anchorId,
              radius: 0.9,
              kind: 'rest',
              concept: div.conceptName,
              label: 'timeout',
            });
          }
        }
        return;
      }
    }

    // ---- Immediate or rate-limited channel, purge, mark_true_name, transfuse, sever_tie, split_echo, scopers, instant divination ----
    const em = session.emitters.get(key);
    if (em && info.dTau > 0) {
      em.elapsed += info.dTau;
    }
    settleImmediateOccultConcept(
      session,
      runId,
      info.channelId,
      conceptName,
      info.measureId,
      measureName,
      info.params,
      info.budget,
      info.inLocus,
      outCtx,
      'stream',
    );
  });

  // ---- 7. outChannelClose ----
  ab.setOutChannelClose((session, info) => {
    const runId = runIdOf(session, info.sourceTag);
    const key = chKey(info.sourceTag, info.channelId);

    const w = session.walks.get(key);
    if (w) {
      session.world.activeThreads.delete(w.vizId);
      session.world.syncThreadArray();
      session.walks.delete(key);
    }

    const b = session.bindings.get(key);
    if (b) {
      if (b.kind === 'ward') {
        for (const h of b.handles) {
          session.world.removeWard(h);
          session.pendingBrokenWardChannels.delete(h);
        }
      } else if (b.kind === 'veil') {
        for (const h of b.handles) {
          session.world.removeVeil(h);
        }
      } else if (b.kind === 'summon') {
        session.world.banishSummon(b.handle);
      } else if (b.kind === 'bind_vow') {
        session.world.unbindVow(b.handle);
      } else if (b.kind === 'consecrate') {
        session.world.removeConsecration(b.handle);
      }
      session.bindings.delete(key);
      const reasonStr =
        info.reason === CloseReason.CANCELLED
          ? 'cancelled'
          : info.reason === CloseReason.BY_WORLD
            ? 'by-world'
            : 'depleted';
      session.pushEvent({
        run: runId,
        type: 'binding-close',
        detail: `${b.kind} released (${reasonStr}) @ ${b.summonId ?? b.anchorId}`,
        node: Number(info.channelId),
        actorId: b.summonId ?? b.anchorId,
      });
    }

    session.holds.delete(key);
    session.repeats.delete(key);
    session.divinations.delete(key);
    session.emitters.delete(key);

    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: 'close',
      measure: mName(info.measureId),
      concept: cName(info.conceptId),
      amount: 0,
    });
    if (info.reason === CloseReason.CANCELLED) {
      session.activeRunIds.delete(runId);
    }
  });

  // ---- 8. mergeLoci (pure 0D, 0-homogeneous & permutation-symmetric) ----
  ab.setMergeLoci((session, entries: readonly LocusMergeEntry[], sink) => {
    let maxWeight = 0;
    for (const entry of entries) {
      if (Number.isFinite(entry.weight) && entry.weight > maxWeight) {
        maxWeight = entry.weight;
      }
    }

    const weightsByEntity = new Map<string, number>();
    let dominantLoc: OccultLocusData | null = null;
    let dominantWeight = -1;

    for (const entry of entries) {
      if (!Number.isFinite(entry.weight) || !(entry.weight > 0)) continue;
      const loc = decodeLocus(entry.locus);
      if (isOccultLocus(loc) && session.world.entity(loc.entityId)) {
        const w = maxWeight > 0 ? entry.weight / maxWeight : 1;
        weightsByEntity.set(loc.entityId, (weightsByEntity.get(loc.entityId) ?? 0) + w);
        if (
          w > dominantWeight + 1e-12 ||
          (Math.abs(w - dominantWeight) <= 1e-12 &&
            dominantLoc &&
            loc.entityId < dominantLoc.entityId)
        ) {
          dominantWeight = w;
          dominantLoc = loc;
        }
      }
    }

    const uniqueIds = [...weightsByEntity.keys()].sort();
    if (uniqueIds.length === 0) {
      const fallback = session.world.entityList()[0]?.id ?? 'altar';
      sink.write(encodeLocus(makeOccultLocusData(fallback, { scope: 'entity' })));
      return true;
    }

    if (uniqueIds.length === 1) {
      const only = dominantLoc ?? makeOccultLocusData(uniqueIds[0]!, { scope: 'entity' });
      sink.write(encodeLocus(only));
      return true;
    }

    // Prefer a common resonant / altar anchor shared by all converging sympathetic loci.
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
        if (w > bestWeight + 1e-12) {
          bestWeight = w;
          bestId = id;
        }
      }
    }

    const chosen = bestId ?? uniqueIds[0]!;
    const merged = makeOccultLocusData(chosen, {
      scope: dominantLoc?.scope ?? 'entity',
      ...(dominantLoc?.fromEntity !== undefined ? { fromEntity: dominantLoc.fromEntity } : {}),
      ...(dominantLoc?.groupId !== undefined ? { groupId: dominantLoc.groupId } : {}),
      ...(dominantLoc?.targetEntityId !== undefined ? { targetEntityId: dominantLoc.targetEntityId } : {}),
      ...(dominantLoc?.rite !== undefined ? { rite: dominantLoc.rite } : {}),
    });
    sink.write(encodeLocus(merged));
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
      detail: `0D occult merge [${uniqueIds.join(', ')}] -> ${chosen}`,
      actorId: chosen,
    });
    return true;
  });

  // ---- 9. diagnostic ----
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

  // ---- 10. cancelResidual ----
  ab.setCancelResidual((session, info: CancelResidualInfo) => {
    const runId = runIdOf(session, info.sourceTag);
    const measureName = mName(info.measureId);
    const decoded = decodeLocus(info.locus);
    const entityId = isOccultLocus(decoded) ? decoded.entityId : undefined;
    session.recordConversionTraffic(info.measureId, info.amount, runId);
    session.recordCancelResidual(measureName, info.amount, runId, entityId);
  });

  return ab.build();
}
