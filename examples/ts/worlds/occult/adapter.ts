/**
 * Pure 0D OGMR Specialized World-Adapter for `OccultWorld`
 * (`worlds/occult/adapter.ts` -- `ogmr.occult.v1`).
 *
 * ZERO spatial coordinates, vectors, or layout hints are read or produced anywhere in this
 * adapter. Every locus is a pure 0D `OccultLocusData` (`scope`, `entityId`, optional
 * `targetEntityId`, `groupId`, `fromEntity`, `rite`) encoded via `kits/locus.ts`.
 *
 * Uses OGMR Native Adapter Specialization exclusively (ZERO global IN/OUT fallbacks):
 * - Strict coverage: `AdapterStrictFlags.IN | OUT_CONCEPT | OUT_NONE | LOCUS_TOTAL`
 *   with `UnhandledLocusPolicy.REST` and strict codec-validated classifier `classifyOccultLocus`
 *   matching `decodeLocus`.
 * - Per-measure `IN` handlers (`setInHandler`) and per-measure `OUT(NONE)` handlers
 *   (`setOutHandler(..., CONCEPT_ID_NONE, ...)`) closing directly over each measure name.
 * - Modular per-concept `OUT(concept)` handlers covering all 25 `ogmr.occult.v1` concepts
 *   (3 core + 5 ritual ops + 4 sympathetic conduit walkers + 5 reversible bindings +
 *   5 locus scopers + 3 veil-respecting divination sensors), with genuine `(L, 0, c)`
 *   scope specializations, `(0, m, c)` measure specializations, and `(L, m, c)` exact
 *   specializations (`walk_resonance` x `RELIC` x hostile, `bind_vow` x `PAIR` x measure).
 * - Homogeneous per-scope `setMergeLociForLocus` for all 6 `OCCULT_LOCUS_TAG` values plus
 *   a 0-homogeneous permutation-symmetric global `setMergeLoci` fallback for mixed/unclassified loci.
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
  type ConceptId,
  type DiagnosticInfo,
  type InHandler,
  type LocusMergeEntry,
  type LocusSink,
  type MeasureId,
  type MergeLociFn,
  type OutChannelCloseInfo,
  type OutChannelContext,
  type OutConceptHandler,
  type OutNoneHandler,
} from '@ogmr/node';
import type { CompiledLexicon } from '../../presets/lexicon.ts';
import {
  classifyOccultLocus,
  decodeLocus,
  encodeLocus,
  isOccultLocus,
  makeOccultLocusData,
  OCCULT_LOCUS_TAG,
  withOccultScope,
  type OccultLocusData,
  type OccultLocusTag,
  type OccultScope,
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
  readonly totalDuration: number;
  elapsed: number;
  timer: number;
  anchorId: string;
  readonly firedLoci: OccultLocusData[];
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
  handles: number[];
  entityIds: string[];
  readonly vizId: number;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly kind: BindingConceptName;
  readonly measureName: string;
  readonly strength: number;
  readonly anchorId: string;
  readonly locus: OccultLocusData;
  readonly originId?: string;
  readonly rite?: string;
  readonly summonId?: string;
  elapsed?: number;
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

function resolveScopedTargets(
  world: OccultWorld,
  loc: OccultLocusData,
  fixedScope?: OccultScope,
): string[] {
  const scope = fixedScope !== undefined && loc.scope === fixedScope ? fixedScope : loc.scope;
  if (scope === 'entity') {
    return world.entity(loc.entityId)
      ? [loc.entityId]
      : world.resolveScope('entity', loc.entityId);
  }
  if (scope === 'pair') {
    return world.resolveScope('pair', loc.entityId, loc.targetEntityId);
  }
  return world.resolveScope(scope, loc.entityId, loc.groupId);
}

type OccultScopeTransform = (world: OccultWorld, loc: OccultLocusData) => OccultLocusData;

const scopeToSanctum: OccultScopeTransform = (world, loc) => {
  const currentEntity = world.entity(loc.entityId);
  return withOccultScope(loc, 'sanctum', {
    ...(currentEntity?.sanctumId !== undefined ? { groupId: currentEntity.sanctumId } : {}),
    fromEntity: loc.fromEntity ?? loc.entityId,
  });
};

const scopeToBloodline: OccultScopeTransform = (world, loc) => {
  const currentEntity = world.entity(loc.entityId);
  return withOccultScope(loc, 'bloodline', {
    ...(currentEntity?.bloodlineId !== undefined ? { groupId: currentEntity.bloodlineId } : {}),
    fromEntity: loc.fromEntity ?? loc.entityId,
  });
};

const scopeToCovenant: OccultScopeTransform = (world, loc) => {
  const currentEntity = world.entity(loc.entityId);
  return withOccultScope(loc, 'covenant', {
    ...(currentEntity?.covenantId !== undefined ? { groupId: currentEntity.covenantId } : {}),
    fromEntity: loc.fromEntity ?? loc.entityId,
  });
};

const scopeToRelic: OccultScopeTransform = (world, loc) => {
  const currentEntity = world.entity(loc.entityId);
  return withOccultScope(loc, 'relic', {
    groupId: currentEntity?.relicId ?? undefined,
    fromEntity: loc.fromEntity ?? loc.entityId,
  });
};

const scopeToRitualist: OccultScopeTransform = (world, loc) => {
  const ritualistId = loc.fromEntity ?? loc.entityId;
  const boundId = world.entity(ritualistId) ? ritualistId : loc.entityId;
  return makeOccultLocusData(boundId, {
    scope: 'entity',
    fromEntity: boundId,
    ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
  });
};

function resolvePairEndpoints(
  world: OccultWorld,
  loc: OccultLocusData,
  fixedScope?: OccultScope,
): { fromId: string; toId: string } {
  const rawFrom = loc.fromEntity ?? loc.entityId;
  const fromId = world.entity(rawFrom) ? rawFrom : loc.entityId;
  let toId = loc.targetEntityId ?? loc.entityId;
  if (toId === fromId || !world.entity(toId)) {
    const scopeTargets = resolveScopedTargets(world, loc, fixedScope).filter((id) => id !== fromId);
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

interface OccultDivinationEval {
  matched: boolean;
  hitEntityId: string;
  matchedIds: string[];
  masked: boolean;
  readiness: number;
  label: string;
}

const TIE_DIVINATION_PRIORITY: Readonly<Record<TieKind, number>> = {
  curse: 0,
  covenant: 1,
  resonance: 2,
  bloodline: 3,
};

function evaluateDivineEntity(
  world: OccultWorld,
  params: readonly number[],
  loc: OccultLocusData,
  fixedScope?: OccultScope,
): OccultDivinationEval {
  const entityIds = resolveScopedTargets(world, loc, fixedScope);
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

function evaluateDivineMeasure(
  world: OccultWorld,
  measureName: OccultMeasureName,
  params: readonly number[],
  loc: OccultLocusData,
): OccultDivinationEval {
  const entityIds = resolveScopedTargets(world, loc);
  const threshold = paramAt(params, 0, 10);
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

function tieDivinationPriorityForMeasure(measureName: string): Readonly<Record<TieKind, number>> {
  if (measureName === 'blood') {
    return { bloodline: 0, curse: 1, covenant: 2, resonance: 3 };
  }
  if (measureName === 'aether' || measureName === 'resonance') {
    return { resonance: 0, curse: 1, covenant: 2, bloodline: 3 };
  }
  if (measureName === 'vow') {
    return { covenant: 0, curse: 1, resonance: 2, bloodline: 3 };
  }
  return TIE_DIVINATION_PRIORITY;
}

function evaluateDivineTie(
  world: OccultWorld,
  loc: OccultLocusData,
  measureName = '',
): OccultDivinationEval {
  // Prioritize ties matching the divination measure (curse first for faith/spirit/hex,
  // bloodline first for blood, resonance first for aether/resonance, covenant first for vow),
  // breaking ties by weight and respecting veils.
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
  const priority = tieDivinationPriorityForMeasure(measureName);
  const allLinks = world.linksOf(loc.entityId);
  const links = allLinks
    .filter((l) => !world.isMaskedByVeil(l.entity.id, 0))
    .sort(
      (a, b) =>
        priority[a.kind] - priority[b.kind] ||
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
  attachOriginTarget: boolean,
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
      ...(attachOriginTarget ? { targetEntityId: loc.entityId } : {}),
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
  readonly pendingBrokenWardAttackers = new Map<number, string>();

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
      const attacker = this.world.takeBrokenWardAttacker(handle);
      if (attacker !== undefined) {
        this.pendingBrokenWardAttackers.set(handle, attacker);
      }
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
      if (v > 0) {
        Object.defineProperty(out, m, {
          value: v,
          enumerable: true,
          writable: true,
          configurable: true,
        });
      }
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
      for (const [k, v] of m) {
        Object.defineProperty(rec, k, {
          value: v,
          enumerable: true,
          writable: true,
          configurable: true,
        });
      }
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
    this.pendingBrokenWardAttackers.clear();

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
/* 4. Modular OGMR Specialized Handler Factories                             */
/* ========================================================================= */

type MeasureNameResolver = (id: MeasureId) => string;

/* ---- 4.1 Per-Measure IN Handler ---- */

function makeOccultInHandler(measureName: string): InHandler<OccultSession> {
  return {
    open(session, info, openCtx) {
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
        measure: measureName,
        concept: null,
        amount: perEntry,
      });
    },
    step(session, info, inCtx) {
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
    close(session, info) {
      session.inChannels.delete(chKey(info.sourceTag, info.channelId));
      if (info.reason === CloseReason.CANCELLED) {
        session.activeRunIds.delete(runIdOf(session, info.sourceTag));
      }
    },
  };
}

/* ---- 4.2 Per-Measure OUT(NONE) Handler ---- */

function makeOccultOutNoneHandler(measureName: string): OutNoneHandler<OccultSession> {
  const handleUnhandled = (
    session: OccultSession,
    info: { readonly sourceTag: bigint; readonly channelId: ChannelId; readonly budget: number },
  ): void => {
    const runId = runIdOf(session, info.sourceTag);
    session.recordUnhandled(measureName, info.budget, runId);
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: 'unhandled',
      measure: measureName,
      concept: null,
      amount: info.budget,
    });
  };
  return {
    pulse: handleUnhandled,
    stream: handleUnhandled,
  };
}

/* ---- 4.3 Shared OUT(concept) Teardown Helper ---- */

function finishConceptClose(
  session: OccultSession,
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

/* ---- 4.4 Core Timing & Echo Handlers (3) ---- */

function makeHoldHandler(mName: MeasureNameResolver): OutConceptHandler<OccultSession> {
  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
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
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'hold',
        amount: 0,
      });
    },
    pulse(_session, _info, outCtx) {
      if (outCtx) outCtx.consume(0);
    },
    stream(session, info, outCtx) {
      if (!outCtx) return;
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
    close(session, info) {
      session.holds.delete(chKey(info.sourceTag, info.channelId));
      finishConceptClose(session, info, mName(info.measureId), 'hold');
    },
  };
}

function makePulseRepeatHandler(mName: MeasureNameResolver): OutConceptHandler<OccultSession> {
  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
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
        anchorId: loc.entityId,
        firedLoci: [],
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
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'pulse_repeat',
        amount: 0,
      });
    },
    pulse(_session, _info, outCtx) {
      // Sealed carrier: bursts advance strictly on timed stream ticks.
      if (outCtx) outCtx.consume(0);
    },
    stream(session, info, outCtx) {
      if (!outCtx) return;
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const rep = session.repeats.get(key);
      if (!rep) {
        outCtx.close();
        return;
      }
      const loc = resolveOccultLocus(session.world, info.inLocus);
      const encoded = encodeLocus(loc);
      rep.anchorId = loc.entityId;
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
    close(session, info) {
      session.repeats.delete(chKey(info.sourceTag, info.channelId));
      finishConceptClose(session, info, mName(info.measureId), 'pulse_repeat');
    },
  };
}

function makeSplitEchoHandler(mName: MeasureNameResolver): OutConceptHandler<OccultSession> {
  const settle = (
    session: OccultSession,
    info: {
      readonly sourceTag: bigint;
      readonly channelId: ChannelId;
      readonly measureId: MeasureId;
      readonly params: readonly number[];
      readonly budget: number;
      readonly inLocus: Uint8Array;
    },
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (!outCtx) return;
    const runId = runIdOf(session, info.sourceTag);
    const measureName = mName(info.measureId);
    const loc = resolveOccultLocus(session.world, info.inLocus);
    const count = Math.max(1, Math.floor(paramAt(info.params, 0, 3)));
    const decay = clamp(paramAt(info.params, 1, 0.65), 0.1, 0.95);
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
      channelId: Number(info.channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'split_echo',
      amount: info.budget,
    });
  };

  return {
    open(session, info, openCtx) {
      const loc = resolveOccultLocus(session.world, info.inLocus);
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
    pulse(session, info, outCtx) {
      settle(session, info, outCtx, 'pulse');
    },
    stream(session, info, outCtx) {
      settle(session, info, outCtx, 'stream');
    },
    close(session, info) {
      finishConceptClose(session, info, mName(info.measureId), 'split_echo');
    },
  };
}

/* ---- 4.5 0D Locus Scoper Handlers (5) ---- */

function makeScoperHandler(
  conceptName: string,
  transform: OccultScopeTransform,
  mName: MeasureNameResolver,
): OutConceptHandler<OccultSession> {
  const settle = (
    session: OccultSession,
    info: {
      readonly sourceTag: bigint;
      readonly channelId: ChannelId;
      readonly measureId: MeasureId;
      readonly budget: number;
      readonly inLocus: Uint8Array;
    },
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (!outCtx) return;
    const runId = runIdOf(session, info.sourceTag);
    const loc = resolveOccultLocus(session.world, info.inLocus);
    const scoped = transform(session.world, loc);
    outCtx.setOutLocus(encodeLocus(scoped));
    outCtx.consume(0);
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: pulseKind,
      measure: mName(info.measureId),
      concept: conceptName,
      amount: info.budget,
    });
  };

  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const loc = resolveOccultLocus(session.world, info.inLocus);
      const scoped = transform(session.world, loc);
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
    pulse(session, info, outCtx) {
      settle(session, info, outCtx, 'pulse');
    },
    stream(session, info, outCtx) {
      settle(session, info, outCtx, 'stream');
    },
    close(session, info) {
      finishConceptClose(session, info, mName(info.measureId), conceptName);
    },
  };
}

/* ---- 4.6 Direct Ritual Action Handlers (5) ---- */

function makeChannelHandler(
  mName: MeasureNameResolver,
  fixedScope?: OccultScope,
): OutConceptHandler<OccultSession> {
  const settle = (
    session: OccultSession,
    info: {
      readonly sourceTag: bigint;
      readonly channelId: ChannelId;
      readonly measureId: MeasureId;
      readonly budget: number;
      readonly inLocus: Uint8Array;
    },
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (!outCtx) return;
    const runId = runIdOf(session, info.sourceTag);
    const measureName = mName(info.measureId);
    const loc = resolveOccultLocus(session.world, info.inLocus);
    session.recordConversionTraffic(info.measureId, info.budget, runId);
    const entityIds = resolveScopedTargets(session.world, loc, fixedScope);
    const res = session.world.channel(entityIds, measureName, info.budget, {
      ...(loc.fromEntity !== undefined ? { attackerId: loc.fromEntity } : {}),
    });
    if (res.brokenWards.length > 0) {
      session.pollBrokenWards();
    }
    const absorbed = clamp(res.absorbed, 0, info.budget);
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
        node: Number(info.channelId),
        actorId: focusId,
      });
    }
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'channel',
      amount: absorbed,
    });
  };

  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = mName(info.measureId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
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
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure: measureName,
        concept: 'channel',
        amount: 0,
      });
    },
    pulse(session, info, outCtx) {
      settle(session, info, outCtx, 'pulse');
    },
    stream(session, info, outCtx) {
      const em = session.emitters.get(chKey(info.sourceTag, info.channelId));
      if (em && info.dTau > 0) {
        em.elapsed += info.dTau;
      }
      settle(session, info, outCtx, 'stream');
    },
    close(session, info) {
      session.emitters.delete(chKey(info.sourceTag, info.channelId));
      finishConceptClose(session, info, mName(info.measureId), 'channel');
    },
  };
}

function makePurgeHandler(
  mName: MeasureNameResolver,
  fixedScope?: OccultScope,
): OutConceptHandler<OccultSession> {
  const settle = (
    session: OccultSession,
    info: {
      readonly sourceTag: bigint;
      readonly channelId: ChannelId;
      readonly measureId: MeasureId;
      readonly params: readonly number[];
      readonly budget: number;
      readonly inLocus: Uint8Array;
    },
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (!outCtx) return;
    const runId = runIdOf(session, info.sourceTag);
    const measureName = mName(info.measureId);
    const loc = resolveOccultLocus(session.world, info.inLocus);
    session.recordConversionTraffic(info.measureId, info.budget, runId);
    const rawStrength = paramAt(info.params, 0, 12);
    const effStrength = clamp(0.4 + rawStrength * 0.12, 0.25, 4);
    const entityIds = resolveScopedTargets(session.world, loc, fixedScope);
    const res = session.world.purge(entityIds, measureName, info.budget, effStrength);
    const absorbed = clamp(res.absorbed, 0, info.budget);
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
        node: Number(info.channelId),
        actorId: targetId,
      });
    }
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'purge',
      amount: absorbed,
    });
  };

  return {
    open(session, info, openCtx) {
      openCtx.setOutLocus(encodeLocus(resolveOccultLocus(session.world, info.inLocus)));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId: runIdOf(session, info.sourceTag),
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'purge',
        amount: 0,
      });
    },
    pulse(session, info, outCtx) {
      settle(session, info, outCtx, 'pulse');
    },
    stream(session, info, outCtx) {
      settle(session, info, outCtx, 'stream');
    },
    close(session, info) {
      finishConceptClose(session, info, mName(info.measureId), 'purge');
    },
  };
}

function makeMarkTrueNameHandler(
  mName: MeasureNameResolver,
  fixedMeasureName?: string,
): OutConceptHandler<OccultSession> {
  const resolveMeasure = (id: MeasureId): string => fixedMeasureName ?? mName(id);
  const settle = (
    session: OccultSession,
    info: {
      readonly sourceTag: bigint;
      readonly channelId: ChannelId;
      readonly measureId: MeasureId;
      readonly params: readonly number[];
      readonly budget: number;
      readonly inLocus: Uint8Array;
    },
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (!outCtx) return;
    const runId = runIdOf(session, info.sourceTag);
    const measureName = resolveMeasure(info.measureId);
    const loc = resolveOccultLocus(session.world, info.inLocus);
    session.recordConversionTraffic(info.measureId, info.budget, runId);
    const rawStrength = paramAt(info.params, 0, 12);
    const effStrength = clamp(0.4 + rawStrength * 0.12, 0.25, 4);
    const res = session.world.markTrueName(loc.entityId, measureName, info.budget, effStrength);
    const absorbed = clamp(res.absorbed, 0, info.budget);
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
        node: Number(info.channelId),
        actorId: loc.entityId,
      });
    }
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'mark_true_name',
      amount: absorbed,
    });
  };

  return {
    open(session, info, openCtx) {
      openCtx.setOutLocus(encodeLocus(resolveOccultLocus(session.world, info.inLocus)));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId: runIdOf(session, info.sourceTag),
        kind: 'out-open',
        measure: resolveMeasure(info.measureId),
        concept: 'mark_true_name',
        amount: 0,
      });
    },
    pulse(session, info, outCtx) {
      settle(session, info, outCtx, 'pulse');
    },
    stream(session, info, outCtx) {
      settle(session, info, outCtx, 'stream');
    },
    close(session, info) {
      finishConceptClose(session, info, resolveMeasure(info.measureId), 'mark_true_name');
    },
  };
}

function makeTransfuseHandler(
  mName: MeasureNameResolver,
  fixedScope?: OccultScope,
): OutConceptHandler<OccultSession> {
  const settle = (
    session: OccultSession,
    info: {
      readonly sourceTag: bigint;
      readonly channelId: ChannelId;
      readonly measureId: MeasureId;
      readonly params: readonly number[];
      readonly budget: number;
      readonly inLocus: Uint8Array;
    },
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (!outCtx) return;
    const runId = runIdOf(session, info.sourceTag);
    const measureName = mName(info.measureId);
    const loc = resolveOccultLocus(session.world, info.inLocus);
    session.recordConversionTraffic(info.measureId, info.budget, runId);
    const ratio = clamp(paramAt(info.params, 0, 0.5), 0.1, 1.0);
    const effectiveScope =
      fixedScope !== undefined && loc.scope === fixedScope ? fixedScope : loc.scope;
    const groupTargets =
      effectiveScope === 'entity' || effectiveScope === 'pair'
        ? []
        : resolveScopedTargets(session.world, loc, fixedScope);

    if (groupTargets.length >= 2 && isOccultMeasure(measureName)) {
      // Multi-entity group transfusion: siphon from scoped members into the ritualist/anchor first,
      // then circulate any remaining budget across non-anchor relics/peers into living recipients.
      const anchorId =
        loc.fromEntity && groupTargets.includes(loc.fromEntity)
          ? loc.fromEntity
          : loc.entityId;
      const donors = groupTargets.filter((id) => id !== anchorId);
      let remaining = info.budget;
      let totalAbsorbed = 0;
      let totalTransferred = 0;
      const recipients = new Set<string>();

      // Phase 1: siphon evenly from all scoped peers into anchorId (ritualist).
      for (let pass = 0; pass < 4 && remaining > 1e-9; pass++) {
        const activeDonors = donors.filter((id) => {
          const e = session.world.entity(id);
          return e !== undefined && e.stats[measureName] > 1e-9;
        });
        if (activeDonors.length === 0) break;
        const share = remaining / activeDonors.length;
        let passAbs = 0;
        for (const srcId of activeDonors) {
          if (remaining <= 1e-9) break;
          const draw = Math.min(remaining, share);
          const r = session.world.transfuse(srcId, anchorId, measureName, draw, ratio);
          if (r.absorbed > 0) {
            remaining -= r.absorbed;
            totalAbsorbed += r.absorbed;
            totalTransferred += r.transferred;
            passAbs += r.absorbed;
            recipients.add(anchorId);
          }
        }
        if (passAbs <= 1e-9) break;
      }

      // Phase 2: redistribute remaining budget from non-anchor relics/peers across the group
      // without draining anchorId's freshly gathered essence.
      if (remaining > 1e-9) {
        const donorOrder = (id: string): number => {
          const e = session.world.entity(id);
          if (!e) return 2;
          return e.kind === 'person' ? 1 : 0;
        };
        for (let iter = 0; iter < donors.length * 4 && remaining > 1e-9; iter++) {
          const sortedDonors = donors
            .map((id) => session.world.entity(id))
            .filter((e): e is NonNullable<typeof e> => e !== undefined && e.stats[measureName] > 1e-9)
            .sort(
              (a, b) =>
                donorOrder(a.id) - donorOrder(b.id) ||
                b.stats[measureName] - a.stats[measureName],
            );
          if (sortedDonors.length === 0) break;
          let progressed = false;
          for (const src of sortedDonors) {
            if (remaining <= 1e-9) break;
            const dst = donors
              .map((id) => session.world.entity(id))
              .filter(
                (e): e is NonNullable<typeof e> =>
                  e !== undefined && e.id !== src.id && 100 - e.stats[measureName] > 1e-9,
              )
              .sort(
                (a, b) =>
                  (b.kind === 'person' ? 1 : 0) - (a.kind === 'person' ? 1 : 0) ||
                  a.stats[measureName] - b.stats[measureName],
              )[0];
            if (!dst) continue;
            const r = session.world.transfuse(src.id, dst.id, measureName, remaining, ratio);
            if (r.absorbed > 0) {
              remaining -= r.absorbed;
              totalAbsorbed += r.absorbed;
              totalTransferred += r.transferred;
              recipients.add(dst.id);
              progressed = true;
            }
          }
          if (!progressed) break;
        }
      }

      const absorbed = clamp(totalAbsorbed, 0, info.budget);
      outCtx.consume(absorbed);
      session.recordAbsorbed(measureName, absorbed, runId);
      if (totalTransferred > 0) {
        const recList = [...recipients];
        const gains = makeExactEqualGains(recList.length, 1.0);
        for (let i = 0; i < recList.length; i++) {
          const recId = recList[i]!;
          const targetLoc = makeOccultLocusData(recId, {
            scope: 'entity',
            fromEntity: anchorId,
            targetEntityId: recId,
            ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
          });
          const encoded = encodeLocus(targetLoc);
          if (i === 0) outCtx.setOutLocus(encoded);
          outCtx.addMatch(encoded, gains[i]!);
        }
        session.emitRipple({
          ttl: 0.65,
          actorId: anchorId,
          radius: 1.15,
          kind: 'match',
          concept: 'transfuse',
          label: `transfuse +${totalTransferred.toFixed(1)}`,
        });
        session.pushEvent({
          run: runId,
          type: 'transfuse',
          detail: `transfused ${totalTransferred.toFixed(1)} ${measureName} across ${groupTargets.length} ${effectiveScope} entities -> ${recList.join(', ')}`,
          node: Number(info.channelId),
          actorId: anchorId,
        });
      }
      session.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: pulseKind,
        measure: measureName,
        concept: 'transfuse',
        amount: absorbed,
      });
      return;
    }

    const { fromId, toId } = resolvePairEndpoints(session.world, loc, fixedScope);
    const res = session.world.transfuse(fromId, toId, measureName, info.budget, ratio);
    const absorbed = clamp(res.absorbed, 0, info.budget);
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
        node: Number(info.channelId),
        actorId: toId,
      });
    }
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'transfuse',
      amount: absorbed,
    });
  };

  return {
    open(session, info, openCtx) {
      openCtx.setOutLocus(encodeLocus(resolveOccultLocus(session.world, info.inLocus)));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId: runIdOf(session, info.sourceTag),
        kind: 'out-open',
        measure: mName(info.measureId),
        concept: 'transfuse',
        amount: 0,
      });
    },
    pulse(session, info, outCtx) {
      settle(session, info, outCtx, 'pulse');
    },
    stream(session, info, outCtx) {
      settle(session, info, outCtx, 'stream');
    },
    close(session, info) {
      finishConceptClose(session, info, mName(info.measureId), 'transfuse');
    },
  };
}

function makeSeverTieHandler(
  mName: MeasureNameResolver,
  fixedMeasureName?: string,
  kindFilter?: TieKind,
): OutConceptHandler<OccultSession> {
  const resolveMeasure = (id: MeasureId): string => fixedMeasureName ?? mName(id);
  const settle = (
    session: OccultSession,
    info: {
      readonly sourceTag: bigint;
      readonly channelId: ChannelId;
      readonly measureId: MeasureId;
      readonly params: readonly number[];
      readonly budget: number;
      readonly inLocus: Uint8Array;
    },
    outCtx: OutChannelContext | null,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    if (!outCtx) return;
    const runId = runIdOf(session, info.sourceTag);
    const measureName = resolveMeasure(info.measureId);
    const loc = resolveOccultLocus(session.world, info.inLocus);
    session.recordConversionTraffic(info.measureId, info.budget, runId);
    const rawStrength = paramAt(info.params, 0, 15);
    const effStrength = clamp(0.4 + rawStrength * 0.12, 0.25, 4);
    const res = session.world.severTie(
      loc.entityId,
      measureName,
      info.budget,
      effStrength,
      kindFilter,
      loc.targetEntityId,
    );
    const absorbed = clamp(res.absorbed, 0, info.budget);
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
        node: Number(info.channelId),
        actorId: loc.entityId,
      });
    }
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: 'sever_tie',
      amount: absorbed,
    });
  };

  return {
    open(session, info, openCtx) {
      openCtx.setOutLocus(encodeLocus(resolveOccultLocus(session.world, info.inLocus)));
      session.pushPulse({
        channelId: Number(info.channelId),
        runId: runIdOf(session, info.sourceTag),
        kind: 'out-open',
        measure: resolveMeasure(info.measureId),
        concept: 'sever_tie',
        amount: 0,
      });
    },
    pulse(session, info, outCtx) {
      settle(session, info, outCtx, 'pulse');
    },
    stream(session, info, outCtx) {
      settle(session, info, outCtx, 'stream');
    },
    close(session, info) {
      finishConceptClose(session, info, resolveMeasure(info.measureId), 'sever_tie');
    },
  };
}

/* ---- 4.7 Classical Sympathetic Conduit Walker Handlers (4) ---- */

interface ConduitWalkSpec {
  readonly isHostile: boolean;
  readonly preferRelicScope: boolean;
  readonly fixedMeasureName?: string;
}

function makeConduitWalkHandler(
  conceptName: WalkConceptName,
  tieKind: TieKind,
  mName: MeasureNameResolver,
  spec: ConduitWalkSpec,
): OutConceptHandler<OccultSession> {
  const resolveMeasure = (id: MeasureId): string => spec.fixedMeasureName ?? mName(id);
  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = resolveMeasure(info.measureId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
      const maxHops = Math.max(1, Math.floor(paramAt(info.params, 0, 4)));
      const hopDelay = clamp(paramAt(info.params, 1, 0.35), 0.05, 5.0);
      const cfg = session.runConfigs.get(info.sourceTag);
      const carriedEstimate = cfg ? cfg.totalBudget : session.defaultBudget;
      const preferredIds =
        spec.preferRelicScope && loc.scope === 'relic'
          ? new Set(resolveScopedTargets(session.world, loc, 'relic'))
          : undefined;
      const isWardRetaliation =
        loc.fromEntity !== undefined &&
        loc.fromEntity !== loc.entityId &&
        loc.targetEntityId === loc.entityId;
      const visited = new Set<string>([loc.entityId]);
      // Exclude the originating ritualist / ward wearer from remote hostile conduit walks
      // (such as ward-shatter retaliation) so backlash never strikes the ward wearer.
      if (spec.isHostile && loc.fromEntity && loc.fromEntity !== loc.entityId) {
        visited.add(loc.fromEntity);
      }
      const preview = session.world.stepConduit(loc.entityId, tieKind, visited, preferredIds);
      const originId = isWardRetaliation ? loc.entityId : (loc.fromEntity ?? loc.entityId);

      const st: ConduitWalkState = {
        vizId: session.allocVizId(),
        runId,
        channelId: info.channelId,
        conceptName,
        tieKind,
        measureName,
        originId,
        currentId: loc.entityId,
        fromId: originId,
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
    },
    pulse(_session, _info, outCtx) {
      if (outCtx) outCtx.consume(0);
    },
    stream(session, info, outCtx) {
      if (!outCtx) return;
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const st = session.walks.get(key);
      if (!st) {
        outCtx.close();
        return;
      }
      if (info.dTau <= 0) return;

      if (!st.stopped) {
        st.timer += info.dTau;
        while (!st.stopped && st.timer >= st.hopDelay) {
          st.timer -= st.hopDelay;
          const step = session.world.stepConduit(
            st.currentId,
            tieKind,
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

          // Hostile conduit arrivals check ward interception using carried run mass.
          if (spec.isHostile && target && session.world.wardOf(target) > 0) {
            const strike =
              info.budget > 0 ? info.budget : clamp(st.carriedEstimate * 0.3, 18, 220);
            const attackerId = st.originId !== arrived ? st.originId : st.currentId;
            const inter = session.world.interceptWard(arrived, st.measureName, strike, attackerId);
            if (inter.brokenWards.length > 0) {
              session.pollBrokenWards();
              session.emitRipple({
                ttl: 0.75,
                actorId: arrived,
                radius: 1.2,
                kind: 'contact',
                concept: conceptName,
                label: 'ward-shatter',
              });
              session.pushEvent({
                run: runId,
                type: 'ward-shatter',
                detail: `${conceptName} shattered ward on ${arrived}`,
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
                concept: conceptName,
                label: `ward-repel @ ${arrived}`,
              });
              session.pushEvent({
                run: runId,
                type: 'ward-intercept',
                detail: `${conceptName} repelled by ward on ${arrived}; backlash to ${st.originId}`,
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
            concept: conceptName,
            label: `${tieKind} -> ${arrived}`,
          });
          session.pushEvent({
            run: runId,
            type: 'carrier-contact',
            detail: `${conceptName} traversed ${prev} -> ${arrived} (${st.hopsDone}/${st.maxHops})`,
            node: Number(info.channelId),
            actorId: arrived,
          });

          if (st.hopsDone >= st.maxHops) {
            st.previewNextId = null;
            st.stopped = true;
          } else {
            const nextPreview = session.world.stepConduit(
              st.currentId,
              tieKind,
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
          concept: conceptName,
          label: st.repelledByWard
            ? `backlash @ ${st.originId}`
            : `reached ${st.reached.length}`,
        });
        session.pushEvent({
          run: runId,
          type: 'carrier-end',
          detail: `${conceptName} ended @ ${st.repelledByWard ? st.originId : st.currentId} (hops=${st.reached.length}/${st.maxHops}${st.repelledByWard ? ', ward-backlash' : ''})`,
          node: Number(info.channelId),
          actorId: st.repelledByWard ? st.originId : st.currentId,
        });
        outCtx.close();
      }
    },
    close(session, info) {
      const key = chKey(info.sourceTag, info.channelId);
      const w = session.walks.get(key);
      if (w) {
        session.world.activeThreads.delete(w.vizId);
        session.world.syncThreadArray();
        session.walks.delete(key);
      }
      finishConceptClose(session, info, resolveMeasure(info.measureId), conceptName);
    },
  };
}

/* ---- 4.8 Reversible Persistent Binding Handlers (5) ---- */

function registerOpenedBinding(
  session: OccultSession,
  key: string,
  runId: number,
  channelId: ChannelId,
  kind: BindingConceptName,
  measureName: string,
  strength: number,
  upkeep: number,
  handles: number[],
  entityIds: string[],
  anchorId: string,
  outLoc: OccultLocusData,
  openCtx: { setBandwidth(b: number): void; setOutLocus(b: Uint8Array): void },
  summonId?: string,
  extra?: { originId?: string; rite?: string },
): void {
  const primaryHandle = handles[0] ?? session.allocHandle();
  session.bindings.set(key, {
    handle: primaryHandle,
    handles,
    entityIds,
    vizId: session.allocVizId(),
    runId,
    channelId,
    kind,
    measureName,
    strength,
    anchorId,
    locus: outLoc,
    ...(extra?.originId !== undefined ? { originId: extra.originId } : {}),
    ...(extra?.rite !== undefined ? { rite: extra.rite } : {}),
    ...(summonId !== undefined ? { summonId } : {}),
  });
  openCtx.setBandwidth(upkeep);
  openCtx.setOutLocus(encodeLocus(outLoc));
  session.emitRipple({
    ttl: 0.75,
    actorId: summonId ?? anchorId,
    radius: 1.15,
    kind: kind === 'summon' ? 'spawn' : 'modulate',
    concept: kind,
    label:
      kind === 'summon'
        ? `summon:${summonId ?? anchorId}`
        : `${kind} (${strength.toFixed(1)})`,
  });
  session.pushEvent({
    run: runId,
    type: 'binding-open',
    detail: `${kind} opened (strength=${strength.toFixed(2)}, upkeep=${upkeep.toFixed(1)}/s) @ ${summonId ?? anchorId}`,
    node: Number(channelId),
    actorId: summonId ?? anchorId,
  });
  session.pushPulse({
    channelId: Number(channelId),
    runId,
    kind: 'out-open',
    measure: measureName,
    concept: kind,
    amount: 0,
  });
}

function streamBindingUpkeep(
  session: OccultSession,
  runId: number,
  channelId: ChannelId,
  measureId: MeasureId,
  measureName: string,
  kind: BindingConceptName,
  budget: number,
  outCtx: OutChannelContext,
): void {
  if (budget > 0) {
    session.recordConversionTraffic(measureId, budget, runId);
    outCtx.consume(budget);
    session.recordAbsorbed(measureName, budget, runId);
    session.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: 'stream',
      measure: measureName,
      concept: kind,
      amount: budget,
    });
  }
}

function recordBindingCloseEvent(
  session: OccultSession,
  info: OutChannelCloseInfo,
  b: ActiveBindingState,
): void {
  const runId = runIdOf(session, info.sourceTag);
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

function pickWardRetaliationTarget(world: OccultWorld, wearerId: string): string {
  const curseLinks = world
    .linksOf(wearerId, ['curse'])
    .filter((l) => l.entity.id !== wearerId)
    .sort((a, b) => b.weight - a.weight);
  if (curseLinks.length > 0) return curseLinks[0]!.entity.id;
  let worstId: string | null = null;
  let worstScore = -1;
  for (const e of world.entityList()) {
    if (e.id === wearerId) continue;
    const score = e.stats.hex + e.stats.corruption + e.stats.dread;
    if (score > worstScore) {
      worstScore = score;
      worstId = e.id;
    }
  }
  return worstId ?? wearerId;
}

function makeWardHandler(
  mName: MeasureNameResolver,
  fixedScope?: OccultScope,
): OutConceptHandler<OccultSession> {
  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = mName(info.measureId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
      const strength = clamp(paramAt(info.params, 0, 40), 1, 500);
      const upkeep = clamp(paramAt(info.params, 1, 10), 0.5, 200);
      const entityIds = resolveScopedTargets(session.world, loc, fixedScope);
      const handles: number[] = [];
      for (const eid of entityIds) {
        const h = session.allocHandle();
        session.world.setWard(h, eid, strength, measureName);
        handles.push(h);
      }
      registerOpenedBinding(
        session,
        key,
        runId,
        info.channelId,
        'ward',
        measureName,
        strength,
        upkeep,
        handles,
        entityIds,
        loc.entityId,
        loc,
        openCtx,
        undefined,
        {
          originId: loc.fromEntity ?? loc.entityId,
          ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
        },
      );
    },
    pulse(_session, _info, outCtx) {
      if (outCtx) outCtx.consume(0);
    },
    stream(session, info, outCtx) {
      if (!outCtx) return;
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const b = session.bindings.get(key);
      if (!b) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      session.pollBrokenWards();
      const aliveHandles: number[] = [];
      const aliveEntityIds: string[] = [];
      const brokenHandles: number[] = [];
      const brokenEntityIds: string[] = [];
      let recordedAttacker: string | undefined;

      for (let i = 0; i < b.handles.length; i++) {
        const h = b.handles[i]!;
        const eid = b.entityIds[i] ?? b.anchorId;
        const wasBroken = session.pendingBrokenWardChannels.delete(h);
        const att = session.pendingBrokenWardAttackers.get(h);
        if (att !== undefined) {
          session.pendingBrokenWardAttackers.delete(h);
          if (!recordedAttacker && att !== eid && att !== b.anchorId && session.world.entity(att)) {
            recordedAttacker = att;
          }
        }
        if (wasBroken) {
          brokenHandles.push(h);
          brokenEntityIds.push(eid);
          continue;
        }
        if (!session.world.wards.has(h) || !session.world.entity(eid)) {
          // Handle was externally cleared or its target entity (e.g. a summon) was banished.
          session.world.removeWard(h);
          continue;
        }
        aliveHandles.push(h);
        aliveEntityIds.push(eid);
      }

      b.handles = aliveHandles;
      b.entityIds = aliveEntityIds;

      if (brokenHandles.length > 0) {
        const brokenWearerId = brokenEntityIds[0] ?? b.anchorId;
        const safeAnchorId = session.world.entity(b.anchorId)
          ? b.anchorId
          : (b.originId && session.world.entity(b.originId)
              ? b.originId
              : (session.world.entityList()[0]?.id ?? b.anchorId));
        const retaliateId =
          recordedAttacker ?? pickWardRetaliationTarget(session.world, brokenWearerId);
        const retaliateLoc = makeOccultLocusData(retaliateId, {
          scope: 'entity',
          fromEntity: safeAnchorId,
          targetEntityId: retaliateId,
          ...(b.rite !== undefined ? { rite: b.rite } : {}),
        });
        outCtx.setOutLocus(encodeLocus(retaliateLoc));
        outCtx.consume(0);
        if (aliveHandles.length === 0) {
          outCtx.close();
          session.emitRipple({
            ttl: 0.8,
            actorId: retaliateId,
            radius: 1.25,
            kind: 'rest',
            concept: 'ward',
            label: `ward-broken -> ${retaliateId}`,
          });
          session.pushEvent({
            run: runId,
            type: 'ward-break',
            detail: `ward on ${brokenWearerId} shattered; unsealing remaining essence to REST -> ${retaliateId}`,
            node: Number(info.channelId),
            actorId: retaliateId,
          });
        } else {
          // Keep intact sibling sanctum/bloodline wards alive while venting this tick's shatter echo.
          session.emitRipple({
            ttl: 0.75,
            actorId: brokenWearerId,
            radius: 1.15,
            kind: 'rest',
            concept: 'ward',
            label: `ward-shatter (${aliveHandles.length} hold)`,
          });
          session.pushEvent({
            run: runId,
            type: 'ward-break',
            detail: `ward on ${brokenWearerId} shattered (${aliveHandles.length} sibling ward(s) hold); venting shatter echo -> ${retaliateId}`,
            node: Number(info.channelId),
            actorId: brokenWearerId,
          });
        }
        return;
      }

      if (aliveHandles.length === 0) {
        const fallbackId = session.world.entity(b.anchorId)
          ? b.anchorId
          : (b.originId && session.world.entity(b.originId)
              ? b.originId
              : (session.world.entityList()[0]?.id ?? 'altar'));
        const closeLoc = makeOccultLocusData(fallbackId, {
          scope: 'entity',
          fromEntity: fallbackId,
          ...(b.rite !== undefined ? { rite: b.rite } : {}),
        });
        outCtx.setOutLocus(encodeLocus(closeLoc));
        outCtx.consume(0);
        outCtx.close();
        return;
      }

      outCtx.setOutLocus(encodeLocus(b.locus));
      streamBindingUpkeep(
        session,
        runId,
        info.channelId,
        info.measureId,
        mName(info.measureId),
        'ward',
        info.budget,
        outCtx,
      );
    },
    close(session, info) {
      const key = chKey(info.sourceTag, info.channelId);
      const b = session.bindings.get(key);
      if (b) {
        for (const h of b.handles) {
          session.world.removeWard(h);
          session.pendingBrokenWardChannels.delete(h);
          session.pendingBrokenWardAttackers.delete(h);
        }
        session.bindings.delete(key);
        recordBindingCloseEvent(session, info, b);
      }
      finishConceptClose(session, info, mName(info.measureId), 'ward');
    },
  };
}

function makeVeilHandler(
  mName: MeasureNameResolver,
  fixedScope?: OccultScope,
): OutConceptHandler<OccultSession> {
  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = mName(info.measureId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
      const strength = clamp(paramAt(info.params, 0, 25), 1, 200);
      const upkeep = clamp(paramAt(info.params, 1, 8), 0.5, 200);
      const entityIds = resolveScopedTargets(session.world, loc, fixedScope);
      const handles: number[] = [];
      for (const eid of entityIds) {
        const h = session.allocHandle();
        session.world.setVeil(h, eid, strength);
        handles.push(h);
      }
      registerOpenedBinding(
        session,
        key,
        runId,
        info.channelId,
        'veil',
        measureName,
        strength,
        upkeep,
        handles,
        entityIds,
        loc.entityId,
        loc,
        openCtx,
        undefined,
        {
          originId: loc.fromEntity ?? loc.entityId,
          ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
        },
      );
    },
    pulse(_session, _info, outCtx) {
      if (outCtx) outCtx.consume(0);
    },
    stream(session, info, outCtx) {
      if (!outCtx) return;
      const runId = runIdOf(session, info.sourceTag);
      const b = session.bindings.get(chKey(info.sourceTag, info.channelId));
      if (!b) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      const aliveHandles: number[] = [];
      const aliveEntityIds: string[] = [];
      for (let i = 0; i < b.handles.length; i++) {
        const h = b.handles[i]!;
        const eid = b.entityIds[i] ?? b.anchorId;
        if (!session.world.veils.has(h) || !session.world.entity(eid)) {
          session.world.removeVeil(h);
          continue;
        }
        aliveHandles.push(h);
        aliveEntityIds.push(eid);
      }
      b.handles = aliveHandles;
      b.entityIds = aliveEntityIds;
      if (aliveHandles.length === 0) {
        const fallbackId = session.world.entity(b.anchorId)
          ? b.anchorId
          : (b.originId && session.world.entity(b.originId)
              ? b.originId
              : (session.world.entityList()[0]?.id ?? 'altar'));
        const closeLoc = makeOccultLocusData(fallbackId, {
          scope: 'entity',
          fromEntity: fallbackId,
          ...(b.rite !== undefined ? { rite: b.rite } : {}),
        });
        outCtx.setOutLocus(encodeLocus(closeLoc));
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      streamBindingUpkeep(
        session,
        runId,
        info.channelId,
        info.measureId,
        mName(info.measureId),
        'veil',
        info.budget,
        outCtx,
      );
    },
    close(session, info) {
      const key = chKey(info.sourceTag, info.channelId);
      const b = session.bindings.get(key);
      if (b) {
        for (const h of b.handles) {
          session.world.removeVeil(h);
        }
        session.bindings.delete(key);
        recordBindingCloseEvent(session, info, b);
      }
      finishConceptClose(session, info, mName(info.measureId), 'veil');
    },
  };
}

function makeSummonHandler(
  mName: MeasureNameResolver,
  fixedMeasureName?: string,
): OutConceptHandler<OccultSession> {
  const resolveMeasure = (id: MeasureId): string => fixedMeasureName ?? mName(id);
  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = resolveMeasure(info.measureId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
      const h = session.allocHandle();
      const strength = clamp(paramAt(info.params, 0, 30), 1, 200);
      const upkeep = clamp(paramAt(info.params, 1, 12), 0.5, 200);
      const anchor = session.world.entity(loc.entityId);
      const spawned = session.world.spawnSummon(h, loc.entityId, measureName, strength);
      const summonId = spawned ? spawned.id : loc.entityId;
      // Radiate the summon's FLOW aura across the sanctum rather than self-saturating only the summon.
      const outLoc = makeOccultLocusData(summonId, {
        scope: 'sanctum',
        ...(anchor?.sanctumId !== undefined ? { groupId: anchor.sanctumId } : {}),
        fromEntity: loc.fromEntity ?? loc.entityId,
        targetEntityId: loc.entityId,
        ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
      });
      registerOpenedBinding(
        session,
        key,
        runId,
        info.channelId,
        'summon',
        measureName,
        strength,
        upkeep,
        [h],
        [summonId],
        loc.entityId,
        outLoc,
        openCtx,
        summonId,
        {
          originId: loc.fromEntity ?? loc.entityId,
          ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
        },
      );
    },
    pulse(_session, _info, outCtx) {
      if (outCtx) outCtx.consume(0);
    },
    stream(session, info, outCtx) {
      if (!outCtx) return;
      const runId = runIdOf(session, info.sourceTag);
      const b = session.bindings.get(chKey(info.sourceTag, info.channelId));
      if (!b) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      if (info.dTau > 0) {
        b.elapsed = (b.elapsed ?? 0) + info.dTau;
      }
      const summonEnt = b.summonId ? session.world.entity(b.summonId) : undefined;
      const expired = !summonEnt || summonEnt.stats.vitality <= 1;
      if (expired) {
        const anchor = session.world.entity(b.anchorId);
        const banishLoc = makeOccultLocusData(b.anchorId, {
          scope: 'sanctum',
          ...(anchor?.sanctumId !== undefined ? { groupId: anchor.sanctumId } : {}),
          fromEntity: b.originId ?? b.anchorId,
          ...(b.rite !== undefined ? { rite: b.rite } : {}),
        });
        outCtx.setOutLocus(encodeLocus(banishLoc));
        outCtx.consume(0);
        outCtx.close();
        session.emitRipple({
          ttl: 0.75,
          actorId: b.anchorId,
          radius: 1.2,
          kind: 'rest',
          concept: 'summon',
          label: 'banished -> REST',
        });
        session.pushEvent({
          run: runId,
          type: 'summon-banish',
          detail: `summon ${b.summonId ?? b.anchorId} binding expired (${(b.elapsed ?? 0).toFixed(2)}s); unsealing residual to REST`,
          node: Number(info.channelId),
          actorId: b.anchorId,
        });
        return;
      }
      streamBindingUpkeep(
        session,
        runId,
        info.channelId,
        info.measureId,
        resolveMeasure(info.measureId),
        'summon',
        info.budget,
        outCtx,
      );
    },
    close(session, info) {
      const key = chKey(info.sourceTag, info.channelId);
      const b = session.bindings.get(key);
      if (b) {
        session.world.banishSummon(b.handle);
        session.bindings.delete(key);
        recordBindingCloseEvent(session, info, b);
      }
      finishConceptClose(session, info, resolveMeasure(info.measureId), 'summon');
    },
  };
}

function makeBindVowHandler(
  mName: MeasureNameResolver,
  tieKind: TieKind,
  fixedScope?: OccultScope,
  fixedMeasureName?: string,
): OutConceptHandler<OccultSession> {
  const resolveMeasure = (id: MeasureId): string => fixedMeasureName ?? mName(id);
  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = resolveMeasure(info.measureId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
      const h = session.allocHandle();
      const strength = clamp(paramAt(info.params, 0, 0.5), 0.1, 1.0);
      const upkeep = clamp(paramAt(info.params, 1, 8), 0.5, 200);
      const { fromId, toId } = resolvePairEndpoints(session.world, loc, fixedScope);
      const weight = clamp(0.4 + strength * 0.55, 0.2, 0.98);
      session.world.bindVow(h, fromId, toId, weight, tieKind);
      const outLoc = makeOccultLocusData(fromId, {
        scope: 'pair',
        targetEntityId: toId,
        fromEntity: fromId,
        ...(loc.rite !== undefined ? { rite: loc.rite } : {}),
      });
      registerOpenedBinding(
        session,
        key,
        runId,
        info.channelId,
        'bind_vow',
        measureName,
        strength,
        upkeep,
        [h],
        [fromId, toId],
        loc.entityId,
        outLoc,
        openCtx,
      );
    },
    pulse(_session, _info, outCtx) {
      if (outCtx) outCtx.consume(0);
    },
    stream(session, info, outCtx) {
      if (!outCtx) return;
      const runId = runIdOf(session, info.sourceTag);
      const b = session.bindings.get(chKey(info.sourceTag, info.channelId));
      if (!b) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      streamBindingUpkeep(
        session,
        runId,
        info.channelId,
        info.measureId,
        resolveMeasure(info.measureId),
        'bind_vow',
        info.budget,
        outCtx,
      );
    },
    close(session, info) {
      const key = chKey(info.sourceTag, info.channelId);
      const b = session.bindings.get(key);
      if (b) {
        session.world.unbindVow(b.handle);
        session.bindings.delete(key);
        recordBindingCloseEvent(session, info, b);
      }
      finishConceptClose(session, info, resolveMeasure(info.measureId), 'bind_vow');
    },
  };
}

function makeConsecrateHandler(
  mName: MeasureNameResolver,
  fixedScope?: OccultScope,
): OutConceptHandler<OccultSession> {
  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = mName(info.measureId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
      const h = session.allocHandle();
      const rawStr = paramAt(info.params, 0, 1.5);
      const strength = clamp(rawStr < 1 ? 1 + rawStr : rawStr, 1.05, 4.0);
      const upkeep = clamp(paramAt(info.params, 1, 8), 0.5, 200);
      const entityIds = resolveScopedTargets(session.world, loc, fixedScope);
      session.world.setConsecration(h, entityIds, measureName, strength);
      registerOpenedBinding(
        session,
        key,
        runId,
        info.channelId,
        'consecrate',
        measureName,
        strength,
        upkeep,
        [h],
        entityIds,
        loc.entityId,
        loc,
        openCtx,
      );
    },
    pulse(_session, _info, outCtx) {
      if (outCtx) outCtx.consume(0);
    },
    stream(session, info, outCtx) {
      if (!outCtx) return;
      const runId = runIdOf(session, info.sourceTag);
      const b = session.bindings.get(chKey(info.sourceTag, info.channelId));
      if (!b) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      streamBindingUpkeep(
        session,
        runId,
        info.channelId,
        info.measureId,
        mName(info.measureId),
        'consecrate',
        info.budget,
        outCtx,
      );
    },
    close(session, info) {
      const key = chKey(info.sourceTag, info.channelId);
      const b = session.bindings.get(key);
      if (b) {
        session.world.removeConsecration(b.handle);
        session.bindings.delete(key);
        recordBindingCloseEvent(session, info, b);
      }
      finishConceptClose(session, info, mName(info.measureId), 'consecrate');
    },
  };
}

/* ---- 4.9 Veil-Respecting Divination Sensor Handlers (3) ---- */

function makeDivinationHandler(
  divKind: DivinationConceptName,
  timeoutIdx: number,
  attachOriginTarget: boolean,
  evaluate: (
    world: OccultWorld,
    measureName: string,
    params: readonly number[],
    loc: OccultLocusData,
  ) => OccultDivinationEval,
  resolveMeasure: MeasureNameResolver,
): OutConceptHandler<OccultSession> {
  const settleInstant = (
    session: OccultSession,
    info: {
      readonly sourceTag: bigint;
      readonly channelId: ChannelId;
      readonly measureId: MeasureId;
      readonly params: readonly number[];
      readonly budget: number;
      readonly inLocus: Uint8Array;
    },
    outCtx: OutChannelContext,
    pulseKind: 'pulse' | 'stream',
  ): void => {
    const runId = runIdOf(session, info.sourceTag);
    const measureName = resolveMeasure(info.measureId);
    const loc = resolveOccultLocus(session.world, info.inLocus);
    const evalRes = evaluate(session.world, measureName, info.params, loc);
    outCtx.consume(0);
    if (evalRes.matched) {
      emitOccultDivinationMatches(
        attachOriginTarget,
        loc,
        evalRes.matchedIds,
        evalRes.hitEntityId,
        outCtx,
      );
      session.emitRipple({
        ttl: 0.65,
        actorId: evalRes.hitEntityId,
        radius: 1.05,
        kind: 'fire',
        concept: divKind,
        label: evalRes.label,
      });
    } else if (evalRes.masked) {
      session.world.logEvent(loc.entityId, 'VEIL MASKED!', '#818cf8', 2.4);
    }
    session.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: pulseKind,
      measure: measureName,
      concept: divKind,
      amount: info.budget,
    });
  };

  return {
    open(session, info, openCtx) {
      const runId = runIdOf(session, info.sourceTag);
      const key = chKey(info.sourceTag, info.channelId);
      const measureName = resolveMeasure(info.measureId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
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
    },
    pulse(session, info, outCtx) {
      if (!outCtx) return;
      settleInstant(session, info, outCtx, 'pulse');
    },
    stream(session, info, outCtx) {
      if (!outCtx) return;
      const key = chKey(info.sourceTag, info.channelId);
      const div = session.divinations.get(key);
      if (!div) {
        settleInstant(session, info, outCtx, 'stream');
        return;
      }
      const measureName = resolveMeasure(info.measureId);
      const loc = resolveOccultLocus(session.world, info.inLocus);
      div.anchorId = loc.entityId;
      const evalRes = evaluate(session.world, measureName, info.params, loc);
      if (evalRes.matched) {
        outCtx.consume(0);
        emitOccultDivinationMatches(
          attachOriginTarget,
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
          concept: divKind,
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
            concept: divKind,
            label: 'timeout',
          });
        }
      }
    },
    close(session, info) {
      session.divinations.delete(chKey(info.sourceTag, info.channelId));
      finishConceptClose(session, info, resolveMeasure(info.measureId), divKind);
    },
  };
}

function makeDivineEntityHandler(
  mName: MeasureNameResolver,
  fixedScope?: OccultScope,
): OutConceptHandler<OccultSession> {
  return makeDivinationHandler(
    'divine_entity',
    1,
    false,
    (world, _measureName, params, loc) => evaluateDivineEntity(world, params, loc, fixedScope),
    mName,
  );
}

function makeDivineMeasureHandler(
  mName: MeasureNameResolver,
  fixedMeasure?: OccultMeasureName,
): OutConceptHandler<OccultSession> {
  if (fixedMeasure !== undefined) {
    return makeDivinationHandler(
      'divine_measure',
      1,
      false,
      (world, _measureName, params, loc) => evaluateDivineMeasure(world, fixedMeasure, params, loc),
      () => fixedMeasure,
    );
  }
  return makeDivinationHandler(
    'divine_measure',
    1,
    false,
    (world, measureName, params, loc) => {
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
      return evaluateDivineMeasure(world, measureName, params, loc);
    },
    mName,
  );
}

function makeDivineTieHandler(mName: MeasureNameResolver): OutConceptHandler<OccultSession> {
  return makeDivinationHandler(
    'divine_tie',
    0,
    true,
    (world, measureName, _params, loc) => evaluateDivineTie(world, loc, measureName),
    mName,
  );
}

/* ---- 4.10 Homogeneous Per-Scope & Heterogeneous 0D Locus Mergers ---- */

const MERGE_TIE_EPS = 1e-14;

function compareString(a: string, b: string): number {
  return a === b ? 0 : a < b ? -1 : 1;
}

function compareOptionalString(a: string | undefined, b: string | undefined): number {
  if (a === b) return 0;
  if (a === undefined) return 1;
  if (b === undefined) return -1;
  return a < b ? -1 : 1;
}

function pushWeightedBucket<K>(map: Map<K, number[]>, key: K, weight: number): void {
  let arr = map.get(key);
  if (!arr) {
    arr = [];
    map.set(key, arr);
  }
  arr.push(weight);
}

/**
 * Strictly transitive, permutation-symmetric fixed-maximum selector.
 * Pass 1 finds the exact maximum score across all candidates; Pass 2 keeps every
 * candidate within a single fixed tolerance relative to `maxScore` and selects the
 * unique minimum under the strict total order `compareKey`.
 */
function selectMaxScoredKey<K>(
  candidates: readonly (readonly [K, number])[],
  compareKey: (a: K, b: K) => number,
): K | undefined {
  if (candidates.length === 0) return undefined;
  let maxScore = -Infinity;
  for (let i = 0; i < candidates.length; i++) {
    const score = candidates[i]![1];
    if (score > maxScore) maxScore = score;
  }
  const threshold = maxScore - MERGE_TIE_EPS * Math.max(1, Math.abs(maxScore));
  let winner: K | undefined;
  let hasWinner = false;
  for (let i = 0; i < candidates.length; i++) {
    const [key, score] = candidates[i]!;
    if (score < threshold) continue;
    if (!hasWinner || compareKey(key, winner as K) < 0) {
      winner = key;
      hasWinner = true;
    }
  }
  return winner;
}

function selectWeightedBucket<K>(
  buckets: ReadonlyMap<K, number[]>,
  compareKey: (a: K, b: K) => number,
  excludeKey?: K,
): K | undefined {
  const scored: Array<readonly [K, number]> = [];
  for (const [key, weights] of buckets) {
    if (excludeKey !== undefined && key === excludeKey) continue;
    scored.push([key, compSumExact(weights)]);
  }
  return selectMaxScoredKey(scored, compareKey);
}

/**
 * Pure 0D, 0-homogeneous, strictly transitive, permutation-symmetric occult locus merger.
 * Aggregates normalized weights across all entries (including single-anchor merges) for
 * `entityId`, `scope`, `fromEntity`, `groupId`, `targetEntityId`, and `rite`, selecting
 * winners by exact fixed-maximum comparison with complete deterministic lexicographic
 * tie-breaking. When `homogeneousScope` is supplied (via `setMergeLociForLocus`), preserves
 * that exact homogeneous `OccultScope`; when omitted (global `setMergeLoci` fallback),
 * resolves the winning scope by aggregated weight.
 */
function mergeOccultLoci(
  session: OccultSession,
  entries: readonly LocusMergeEntry[],
  sink: LocusSink,
  homogeneousScope?: OccultScope,
): boolean {
  const validEntries: Array<{ readonly loc: OccultLocusData; readonly rawWeight: number }> = [];
  let maxWeight = 0;

  for (const entry of entries) {
    if (!Number.isFinite(entry.weight) || !(entry.weight > 0)) continue;
    const loc = decodeLocus(entry.locus);
    if (isOccultLocus(loc) && session.world.entity(loc.entityId)) {
      validEntries.push({ loc, rawWeight: entry.weight });
      if (entry.weight > maxWeight) {
        maxWeight = entry.weight;
      }
    }
  }

  if (validEntries.length === 0) {
    const fallback = session.world.entityList()[0]?.id ?? 'altar';
    sink.write(encodeLocus(makeOccultLocusData(fallback, { scope: homogeneousScope ?? 'entity' })));
    return true;
  }

  const weightsByEntity = new Map<string, number[]>();
  const weightsByScope = new Map<OccultScope, number[]>();
  const weightsByFrom = new Map<string | undefined, number[]>();
  const weightsByRite = new Map<string | undefined, number[]>();

  for (const { loc, rawWeight } of validEntries) {
    const w = maxWeight > 0 ? rawWeight / maxWeight : 1;
    pushWeightedBucket(weightsByEntity, loc.entityId, w);
    pushWeightedBucket(weightsByScope, loc.scope, w);
    pushWeightedBucket(weightsByFrom, loc.fromEntity, w);
    pushWeightedBucket(weightsByRite, loc.rite, w);
  }

  const uniqueIds = [...weightsByEntity.keys()].sort();
  let chosen: string;
  if (uniqueIds.length === 1) {
    chosen = uniqueIds[0]!;
  } else {
    // Prefer a common resonant / altar anchor shared by all converging sympathetic loci.
    const sets = uniqueIds.map(
      (id) => new Set([id, ...session.world.linksOf(id).map((l) => l.entity.id)]),
    );
    const commonCandidates = [...sets[0]!].filter((cand) => sets.every((s) => s.has(cand)));
    const commonScored: Array<readonly [string, number]> = commonCandidates.map((cand) => {
      const ent = session.world.entity(cand);
      const score = (ent?.resonance ?? 0) + (ent?.kind === 'altar' ? 50 : 0);
      return [cand, score] as const;
    });
    const bestCommon = selectMaxScoredKey(commonScored, compareString);
    chosen =
      bestCommon ??
      selectWeightedBucket(weightsByEntity, compareString) ??
      uniqueIds[0]!;
  }

  const resolvedScope: OccultScope =
    homogeneousScope ??
    selectWeightedBucket(weightsByScope, compareString) ??
    'entity';

  // Aggregate scope-bound metadata identically for single-anchor and multi-anchor merges
  // so repeated entries sum their weights additively (`[A:4, B:3, B:3] === [A:4, B:6]`).
  const scopeGroupWeights = new Map<string | undefined, number[]>();
  const scopeTargetWeights = new Map<string | undefined, number[]>();
  const scopeDefinedTargetWeights = new Map<string, number[]>();
  for (const { loc, rawWeight } of validEntries) {
    if (homogeneousScope === undefined && loc.scope !== resolvedScope) continue;
    const w = maxWeight > 0 ? rawWeight / maxWeight : 1;
    pushWeightedBucket(scopeGroupWeights, loc.groupId, w);
    pushWeightedBucket(scopeTargetWeights, loc.targetEntityId, w);
    if (loc.targetEntityId !== undefined) {
      pushWeightedBucket(scopeDefinedTargetWeights, loc.targetEntityId, w);
    }
  }

  const resolvedFromEntity = selectWeightedBucket(weightsByFrom, compareOptionalString);
  const resolvedRite = selectWeightedBucket(weightsByRite, compareOptionalString);
  const resolvedGroupId = selectWeightedBucket(scopeGroupWeights, compareOptionalString);
  const resolvedTargetEntityId =
    resolvedScope === 'pair'
      ? (selectWeightedBucket(scopeDefinedTargetWeights, compareString, chosen) ??
          selectWeightedBucket(scopeTargetWeights, compareOptionalString))
      : selectWeightedBucket(scopeTargetWeights, compareOptionalString);

  const merged = makeOccultLocusData(chosen, {
    scope: resolvedScope,
    ...(resolvedFromEntity !== undefined ? { fromEntity: resolvedFromEntity } : {}),
    ...(resolvedGroupId !== undefined ? { groupId: resolvedGroupId } : {}),
    ...(resolvedTargetEntityId !== undefined ? { targetEntityId: resolvedTargetEntityId } : {}),
    ...(resolvedRite !== undefined ? { rite: resolvedRite } : {}),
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
      detail: `0D occult merge [${uniqueIds.join(', ')}] -> ${chosen}`,
      actorId: chosen,
    });
  }
  return true;
}

function makeHomogeneousOccultMerger(scope: OccultScope): MergeLociFn<OccultSession> {
  return (session, entries, sink) => mergeOccultLoci(session, entries, sink, scope);
}

const OCCULT_SCOPE_TAG_PAIRS: readonly (readonly [OccultLocusTag, OccultScope])[] = [
  [OCCULT_LOCUS_TAG.ENTITY, 'entity'],
  [OCCULT_LOCUS_TAG.BLOODLINE, 'bloodline'],
  [OCCULT_LOCUS_TAG.COVENANT, 'covenant'],
  [OCCULT_LOCUS_TAG.SANCTUM, 'sanctum'],
  [OCCULT_LOCUS_TAG.RELIC, 'relic'],
  [OCCULT_LOCUS_TAG.PAIR, 'pair'],
];

const MARK_TRUE_NAME_MEASURES: readonly OccultMeasureName[] = [
  'spirit',
  'blood',
  'memory',
  'omen',
  'aether',
];

const SEVER_TIE_MEASURE_KINDS: readonly (readonly [OccultMeasureName, TieKind])[] = [
  ['faith', 'curse'],
  ['spirit', 'curse'],
  ['hex', 'curse'],
  ['aether', 'resonance'],
  ['blood', 'bloodline'],
];

const SUMMON_MEASURES: readonly OccultMeasureName[] = [
  'spirit',
  'blood',
  'vitality',
  'dread',
  'faith',
  'aether',
];

const BIND_VOW_MEASURE_TIES: readonly (readonly [OccultMeasureName, TieKind])[] = [
  ['blood', 'bloodline'],
  ['hex', 'curse'],
  ['vow', 'covenant'],
  ['faith', 'covenant'],
  ['spirit', 'covenant'],
];

/* ========================================================================= */
/* 5. Stateless Immutable OGMR Specialized Occult Adapter                    */
/* ========================================================================= */

/**
 * Builds ONE stateless immutable `Adapter<OccultSession>` using OGMR Native
 * Adapter Specialization across all 25 `ogmr.occult.v1` concepts and all 12 native
 * occult measures over pure 0D `OccultLocusData`, with zero global IN/OUT fallbacks.
 */
export function createOccultAdapter(
  ctx: Context,
  lexicon: CompiledLexicon,
): Adapter<OccultSession> {
  const mName: MeasureNameResolver = (id) => lexicon.measureNames.get(id) ?? `m#${id}`;

  using ab = new AdapterBuilder<OccultSession>(ctx);

  // ---- 1. Strict Specialization Flags, Unhandled Policy & Strict Codec-Validated Classifier ----
  ab.setStrictFlags(
    AdapterStrictFlags.IN |
      AdapterStrictFlags.OUT_CONCEPT |
      AdapterStrictFlags.OUT_NONE |
      AdapterStrictFlags.LOCUS_TOTAL,
  );
  ab.setUnhandledLocusPolicy(UnhandledLocusPolicy.REST);
  ab.setClassifyLocus((_session, bytes) => classifyOccultLocus(bytes));

  // ---- 2. Per-Measure IN & OUT(NONE) Handlers (closing directly over measureName) ----
  const measureIdByName = new Map<string, MeasureId>();
  for (const [measureId, measureName] of lexicon.measureNames) {
    if (measureName === '__proto__' || measureName in Object.prototype) {
      throw new Error(`createOccultAdapter: unsupported prototype-key measure "${measureName}"`);
    }
    measureIdByName.set(measureName, measureId);
    ab.setInHandler(LOCUS_TAG_ANY, measureId, makeOccultInHandler(measureName));
    ab.setOutHandler(
      LOCUS_TAG_ANY,
      measureId,
      CONCEPT_ID_NONE,
      makeOccultOutNoneHandler(measureName),
    );
  }

  // ---- 3. Modular Per-Concept OUT(concept) Handlers + Scope/Measure Specializations ----
  const registerHostileWalk = (
    conceptId: ConceptId,
    conceptName: WalkConceptName,
    tieKind: TieKind,
  ): void => {
    ab.setOutHandler(
      LOCUS_TAG_ANY,
      MEASURE_ID_NONE,
      conceptId,
      makeConduitWalkHandler(conceptName, tieKind, mName, {
        isHostile: false,
        preferRelicScope: false,
      }),
    );
    for (const hostileMeasure of HOSTILE_OCCULT_MEASURES) {
      const mId = measureIdByName.get(hostileMeasure);
      if (mId === undefined) continue;
      ab.setOutHandler(
        LOCUS_TAG_ANY,
        mId,
        conceptId,
        makeConduitWalkHandler(conceptName, tieKind, mName, {
          isHostile: true,
          preferRelicScope: false,
          fixedMeasureName: hostileMeasure,
        }),
      );
    }
  };

  // Null-prototype-free Map guarantees Object.prototype keys (e.g. `constructor`, `toString`)
  // never collide with registered concept names.
  const conceptRegistrars = new Map<string, (conceptId: ConceptId) => void>([
    // Core Timing & Echo (3)
    [
      'hold',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeHoldHandler(mName));
      },
    ],
    [
      'pulse_repeat',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makePulseRepeatHandler(mName));
      },
    ],
    [
      'split_echo',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeSplitEchoHandler(mName));
      },
    ],

    // 0D Locus Scopers (5)
    [
      'scope_sanctum',
      (conceptId) => {
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeScoperHandler('scope_sanctum', scopeToSanctum, mName),
        );
      },
    ],
    [
      'scope_bloodline',
      (conceptId) => {
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeScoperHandler('scope_bloodline', scopeToBloodline, mName),
        );
      },
    ],
    [
      'scope_covenant',
      (conceptId) => {
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeScoperHandler('scope_covenant', scopeToCovenant, mName),
        );
      },
    ],
    [
      'scope_relic',
      (conceptId) => {
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeScoperHandler('scope_relic', scopeToRelic, mName),
        );
      },
    ],
    [
      'bind_ritualist',
      (conceptId) => {
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeScoperHandler('bind_ritualist', scopeToRitualist, mName),
        );
      },
    ],

    // Direct Ritual Actions (5)
    [
      'channel',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeChannelHandler(mName));
        for (const [tag, scope] of OCCULT_SCOPE_TAG_PAIRS) {
          ab.setOutHandler(tag, MEASURE_ID_NONE, conceptId, makeChannelHandler(mName, scope));
        }
      },
    ],
    [
      'purge',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makePurgeHandler(mName));
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.ENTITY,
          MEASURE_ID_NONE,
          conceptId,
          makePurgeHandler(mName, 'entity'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.BLOODLINE,
          MEASURE_ID_NONE,
          conceptId,
          makePurgeHandler(mName, 'bloodline'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.SANCTUM,
          MEASURE_ID_NONE,
          conceptId,
          makePurgeHandler(mName, 'sanctum'),
        );
      },
    ],
    [
      'mark_true_name',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeMarkTrueNameHandler(mName));
        for (const measureName of MARK_TRUE_NAME_MEASURES) {
          const mId = measureIdByName.get(measureName);
          if (mId === undefined) continue;
          ab.setOutHandler(
            LOCUS_TAG_ANY,
            mId,
            conceptId,
            makeMarkTrueNameHandler(mName, measureName),
          );
        }
      },
    ],
    [
      'transfuse',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeTransfuseHandler(mName));
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.PAIR,
          MEASURE_ID_NONE,
          conceptId,
          makeTransfuseHandler(mName, 'pair'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.BLOODLINE,
          MEASURE_ID_NONE,
          conceptId,
          makeTransfuseHandler(mName, 'bloodline'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.COVENANT,
          MEASURE_ID_NONE,
          conceptId,
          makeTransfuseHandler(mName, 'covenant'),
        );
      },
    ],
    [
      'sever_tie',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeSeverTieHandler(mName));
        for (const [measureName, tieKind] of SEVER_TIE_MEASURE_KINDS) {
          const mId = measureIdByName.get(measureName);
          if (mId === undefined) continue;
          ab.setOutHandler(
            LOCUS_TAG_ANY,
            mId,
            conceptId,
            makeSeverTieHandler(mName, measureName, tieKind),
          );
        }
      },
    ],

    // Classical Sympathetic Conduit Walkers (4)
    [
      'walk_bloodline',
      (conceptId) => {
        registerHostileWalk(conceptId, 'walk_bloodline', 'bloodline');
      },
    ],
    [
      'walk_covenant',
      (conceptId) => {
        registerHostileWalk(conceptId, 'walk_covenant', 'covenant');
      },
    ],
    [
      'walk_resonance',
      (conceptId) => {
        // Full 4-tier total-order specialization lattice: (RELIC, m, c) > (RELIC, 0, c) > (0, m, c) > (0, 0, c).
        registerHostileWalk(conceptId, 'walk_resonance', 'resonance');
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.RELIC,
          MEASURE_ID_NONE,
          conceptId,
          makeConduitWalkHandler('walk_resonance', 'resonance', mName, {
            isHostile: false,
            preferRelicScope: true,
          }),
        );
        for (const hostileMeasure of HOSTILE_OCCULT_MEASURES) {
          const mId = measureIdByName.get(hostileMeasure);
          if (mId === undefined) continue;
          ab.setOutHandler(
            OCCULT_LOCUS_TAG.RELIC,
            mId,
            conceptId,
            makeConduitWalkHandler('walk_resonance', 'resonance', mName, {
              isHostile: true,
              preferRelicScope: true,
              fixedMeasureName: hostileMeasure,
            }),
          );
        }
      },
    ],
    [
      'walk_curse',
      (conceptId) => {
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeConduitWalkHandler('walk_curse', 'curse', mName, {
            isHostile: true,
            preferRelicScope: false,
          }),
        );
      },
    ],

    // Reversible Persistent Bindings (5)
    [
      'ward',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeWardHandler(mName));
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.ENTITY,
          MEASURE_ID_NONE,
          conceptId,
          makeWardHandler(mName, 'entity'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.BLOODLINE,
          MEASURE_ID_NONE,
          conceptId,
          makeWardHandler(mName, 'bloodline'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.COVENANT,
          MEASURE_ID_NONE,
          conceptId,
          makeWardHandler(mName, 'covenant'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.SANCTUM,
          MEASURE_ID_NONE,
          conceptId,
          makeWardHandler(mName, 'sanctum'),
        );
      },
    ],
    [
      'veil',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeVeilHandler(mName));
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.ENTITY,
          MEASURE_ID_NONE,
          conceptId,
          makeVeilHandler(mName, 'entity'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.SANCTUM,
          MEASURE_ID_NONE,
          conceptId,
          makeVeilHandler(mName, 'sanctum'),
        );
      },
    ],
    [
      'summon',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeSummonHandler(mName));
        for (const measureName of SUMMON_MEASURES) {
          const mId = measureIdByName.get(measureName);
          if (mId === undefined) continue;
          ab.setOutHandler(LOCUS_TAG_ANY, mId, conceptId, makeSummonHandler(mName, measureName));
        }
      },
    ],
    [
      'bind_vow',
      (conceptId) => {
        // Full 4-tier total-order specialization lattice: (PAIR, m, c) > (PAIR, 0, c) > (0, m, c) > (0, 0, c).
        ab.setOutHandler(
          LOCUS_TAG_ANY,
          MEASURE_ID_NONE,
          conceptId,
          makeBindVowHandler(mName, 'covenant'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.PAIR,
          MEASURE_ID_NONE,
          conceptId,
          makeBindVowHandler(mName, 'covenant', 'pair'),
        );
        for (const [measureName, tieKind] of BIND_VOW_MEASURE_TIES) {
          const mId = measureIdByName.get(measureName);
          if (mId === undefined) continue;
          ab.setOutHandler(
            LOCUS_TAG_ANY,
            mId,
            conceptId,
            makeBindVowHandler(mName, tieKind, undefined, measureName),
          );
          ab.setOutHandler(
            OCCULT_LOCUS_TAG.PAIR,
            mId,
            conceptId,
            makeBindVowHandler(mName, tieKind, 'pair', measureName),
          );
        }
      },
    ],
    [
      'consecrate',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeConsecrateHandler(mName));
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.SANCTUM,
          MEASURE_ID_NONE,
          conceptId,
          makeConsecrateHandler(mName, 'sanctum'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.COVENANT,
          MEASURE_ID_NONE,
          conceptId,
          makeConsecrateHandler(mName, 'covenant'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.RELIC,
          MEASURE_ID_NONE,
          conceptId,
          makeConsecrateHandler(mName, 'relic'),
        );
      },
    ],

    // Veil-Respecting Divination Sensors (3)
    [
      'divine_entity',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeDivineEntityHandler(mName));
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.ENTITY,
          MEASURE_ID_NONE,
          conceptId,
          makeDivineEntityHandler(mName, 'entity'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.SANCTUM,
          MEASURE_ID_NONE,
          conceptId,
          makeDivineEntityHandler(mName, 'sanctum'),
        );
        ab.setOutHandler(
          OCCULT_LOCUS_TAG.RELIC,
          MEASURE_ID_NONE,
          conceptId,
          makeDivineEntityHandler(mName, 'relic'),
        );
      },
    ],
    [
      'divine_measure',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeDivineMeasureHandler(mName));
        for (const [mId, measureName] of lexicon.measureNames) {
          if (!isOccultMeasure(measureName)) continue;
          ab.setOutHandler(
            LOCUS_TAG_ANY,
            mId,
            conceptId,
            makeDivineMeasureHandler(mName, measureName),
          );
        }
      },
    ],
    [
      'divine_tie',
      (conceptId) => {
        ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, makeDivineTieHandler(mName));
      },
    ],
  ]);

  for (const [conceptId, conceptName] of lexicon.conceptNames) {
    const register = conceptRegistrars.get(conceptName);
    if (register === undefined) {
      throw new Error(
        `createOccultAdapter: unsupported concept "${conceptName}" (id=${conceptId}) in lexicon "${lexicon.id}"`,
      );
    }
    register(conceptId);
  }

  // ---- 4. Homogeneous Per-Scope Merge Handlers + Global Heterogeneous Fallback ----
  for (const [tag, scope] of OCCULT_SCOPE_TAG_PAIRS) {
    ab.setMergeLociForLocus(tag, makeHomogeneousOccultMerger(scope));
  }
  ab.setMergeLoci((session, entries, sink) => mergeOccultLoci(session, entries, sink));

  // ---- 5. Diagnostic & Cancel Residual Observers ----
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
    const entityId = isOccultLocus(decoded) ? decoded.entityId : undefined;
    session.recordConversionTraffic(info.measureId, info.amount, runId);
    session.recordCancelResidual(measureName, info.amount, runId, entityId);
  });

  return ab.build();
}
