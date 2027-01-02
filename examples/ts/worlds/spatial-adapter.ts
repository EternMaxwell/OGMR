/**
 * Stateless OGMR Spatial World Adapter (`worlds/spatial-adapter.ts`).
 *
 * Bridges native measure, concept and locus specializations to any 2D or 3D
 * `SpatialWorldDriver` (`rpg`, `rigid2d`, `sand`, `kinematic3d`, `rapier3d`, `voxel3d`).
 *
 * Implements all 44 `ogmr.alchemy.v1` concepts (`ogmr.core.v1` + `ogmr.physical.v1` +
 * `ogmr.alchemy.v1`) with:
 * - Zero arbitrary enum mode-dispatch parameters: behavior is governed strictly by
 *   Concept + Typed `SpatialLocusData` + incoming Measure + `FlowKind` (`PULSE` /
 *   `CONTINUOUS`) + Graph topology (`LIF`, `B`, `FLOW` / `MATCH` / `REST`).
 * - Honest world physics and exact conservation (`0.0e+0` imbalance, zero diagnostics):
 *   every `consume(x)` is clamped to `[0, info.budget]`, every `setBandwidth(b)` respects
 *   `topologyBandwidth`, every multi-hit `addMatch` batch sums to `<= 1.0`, `OUT(NONE)`
 *   records unhandled dissipation, and `cancelResidual` records exact Core cancel drains.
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
  type ChannelOpenContext,
  type DiagnosticInfo,
  type InHandler,
  type MeasureId,
  type MergeLociFn,
  type OutChannelCloseInfo,
  type OutChannelContext,
  type OutChannelOpenInfo,
  type OutChannelPulseInfo,
  type OutChannelStreamInfo,
  type OutConceptHandler,
  type OutNoneHandler,
} from '@ogmr/node';
import {
  ALCHEMY_CONCEPTS,
  type AlchemyConceptName,
  type CompiledLexicon,
} from '../presets/lexicon.ts';
import {
  SPATIAL_LOCUS_TAG,
  classifySpatialLocus,
  decodeLocus,
  encodeLocus,
  isSpatialLocus,
  locusEffectiveRadius,
  makeSpatialLocusData,
  mergeSpatialLociWeighted,
  withSpatialShape,
  type SpatialLocusData,
  type SpatialLocusTag,
  type SpatialShape,
} from '../kits/locus.ts';
import { pointInSpatialLocus } from '../kits/physical-shapes.ts';
import {
  boomerangStateToLocus,
  createBoomerangState,
  createOrbitState,
  createProjectileState,
  createWaveState,
  orbitStateToLocus,
  projectileStateToLocus,
  stepBoomerangCarrier,
  stepOrbitCarrier,
  stepProjectileCarrier,
  stepWaveCarrier,
  type BoomerangCarrierState,
  type OrbitCarrierState,
  type ProjectileCarrierState,
  type WaveCarrierState,
} from '../kits/physical-carriers.ts';
import {
  flattenPos,
  flattenVec,
  makeSpatialFrame,
  scatterDirections,
  type Hit,
} from '../kits/spatial.ts';
import { clamp } from '../kits/util.ts';
import {
  addScaled,
  dist,
  dot,
  isFiniteVec,
  len,
  norm,
  rejectFrom,
  scale,
  sub,
  type Vec3,
  ZERO,
} from '../kits/vec.ts';

/* ========================================================================= */
/* 1. Shared Visualization, Telemetry & Driver Contracts                     */
/* ========================================================================= */

export type SandboxLexiconBundle = CompiledLexicon;

export interface ViewCarrier {
  id: number;
  run: number;
  instance: number;
  node: number;
  pos?: Vec3;
  vel?: Vec3;
  actorId?: string;
  radius: number;
  trail?: Vec3[];
  concept?: string;
  measure?: string;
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
  shape?: SpatialShape;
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
  measure?: string;
  strength: number;
  shape?: SpatialShape;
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
  shape?: SpatialShape;
}

export interface ViewBeam {
  id: number;
  run: number;
  from: Vec3;
  to: Vec3;
  measure: string;
  width: number;
  concept?: string;
}

export interface ViewTether {
  id: number;
  run: number;
  from: Vec3;
  to: Vec3;
  measure: string;
}

export interface ViewWave {
  id: number;
  run: number;
  pos: Vec3;
  radius: number;
  measure: string;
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
  beams?: ViewBeam[];
  tethers?: ViewTether[];
  waves?: ViewWave[];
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
    | 'rest'
    | 'teleport';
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

export interface SpatialEntitySnapshot {
  readonly id: string;
  readonly pos: Vec3;
  readonly vel: Vec3;
  readonly radius: number;
  readonly hp: number;
  readonly maxHp: number;
  readonly team: 'player' | 'enemy' | 'ally' | 'neutral';
  readonly cloaked?: boolean;
  readonly anchored?: boolean;
}

export interface SpatialRaycastResult {
  readonly hit: boolean;
  readonly pos: Vec3;
  readonly normal: Vec3;
  readonly dist: number;
  readonly entityId?: string;
  readonly surfaceTag?: string;
}

export type SpatialFieldKind =
  | 'attract'
  | 'repel'
  | 'vortex'
  | 'levitate'
  | 'accelerate'
  | 'damp'
  | 'weaken'
  | 'anchor'
  | 'cloak';

export interface SpatialWorldDriver {
  readonly name: string;
  readonly dims: 2 | 3;
  readonly gravity: Vec3;
  readonly up: Vec3;
  readonly defaultNormal: Vec3;
  readonly nativeMeasures: ReadonlySet<string>;
  readonly nativeConcepts: ReadonlySet<string>;
  step(dt: number): void;

  getEntities(): SpatialEntitySnapshot[];
  getEntity(id: string): SpatialEntitySnapshot | null;
  getCasterEntity(): SpatialEntitySnapshot | null;
  getBounds(): { min: Vec3; max: Vec3 };
  raycast(origin: Vec3, dir: Vec3, maxRange: number, ignoreEntityId?: string): SpatialRaycastResult;
  projectToSurface(pos: Vec3, maxDrop: number): { pos: Vec3; normal: Vec3; tag?: string };
  querySubstance(
    locus: SpatialLocusData,
    measure: string,
  ): { concentration: number; hitPos: Vec3; entityId?: string };

  applyManifest(
    locus: SpatialLocusData,
    measure: string,
    amount: number,
    isStream: boolean,
    dt: number,
  ): {
    absorbed: number;
    hitPos: Vec3;
    hitEntityId?: string;
    reactions?: number;
  };
  applyTransmute(
    locus: SpatialLocusData,
    targetMeasure: string,
    amount: number,
  ): {
    absorbed: number;
    converted: number;
    hitPos: Vec3;
  };
  applyExcavate(
    locus: SpatialLocusData,
    measure: string,
    amount: number,
    hardness: number,
  ): {
    absorbed: number;
    carved: number;
    hitPos: Vec3;
  };
  applyDispel(
    locus: SpatialLocusData,
    measure: string,
    amount: number,
    strength: number,
  ): {
    absorbed: number;
    dispelled: number;
    hitPos: Vec3;
  };
  applyImbue(
    locus: SpatialLocusData,
    reagent: string,
    amount: number,
    duration: number,
  ): {
    absorbed: number;
    count: number;
    hitPos: Vec3;
    hitEntityId?: string;
  };
  applyCatalyze(
    locus: SpatialLocusData,
    measure: string,
    amount: number,
    boost: number,
  ): {
    absorbed: number;
    reactions: number;
    hitPos: Vec3;
  };
  applyDistill(
    locus: SpatialLocusData,
    measure: string,
    amount: number,
    purity: number,
  ): {
    absorbed: number;
    refined: number;
    hitPos: Vec3;
  };
  applyAlloy(
    locus: SpatialLocusData,
    measure: string,
    amount: number,
    temper: number,
  ): {
    absorbed: number;
    hardened: number;
    hitPos: Vec3;
  };

  applyTeleport(
    entityId: string | undefined,
    origin: Vec3,
    targetPos: Vec3,
    maxRange: number,
    amount: number,
  ): {
    absorbed: number;
    moved: boolean;
    newPos: Vec3;
  };
  applySwap(
    sourceEntityId: string | undefined,
    targetEntityId: string | undefined,
    maxRange: number,
    amount: number,
  ): {
    absorbed: number;
    swapped: boolean;
    posA: Vec3;
    posB: Vec3;
  };
  applyLaunch(
    locus: SpatialLocusData,
    measure: string,
    amount: number,
    impulseScale: number,
  ): {
    absorbed: number;
    launched: boolean;
    hitPos: Vec3;
    hitEntityId?: string;
  };

  setBarrier(channelId: number, locus: SpatialLocusData, measure: string, strength: number): void;
  updateBarrier(channelId: number, locus: SpatialLocusData, strength: number): void;
  removeBarrier(channelId: number): void;
  drainBrokenBarriers(): number[];

  setField(
    channelId: number,
    kind: SpatialFieldKind,
    locus: SpatialLocusData,
    measure: string,
    value: number,
  ): void;
  updateField(channelId: number, locus: SpatialLocusData, value: number): void;
  removeField(channelId: number): void;

  setTether(
    channelId: number,
    fromPos: Vec3,
    toPos: Vec3,
    fromEntityId: string | undefined,
    toEntityId: string | undefined,
    measure: string,
    stiffness: number,
    maxLength: number,
  ): void;
  removeTether(channelId: number): void;
  isTetherSnapped?(channelId: number): boolean;
}

export const ALL_SPATIAL_CONCEPTS: ReadonlySet<string> = new Set<string>(ALCHEMY_CONCEPTS);

/* ========================================================================= */
/* 2. Compensated Arithmetic & Spatial Helpers                               */
/* ========================================================================= */

const MAX_TRAIL_POINTS = 20;
const MAX_RIPPLES = 240;
const MAX_EVENTS = 400;
const MAX_PULSES = 512;
const MAX_TRANSIENT_BEAMS = 96;
const MAX_TRANSIENT_EMITTERS = 64;
const PULSE_TTL = 0.35;
const PROJECTILE_MAX_LIFETIME = 2.2;
const CHAIN_HOP_CADENCE = 0.05;
const TRAIL_BANK_THRESHOLD = 1.5;

const HAZARDOUS_TRAIL_MEASURES: ReadonlySet<string> = new Set<string>([
  'gunpowder',
  'acid',
  'lava',
  'heat',
  'fire',
]);

const TRAIL_BANK_MEASURES: ReadonlySet<string> = new Set<string>([
  'water',
  'oil',
  'acid',
  'lava',
  'gunpowder',
  'poison',
  'slime',
  'blood',
]);

const TRAIL_BANK_DRIVERS: ReadonlySet<string> = new Set<string>([
  'rpg',
  'sand',
  'voxel',
  'voxel3d',
]);

const CONDUCTIVE_SURFACE_TAGS: ReadonlySet<string> = new Set<string>([
  'metal',
  'water',
  'acid',
  'gunpowder',
  'blood',
  'oil',
  'slime',
  'lava',
  'poison',
  'wet',
]);
const WAVE_TERRAIN_MEASURES: ReadonlySet<string> = new Set<string>([
  'mana',
  'stone',
  'kinetic',
  'damage',
  'heat',
  'electric',
  'radiance',
  'frost',
]);

const HOSTILE_VITALITY_MEASURES: ReadonlySet<string> = new Set<string>([
  'damage',
  'acid',
  'poison',
  'blood',
  'heat',
  'electric',
  'frost',
  'kinetic',
]);

export interface CompSum {
  sum: number;
  comp: number;
}

export function makeCompSum(): CompSum {
  return { sum: 0, comp: 0 };
}

export function compAdd(acc: CompSum, x: number): void {
  if (x === 0 || !Number.isFinite(x)) return;
  const t = acc.sum + x;
  if (Math.abs(acc.sum) >= Math.abs(x)) {
    acc.comp += acc.sum - t + x;
  } else {
    acc.comp += x - t + acc.sum;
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

function paramAt(params: readonly number[], idx: number, fallback: number): number {
  const v = params[idx];
  return v !== undefined && Number.isFinite(v) ? v : fallback;
}

function clampFinite(value: number, lo: number, hi: number): number {
  if (!Number.isFinite(value)) return lo;
  if (value < lo) return lo;
  if (value > hi) return hi;
  return value === 0 ? 0 : value;
}

function channelKey(runId: number, channelId: ChannelId): string {
  return `${runId}:${channelId.toString()}`;
}

function runIdOf(world: SpatialWorldSession, sourceTag: bigint): number {
  return sourceTag !== 0n ? Number(sourceTag) : world.activeRunId;
}

function setEffectiveBandwidth(
  openCtx: ChannelOpenContext,
  topologyBandwidth: number,
  desired: number,
): number {
  const clean = Number.isFinite(desired) && desired >= 0 ? desired : 0;
  if (Number.isFinite(topologyBandwidth) && topologyBandwidth >= 0) {
    const eff = Math.min(clean, topologyBandwidth);
    openCtx.setBandwidth(eff);
    return eff;
  }
  openCtx.setBandwidth(clean);
  return clean;
}

const DYADIC_UNIT = 1125899906842624; // 2^50 exact in IEEE-754 binary64

/**
 * Returns `n` equal positive match gains quantized on the exact binary64 dyadic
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
 * Quantizes nonnegative raw match weights onto the exact binary64 dyadic grid
 * `u / 2^50` so every returned gain is exact in IEEE-754 binary64 and the exact
 * rational sum is guaranteed `<= min(1, maxTotalFraction) <= 1.0`.
 */
function makeExactWeightedGains(weights: readonly number[], maxTotalFraction = 1): number[] {
  if (weights.length === 0 || !Number.isFinite(maxTotalFraction) || maxTotalFraction <= 0) {
    return [];
  }
  const capUnits = Math.min(DYADIC_UNIT, Math.floor(Math.min(1, maxTotalFraction) * DYADIC_UNIT));
  if (capUnits <= 0) return [];
  let usedUnits = 0;
  const out: number[] = [];
  for (let i = 0; i < weights.length; i++) {
    const w = weights[i]!;
    if (!Number.isFinite(w) || w <= 0) continue;
    const remUnits = capUnits - usedUnits;
    if (remUnits <= 0) break;
    const u = Math.min(remUnits, Math.floor(Math.min(1, w) * DYADIC_UNIT));
    if (u <= 0) continue;
    usedUnits += u;
    out.push(u / DYADIC_UNIT);
  }
  return out;
}

export function defaultSpatialLocus(driver: SpatialWorldDriver): SpatialLocusData {
  const normal = norm(isFiniteVec(driver.defaultNormal) ? driver.defaultNormal : driver.up, [0, 0, 1]);
  const rawFwd: Vec3 = [1, 0, 0];
  const forward =
    driver.dims === 2 ? norm(rejectFrom(rawFwd, normal), [1, 0, 0]) : rawFwd;
  return makeSpatialLocusData([0, 0, 0], forward, normal);
}

export function decodeSpatialLocus(
  bytes: Uint8Array,
  driver: SpatialWorldDriver,
): SpatialLocusData {
  const decoded = decodeLocus(bytes);
  if (isSpatialLocus(decoded)) {
    const pos: Vec3 = isFiniteVec(decoded.pos) ? [decoded.pos[0], decoded.pos[1], decoded.pos[2]] : [0, 0, 0];
    const fallbackNormal = norm(
      isFiniteVec(driver.defaultNormal) ? driver.defaultNormal : driver.up,
      [0, 0, 1],
    );
    const normal: Vec3 =
      driver.dims === 2
        ? fallbackNormal
        : norm(isFiniteVec(decoded.normal) ? decoded.normal : fallbackNormal, fallbackNormal);
    let forward = norm(isFiniteVec(decoded.forward) ? decoded.forward : [1, 0, 0], [1, 0, 0]);
    if (driver.dims === 2) {
      forward = norm(rejectFrom(forward, normal), [1, 0, 0]);
    }
    return makeSpatialLocusData(pos, forward, normal, {
      ...(decoded.shape !== undefined ? { shape: decoded.shape } : {}),
      ...(decoded.entityId !== undefined ? { entityId: decoded.entityId } : {}),
      ...(decoded.sourceId !== undefined ? { sourceId: decoded.sourceId } : {}),
      ...(decoded.pairPos !== undefined ? { pairPos: decoded.pairPos } : {}),
      ...(decoded.pairEntityId !== undefined ? { pairEntityId: decoded.pairEntityId } : {}),
      ...(decoded.tag !== undefined ? { tag: decoded.tag } : {}),
    });
  }
  return defaultSpatialLocus(driver);
}

function coneCosOfShape(shape?: SpatialShape): number {
  if (!shape || shape.kind !== 'cone') return -1;
  return Math.cos(clamp(shape.angle * 0.5, 0, Math.PI));
}

function distInDims(a: Vec3, b: Vec3, normal: Vec3, dims: 2 | 3): number {
  if (dims === 3) return dist(a, b);
  return len(rejectFrom(sub(a, b), norm(normal, [0, 0, 1])));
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

function isOutOfBounds(pos: Vec3, bounds: { min: Vec3; max: Vec3 }, dims: 2 | 3, margin = 2.5): boolean {
  if (pos[0] < bounds.min[0] - margin || pos[0] > bounds.max[0] + margin) return true;
  if (pos[1] < bounds.min[1] - margin || pos[1] > bounds.max[1] + margin) return true;
  if (dims === 3 && (pos[2] < bounds.min[2] - margin || pos[2] > bounds.max[2] + margin)) return true;
  return false;
}

function gravityVectorForParam(driver: SpatialWorldDriver, gravityParam: number): Vec3 {
  if (!Number.isFinite(gravityParam) || gravityParam === 0) return ZERO;
  if (len(driver.gravity) > 1e-6) {
    return scale(norm(driver.gravity), gravityParam);
  }
  const upDir = norm(isFiniteVec(driver.up) ? driver.up : [0, 1, 0], [0, 1, 0]);
  return flattenVec(scale(upDir, -gravityParam), driver.defaultNormal, driver.dims);
}

interface SweptHit {
  hit: boolean;
  t: number;
  pos: Vec3;
  normal: Vec3;
  dist: number;
  kind: 'surface' | 'body';
  entityId?: string;
  surfaceTag?: string;
}

/**
 * Sweeps a capsule/ray from `from` to `to` against both `driver.raycast` and
 * `driver.getEntities()`, supporting multi-entity ignore lists (for `pierce`) and
 * non-zero swept collision radii.
 */
function sweepSpatialSegment(
  driver: SpatialWorldDriver,
  from: Vec3,
  to: Vec3,
  radius: number,
  ignore?: readonly (string | number)[],
): SweptHit | null {
  const nrm = norm(driver.defaultNormal, [0, 0, 1]);
  const seg = flattenVec(sub(to, from), nrm, driver.dims);
  const segLen = len(seg);
  if (!(segLen > 1e-9)) return null;
  const dir = scale(seg, 1 / segLen);
  const ignoreSet = new Set<string>();
  if (ignore) {
    for (const id of ignore) ignoreSet.add(String(id));
  }

  let best: SweptHit | null = null;

  // 1. Driver raycast (skipping ignored entity IDs if encountered)
  let rayOrigin: Vec3 = [from[0], from[1], from[2]];
  let remaining = segLen;
  let traveled = 0;
  let primaryIgnore: string | undefined =
    ignoreSet.size === 1 ? ignoreSet.values().next().value : undefined;

  const maxRayIters = Math.max(8, ignoreSet.size + 4);
  for (let iter = 0; iter < maxRayIters && remaining > 1e-6; iter++) {
    const res = driver.raycast(rayOrigin, dir, remaining, primaryIgnore);
    if (!res.hit || !isFiniteVec(res.pos) || !isFiniteVec(res.normal)) break;
    const hitDist = clampFinite(res.dist, 0, remaining);
    const totalDist = traveled + hitDist;
    if (res.entityId !== undefined && ignoreSet.has(res.entityId)) {
      const advance = Math.min(remaining, hitDist + 0.05);
      traveled += advance;
      remaining = segLen - traveled;
      rayOrigin = addScaled(from, dir, traveled);
      primaryIgnore = res.entityId;
      continue;
    }
    const t = clamp(totalDist / segLen, 0, 1);
    best = {
      hit: true,
      t,
      pos: [res.pos[0], res.pos[1], res.pos[2]],
      normal: norm(res.normal, scale(dir, -1)),
      dist: totalDist,
      kind: res.entityId !== undefined ? 'body' : 'surface',
      ...(res.entityId !== undefined ? { entityId: res.entityId } : {}),
      ...(res.surfaceTag !== undefined ? { surfaceTag: res.surfaceTag } : {}),
    };
    break;
  }

  // 2. Swept sphere-vs-entity check for accurate finite-radius projectile/beam contact
  const entities = driver.getEntities();
  const safeRadius = Math.max(0, Number.isFinite(radius) ? radius : 0);
  for (let i = 0; i < entities.length; i++) {
    const e = entities[i]!;
    if (ignoreSet.has(e.id)) continue;
    const rel = flattenVec(sub(e.pos, from), nrm, driver.dims);
    const proj = dot(rel, dir);
    const combinedR = Math.max(0.05, e.radius + safeRadius);
    if (proj < -combinedR || proj > segLen + combinedR) continue;
    const clampedProj = clamp(proj, 0, segLen);
    const closest = addScaled(from, dir, clampedProj);
    const perp = flattenVec(sub(closest, e.pos), nrm, driver.dims);
    const perpSq = dot(perp, perp);
    const radSq = combinedR * combinedR;
    if (perpSq > radSq) continue;

    const halfChord = Math.sqrt(Math.max(0, radSq - perpSq));
    const entryDist = clamp(proj - halfChord, 0, segLen);
    const t = clamp(entryDist / segLen, 0, 1);
    if (best !== null && t >= best.t) continue;

    const hitPos = flattenPos(addScaled(from, dir, entryDist), from, nrm, driver.dims);
    const outNormal = norm(
      flattenVec(sub(hitPos, e.pos), nrm, driver.dims),
      scale(dir, -1),
    );
    best = {
      hit: true,
      t,
      pos: hitPos,
      normal: outNormal,
      dist: entryDist,
      kind: 'body',
      entityId: e.id,
    };
  }

  return best;
}

function isOnOuterBoundary(
  pos: Vec3,
  bounds: { min: Vec3; max: Vec3 },
  dims: 2 | 3,
  eps = 0.12,
): boolean {
  if (pos[0] <= bounds.min[0] + eps || pos[0] >= bounds.max[0] - eps) return true;
  if (pos[1] <= bounds.min[1] + eps || pos[1] >= bounds.max[1] - eps) return true;
  if (dims === 3 && (pos[2] <= bounds.min[2] + eps || pos[2] >= bounds.max[2] - eps)) return true;
  return false;
}

function makeDriverProbe(
  driver: SpatialWorldDriver,
): (from: Vec3, to: Vec3, radius: number, ignore?: readonly (string | number)[]) => Hit | null {
  return (from, to, radius, ignore) => {
    const res = sweepSpatialSegment(driver, from, to, radius, ignore);
    if (!res) return null;
    let surfaceTag = res.surfaceTag;
    if (res.kind === 'surface') {
      const bounds = driver.getBounds();
      if (surfaceTag === 'boundary' || isOnOuterBoundary(res.pos, bounds, driver.dims)) {
        surfaceTag = 'boundary';
      }
    }
    return {
      point: res.pos,
      normal: res.normal,
      t: res.t,
      kind: res.kind,
      ...(res.entityId !== undefined ? { id: res.entityId } : {}),
      ...(surfaceTag !== undefined ? { surfaceTag } : {}),
    };
  };
}

function sweepBeamRay(
  driver: SpatialWorldDriver,
  origin: Vec3,
  forward: Vec3,
  radius: number,
  speed: number,
  pierce: number,
  sourceId?: string,
): { tip: Vec3; hits: SweptHit[] } {
  const beamRange = Math.max(14, Math.min(40, speed * 0.9));
  const endMiss = addScaled(origin, forward, beamRange);
  const maxHits = clamp(Math.floor(pierce) + 1, 1, 16);
  const ignore: string[] = sourceId !== undefined ? [sourceId] : [];
  const hits: SweptHit[] = [];

  for (let i = 0; i < maxHits; i++) {
    const swept = sweepSpatialSegment(driver, origin, endMiss, radius, ignore);
    if (!swept || !swept.hit) break;
    hits.push(swept);
    if (swept.kind === 'body' && swept.entityId !== undefined) {
      ignore.push(swept.entityId);
      continue;
    }
    break;
  }

  const tip = hits.length > 0 ? hits[hits.length - 1]!.pos : endMiss;
  return { tip, hits };
}

function scanWaveSurfaceHits(
  driver: SpatialWorldDriver,
  origin: Vec3,
  forward: Vec3,
  normal: Vec3,
  maxRadius: number,
  sourceId?: string,
): WaveSurfaceHit[] {
  const dirs = scatterDirections(forward, normal, 16, Math.PI * 2, driver.dims);
  if (driver.dims === 3) {
    const down = norm(scale(isFiniteVec(driver.up) ? driver.up : [0, 1, 0], -1), [0, -1, 0]);
    dirs.push(down);
  }

  const bounds = driver.getBounds();
  const isBorderEdge = (p: Vec3): boolean => {
    const eps = 0.08;
    if (p[0] <= bounds.min[0] + eps || p[0] >= bounds.max[0] - eps) return true;
    if (p[1] <= bounds.min[1] + eps || p[1] >= bounds.max[1] - eps) return true;
    if (driver.dims === 3 && (p[2] <= bounds.min[2] + eps || p[2] >= bounds.max[2] - eps)) {
      return true;
    }
    return false;
  };

  const candidates: Array<{
    dist: number;
    pos: Vec3;
    normal: Vec3;
    dir: Vec3;
    tag: string;
    namedMaterial: boolean;
  }> = [];

  for (let i = 0; i < dirs.length; i++) {
    const dir = dirs[i]!;
    // March past intervening entities so seismic waves reach walls/terrain behind mobs
    let rayOrigin: Vec3 = [origin[0], origin[1], origin[2]];
    let remaining = maxRadius;
    let traveled = 0;
    let ignoreId: string | undefined = sourceId;

    for (let step = 0; step < 8 && remaining > 1e-4; step++) {
      const res = driver.raycast(rayOrigin, dir, remaining, ignoreId);
      if (!res.hit || !isFiniteVec(res.pos)) break;
      const hitDist = clampFinite(res.dist, 0, remaining);
      const totalDist = traveled + hitDist;
      if (res.entityId !== undefined) {
        const advance = Math.min(remaining, hitDist + 0.08);
        traveled += advance;
        remaining = maxRadius - traveled;
        rayOrigin = addScaled(origin, dir, traveled);
        ignoreId = res.entityId;
        continue;
      }
      const tag = res.surfaceTag ?? 'surface';
      const skipBorder =
        tag === 'boundary' || (tag === 'wall' && isBorderEdge(res.pos));
      if (!skipBorder) {
        candidates.push({
          dist: totalDist,
          pos: [res.pos[0], res.pos[1], res.pos[2]],
          normal: norm(res.normal, scale(dir, -1)),
          dir,
          tag,
          namedMaterial: tag !== 'ground' && tag !== 'surface' && tag !== 'wall',
        });
      }
      break;
    }
  }

  candidates.sort((a, b) => {
    if (a.namedMaterial !== b.namedMaterial) return a.namedMaterial ? -1 : 1;
    return a.dist - b.dist;
  });

  const minSep = Math.max(2.0, maxRadius * 0.35);
  const nrm = norm(driver.defaultNormal, [0, 0, 1]);
  const chosen: WaveSurfaceHit[] = [];
  for (let i = 0; i < candidates.length && chosen.length < 2; i++) {
    const c = candidates[i]!;
    let tooClose = false;
    for (let j = 0; j < chosen.length; j++) {
      if (distInDims(c.pos, chosen[j]!.locus.pos, nrm, driver.dims) < minSep) {
        tooClose = true;
        break;
      }
    }
    if (tooClose) continue;
    chosen.push({
      dist: c.dist,
      locus: makeSpatialLocusData(c.pos, c.dir, c.normal, {
        shape: { kind: 'point' },
        ...(sourceId !== undefined ? { sourceId } : {}),
        tag: c.tag,
      }),
      fired: false,
    });
  }
  return chosen;
}

function findHomingTarget(
  driver: SpatialWorldDriver,
  pos: Vec3,
  ignore: ReadonlyArray<string | number>,
  maxDist = 22,
): Vec3 | null {
  const ignoreSet = new Set<string>(ignore.map((x) => String(x)));
  const caster = driver.getCasterEntity();
  const entities = driver.getEntities();
  const nrm = norm(driver.defaultNormal, [0, 0, 1]);

  let bestHostile: SpatialEntitySnapshot | null = null;
  let bestHostileDist = maxDist;
  let bestAny: SpatialEntitySnapshot | null = null;
  let bestAnyDist = maxDist;

  for (let i = 0; i < entities.length; i++) {
    const e = entities[i]!;
    if (e.cloaked) continue;
    if (ignoreSet.has(e.id)) continue;
    if (caster && e.id === caster.id) continue;
    const d = distInDims(pos, e.pos, nrm, driver.dims);
    if (d > maxDist) continue;
    if (e.team === 'enemy' && d < bestHostileDist) {
      bestHostileDist = d;
      bestHostile = e;
    }
    if (d < bestAnyDist) {
      bestAnyDist = d;
      bestAny = e;
    }
  }

  const chosen = bestHostile ?? bestAny;
  return chosen ? [chosen.pos[0], chosen.pos[1], chosen.pos[2]] : null;
}

function findNearestEntity(
  driver: SpatialWorldDriver,
  pos: Vec3,
  maxDist: number,
  excludeIds: ReadonlySet<string>,
  opts?: { allowCloaked?: boolean; preferHostile?: boolean },
): SpatialEntitySnapshot | null {
  const entities = driver.getEntities();
  const nrm = norm(driver.defaultNormal, [0, 0, 1]);
  const allowCloaked = opts?.allowCloaked ?? false;
  const preferHostile = opts?.preferHostile ?? false;

  let bestHostile: SpatialEntitySnapshot | null = null;
  let bestHostileDist = maxDist + 1e-9;
  let bestAny: SpatialEntitySnapshot | null = null;
  let bestAnyDist = maxDist + 1e-9;

  for (let i = 0; i < entities.length; i++) {
    const e = entities[i]!;
    if (excludeIds.has(e.id)) continue;
    if (!allowCloaked && e.cloaked) continue;
    const d = distInDims(pos, e.pos, nrm, driver.dims);
    if (d > maxDist + 1e-9) continue;
    if (preferHostile && e.team === 'enemy' && d < bestHostileDist) {
      bestHostileDist = d;
      bestHostile = e;
    }
    if (d < bestAnyDist) {
      bestAnyDist = d;
      bestAny = e;
    }
  }
  return bestHostile ?? bestAny;
}

/* ========================================================================= */
/* 3. Per-Channel Runtime State Types                                        */
/* ========================================================================= */

interface RunRegistration {
  readonly runId: number;
  readonly totalBudget: number;
  readonly locus?: SpatialLocusData;
  readonly streamTicks: number;
  readonly castDuration: number;
  remainingForEntries: number;
}

interface InChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly measure: string;
  remaining: number;
  ticksLeft: number;
  perTick: number;
  castDuration: number;
  initialShare: number;
  readonly isStream: boolean;
}

interface HoldChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly duration: number;
  elapsed: number;
  locus: SpatialLocusData;
}

interface PulseRepeatChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly count: number;
  readonly interval: number;
  elapsed: number;
  firedCount: number;
  activeBurstTtl: number;
  activeBurstLoc: SpatialLocusData | null;
  firedLoci: SpatialLocusData[];
  locus: SpatialLocusData;
}

interface ProjectileChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly speed: number;
  readonly gravityParam: number;
  readonly homing: number;
  readonly radius: number;
  readonly lifetime: number;
  readonly multiHit: boolean;
  readonly sourceId?: string;
  state: ProjectileCarrierState;
  trail: Vec3[];
  hitLoci: SpatialLocusData[];
  activeHits: SpatialLocusData[];
  activeHitTtl: number;
  neutralized?: boolean;
  transmuted?: boolean;
  dispelled?: boolean;
}

interface BeamChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly speed: number;
  readonly pierce: number;
  readonly homing: number;
  readonly radius: number;
  from: Vec3;
  to: Vec3;
}

interface BoomerangChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly maxRange: number;
  readonly duration: number;
  readonly radius: number;
  readonly sourceId?: string;
  wasReturning: boolean;
  ignore: string[];
  state: BoomerangCarrierState;
  trail: Vec3[];
  hitLoci: SpatialLocusData[];
  activeHit: SpatialLocusData | null;
  activeHitTtl: number;
  fieldOffset: Vec3;
  lastSurfaceHitPos: Vec3 | null;
  neutralized?: boolean;
  transmuted?: boolean;
  dispelled?: boolean;
}

interface OrbitChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly radius: number;
  readonly angularSpeed: number;
  readonly duration: number;
  readonly followCaster: boolean;
  readonly sourceId?: string;
  state: OrbitCarrierState;
  trail: Vec3[];
  hitCooldowns: Map<string, number>;
  hitLoci: Map<string, SpatialLocusData>;
  activeStrike: SpatialLocusData | null;
  activeStrikeTtl: number;
}

interface ChainChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly maxHops: number;
  readonly jumpRange: number;
  readonly sourceId?: string;
  hopsLeft: number;
  hopTimer: number;
  curPos: Vec3;
  curForward: Vec3;
  curNormal: Vec3;
  initialEntityId?: string;
  visited: Set<string>;
  visitedPoints: Vec3[];
  hitLoci: SpatialLocusData[];
}

interface WaveSurfaceHit {
  readonly dist: number;
  readonly locus: SpatialLocusData;
  fired: boolean;
}

interface WaveChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly measure: string;
  readonly expandSpeed: number;
  readonly maxRadius: number;
  readonly sourceId?: string;
  state: WaveCarrierState;
  hitEntityIds: Set<string>;
  hitLoci: SpatialLocusData[];
  activeHits: SpatialLocusData[];
  activeHitTtl: number;
  surfaceHits: WaveSurfaceHit[];
}

interface BarrierChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly driverChannelId: number;
  readonly viewId: number;
  readonly measure: string;
  readonly strength: number;
  readonly upkeep: number;
  locus: SpatialLocusData;
}

interface FieldChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly driverChannelId: number;
  readonly viewId: number;
  readonly kind: SpatialFieldKind;
  readonly measure: string;
  readonly value: number;
  readonly upkeep: number;
  locus: SpatialLocusData;
}

interface TetherChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly driverChannelId: number;
  readonly viewId: number;
  readonly measure: string;
  readonly stiffness: number;
  readonly maxLength: number;
  readonly upkeep: number;
  readonly followCasterFrom: boolean;
  fromPos: Vec3;
  toPos: Vec3;
  fromEntityId?: string;
  toEntityId?: string;
}

interface TrailBankState {
  amount: number;
  measure: string;
  runId: number;
  locus: SpatialLocusData;
  dt: number;
  readonly activeChannels: Set<string>;
}

interface SensorChannelState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly concept: string;
  readonly measure: string;
  readonly param0: number;
  readonly timeout: number;
  elapsed: number;
  locus: SpatialLocusData;
}

interface ActiveEmitterState {
  readonly key: string;
  readonly runId: number;
  readonly channelId: ChannelId;
  readonly viewId: number;
  readonly concept: string;
  readonly measure: string;
  locus: SpatialLocusData;
  progress: number;
}

interface TransientBeam {
  readonly beam: ViewBeam;
  readonly expiresAt: number;
}

interface TransientEmitter {
  readonly emitter: ViewEmitter;
  readonly expiresAt: number;
}

interface TimedPulse {
  readonly pulse: ChannelPulse;
  readonly expiresAt: number;
}

interface RunCompLedger {
  inflow: CompSum;
  absorbed: CompSum;
  unhandled: CompSum;
  cancelled: CompSum;
}

function makeMeasureMap(): Record<string, number> {
  return Object.create(null) as Record<string, number>;
}

function setMeasureCount(map: Record<string, number>, key: string, value: number): void {
  Object.defineProperty(map, key, {
    value,
    writable: true,
    enumerable: true,
    configurable: true,
  });
}

function addMeasureCount(map: Record<string, number>, key: string, amount: number): void {
  const prev = Object.hasOwn(map, key) ? map[key]! : 0;
  setMeasureCount(map, key, prev + amount);
}

function cloneMeasureMap(map: Readonly<Record<string, number>>): Record<string, number> {
  const out = makeMeasureMap();
  for (const key of Object.keys(map)) {
    setMeasureCount(out, key, map[key]!);
  }
  return out;
}

function isPrototypeKeyMeasure(name: string): boolean {
  return name === '__proto__' || name in Object.prototype;
}

/* ========================================================================= */
/* 4. Per-Call Mutable SpatialWorldSession                                   */
/* ========================================================================= */

export class SpatialWorldSession {
  readonly driver: SpatialWorldDriver;
  readonly lexicon: CompiledLexicon;

  time = 0;
  activeRunId = 1;
  casterPos: Vec3 | null = null;

  readonly runs = new Map<number, RunRegistration>();
  readonly inChannels = new Map<string, InChannelState>();
  readonly openOutChannels = new Map<string, number>();
  readonly holds = new Map<string, HoldChannelState>();
  readonly pulseRepeats = new Map<string, PulseRepeatChannelState>();
  readonly projectiles = new Map<string, ProjectileChannelState>();
  readonly beams = new Map<string, BeamChannelState>();
  readonly boomerangs = new Map<string, BoomerangChannelState>();
  readonly orbits = new Map<string, OrbitChannelState>();
  readonly chains = new Map<string, ChainChannelState>();
  readonly waves = new Map<string, WaveChannelState>();
  readonly barriers = new Map<string, BarrierChannelState>();
  readonly fields = new Map<string, FieldChannelState>();
  readonly tethers = new Map<string, TetherChannelState>();
  readonly sensors = new Map<string, SensorChannelState>();
  readonly activeEmitters = new Map<string, ActiveEmitterState>();
  readonly trailBanks = new Map<string, TrailBankState>();
  readonly brokenBarrierIds = new Set<number>();

  readonly view: LiveWorldView = {
    carriers: [],
    emitters: [],
    modifiers: [],
    gates: [],
    joins: [],
    beams: [],
    tethers: [],
    waves: [],
  };
  readonly ripples: WorldRipple[] = [];
  readonly events: WorldEvent[] = [];
  readonly pulses: ChannelPulse[] = [];
  readonly ledger: LedgerTotals = {
    inflow: makeMeasureMap(),
    absorbed: makeMeasureMap(),
    unhandled: makeMeasureMap(),
    diagnostics: 0,
  };
  readonly cancelledByMeasure: Record<string, number> = makeMeasureMap();

  private readonly pulseEntries: TimedPulse[] = [];
  private readonly transientBeams: TransientBeam[] = [];
  private readonly transientEmitters: TransientEmitter[] = [];
  private readonly eventCooldowns = new Map<string, number>();
  private readonly runLedgers = new Map<number, RunCompLedger>();
  private readonly compCancelledByMeasure = new Map<string, CompSum>();
  private readonly compTotalInflow: CompSum = makeCompSum();
  private readonly compTotalAbsorbed: CompSum = makeCompSum();
  private readonly compTotalUnhandled: CompSum = makeCompSum();
  private readonly compTotalCancelled: CompSum = makeCompSum();

  private maxImbalance = 0;
  private nextViewId = 1;
  private nextDriverChannelId = 1;

  constructor(driver: SpatialWorldDriver, lexicon: CompiledLexicon) {
    this.driver = driver;
    this.lexicon = lexicon;
  }

  getCasterPos(): Vec3 | null {
    const ent = this.driver.getCasterEntity();
    if (ent) return [ent.pos[0], ent.pos[1], ent.pos[2]];
    return this.casterPos ? [this.casterPos[0], this.casterPos[1], this.casterPos[2]] : null;
  }

  setCasterPos(pos: Vec3): void {
    if (!isFiniteVec(pos)) return;
    this.casterPos = [pos[0], pos[1], pos[2]];
  }

  allocViewId(): number {
    return this.nextViewId++;
  }

  allocDriverChannelId(): number {
    return this.nextDriverChannelId++;
  }

  /**
   * Registers inflow budget, initial locus, and optional stream duration in ticks for `runId`.
   */
  registerRun(
    runId: number,
    budget: number,
    locus: SpatialLocusData,
    streamTicks = 1,
  ): void {
    const cleanBudget = Number.isFinite(budget) && budget > 0 ? budget : 0;
    const cleanTicks = Number.isFinite(streamTicks) ? Math.max(1, Math.floor(streamTicks)) : 1;
    this.runs.set(runId, {
      runId,
      totalBudget: cleanBudget,
      locus,
      streamTicks: cleanTicks,
      castDuration: 0,
      remainingForEntries: cleanBudget,
    });
    this.runLedgers.delete(runId);
  }

  /** Alias for `registerRun`. */
  beginRun(
    runId: number,
    budget: number,
    locus: SpatialLocusData,
    streamTicks = 1,
  ): void {
    this.registerRun(runId, budget, locus, streamTicks);
  }

  /** Compatibility helper supporting `{ castDuration, streamTicks, locus }` options. */
  registerRunInflow(
    runId: number,
    totalBudget: number,
    opts?: { castDuration?: number; streamTicks?: number; locus?: SpatialLocusData },
  ): void {
    const cleanBudget = Number.isFinite(totalBudget) && totalBudget > 0 ? totalBudget : 0;
    const cleanTicks =
      opts?.streamTicks !== undefined && Number.isFinite(opts.streamTicks)
        ? Math.max(1, Math.floor(opts.streamTicks))
        : 1;
    const castDuration =
      opts?.castDuration !== undefined && Number.isFinite(opts.castDuration) && opts.castDuration > 0
        ? opts.castDuration
        : 0;
    this.runs.set(runId, {
      runId,
      totalBudget: cleanBudget,
      ...(opts?.locus !== undefined ? { locus: opts.locus } : {}),
      streamTicks: cleanTicks,
      castDuration,
      remainingForEntries: cleanBudget,
    });
    this.runLedgers.delete(runId);
  }

  /** Clears per-run registration and compensated run ledger once finished or cancelled. */
  unregisterRun(runId: number): void {
    const excess = this.getRunExcess(runId);
    if (excess > this.maxImbalance) this.maxImbalance = excess;
    this.runs.delete(runId);
    this.runLedgers.delete(runId);
    for (const [k, ch] of this.inChannels) {
      if (ch.runId === runId) this.inChannels.delete(k);
    }
    for (const [k, rId] of this.openOutChannels) {
      if (rId === runId) this.openOutChannels.delete(k);
    }
  }

  /** Counts currently open IN and OUT channels (optionally filtered by `runId`). */
  getOpenChannelCount(runId?: number): number {
    if (runId === undefined) {
      return this.inChannels.size + this.openOutChannels.size;
    }
    let count = 0;
    for (const ch of this.inChannels.values()) {
      if (ch.runId === runId) count++;
    }
    for (const rId of this.openOutChannels.values()) {
      if (rId === runId) count++;
    }
    return count;
  }

  /** Alias for `unregisterRun`. */
  endRun(runId: number): void {
    this.unregisterRun(runId);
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

  private updateImbalance(runId?: number): void {
    if (runId !== undefined) {
      const rExc = this.getRunExcess(runId);
      if (rExc > this.maxImbalance) this.maxImbalance = rExc;
    }
    const gExc = Math.max(
      0,
      -compDiff4(
        this.compTotalInflow,
        this.compTotalAbsorbed,
        this.compTotalUnhandled,
        this.compTotalCancelled,
      ),
    );
    if (gExc > this.maxImbalance) this.maxImbalance = gExc;
  }

  recordInflow(measure: string, amount: number, runId?: number): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    addMeasureCount(this.ledger.inflow, measure, amount);
    compAdd(this.compTotalInflow, amount);
    if (runId !== undefined) {
      compAdd(this.ensureRunLedger(runId).inflow, amount);
    }
    this.updateImbalance(runId);
  }

  recordAbsorbed(measure: string, amount: number, runId?: number): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    addMeasureCount(this.ledger.absorbed, measure, amount);
    compAdd(this.compTotalAbsorbed, amount);
    if (runId !== undefined) {
      compAdd(this.ensureRunLedger(runId).absorbed, amount);
    }
    this.updateImbalance(runId);
  }

  recordUnhandled(measure: string, amount: number, runId?: number): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    addMeasureCount(this.ledger.unhandled, measure, amount);
    compAdd(this.compTotalUnhandled, amount);
    if (runId !== undefined) {
      compAdd(this.ensureRunLedger(runId).unhandled, amount);
    }
    this.updateImbalance(runId);
  }

  recordCancelResidual(measure: string, amount: number, runId?: number): void {
    if (!(amount > 0) || !Number.isFinite(amount)) return;
    let mAcc = this.compCancelledByMeasure.get(measure);
    if (!mAcc) {
      mAcc = makeCompSum();
      this.compCancelledByMeasure.set(measure, mAcc);
    }
    compAdd(mAcc, amount);
    setMeasureCount(this.cancelledByMeasure, measure, compValue(mAcc));
    compAdd(this.compTotalCancelled, amount);
    if (runId !== undefined) {
      compAdd(this.ensureRunLedger(runId).cancelled, amount);
    }
    this.updateImbalance(runId);
  }

  getCancelledByMeasure(): Record<string, number> {
    return cloneMeasureMap(this.cancelledByMeasure);
  }

  getRunCancelled(runId: number): number {
    const b = this.runLedgers.get(runId);
    return b ? compValue(b.cancelled) : 0;
  }

  getRunResidual(runId: number): number {
    const b = this.runLedgers.get(runId);
    if (!b) return 0;
    const diff = compDiff4(b.inflow, b.absorbed, b.unhandled, b.cancelled);
    return diff > 0 ? diff : 0;
  }

  getRunExcess(runId: number): number {
    const b = this.runLedgers.get(runId);
    if (!b) return 0;
    const diff = compDiff4(b.inflow, b.absorbed, b.unhandled, b.cancelled);
    return diff < 0 ? -diff : 0;
  }

  getCompCancelledTotal(): CompSum {
    return { sum: this.compTotalCancelled.sum, comp: this.compTotalCancelled.comp };
  }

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

  getLedger(): LedgerTotals & {
    held: number;
    dissipated: number;
    cancelled: number;
    cancelledByMeasure: Record<string, number>;
    maxImbalance: number;
  } {
    const globalDiff = compDiff4(
      this.compTotalInflow,
      this.compTotalAbsorbed,
      this.compTotalUnhandled,
      this.compTotalCancelled,
    );
    const excess = globalDiff < 0 ? -globalDiff : 0;
    if (excess > this.maxImbalance) this.maxImbalance = excess;

    const liveRunIds = new Set<number>(this.runs.keys());
    for (const ch of this.inChannels.values()) liveRunIds.add(ch.runId);
    for (const runId of this.openOutChannels.values()) liveRunIds.add(runId);

    const heldAcc = makeCompSum();
    for (const runId of liveRunIds) {
      const rHeld = this.getRunResidual(runId);
      if (rHeld > 0) compAdd(heldAcc, rHeld);
    }
    const rawHeld = Math.max(0, compValue(heldAcc));
    const held = globalDiff > 0 ? Math.min(rawHeld, globalDiff) : 0;
    const dissipated = globalDiff > held ? globalDiff - held : 0;

    return {
      inflow: cloneMeasureMap(this.ledger.inflow),
      absorbed: cloneMeasureMap(this.ledger.absorbed),
      unhandled: cloneMeasureMap(this.ledger.unhandled),
      diagnostics: this.ledger.diagnostics,
      held,
      dissipated,
      cancelled: compValue(this.compTotalCancelled),
      cancelledByMeasure: cloneMeasureMap(this.cancelledByMeasure),
      maxImbalance: this.maxImbalance,
    };
  }

  syncBrokenBarriers(): void {
    const broken = this.driver.drainBrokenBarriers();
    for (let i = 0; i < broken.length; i++) {
      this.brokenBarrierIds.add(broken[i]!);
    }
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

  pushEventThrottled(
    throttleKey: string,
    minInterval: number,
    ev: Omit<WorldEvent, 't'> & { t?: number },
  ): void {
    const now = ev.t ?? this.time;
    const last = this.eventCooldowns.get(throttleKey);
    if (last !== undefined && now - last < minInterval - 1e-9) return;
    this.eventCooldowns.set(throttleKey, now);
    if (this.eventCooldowns.size > 512) {
      for (const [k, t] of this.eventCooldowns) {
        if (now - t > 2.0) this.eventCooldowns.delete(k);
      }
    }
    this.pushEvent(ev);
  }

  pushPulse(pulse: ChannelPulse): void {
    this.pulses.push(pulse);
    if (this.pulses.length > MAX_PULSES) {
      this.pulses.splice(0, this.pulses.length - MAX_PULSES);
    }
    this.pulseEntries.push({ pulse, expiresAt: this.time + PULSE_TTL });
    if (this.pulseEntries.length > MAX_PULSES) {
      this.pulseEntries.splice(0, this.pulseEntries.length - MAX_PULSES);
    }
  }

  pushTransientBeam(
    runId: number,
    from: Vec3,
    to: Vec3,
    measure: string,
    width: number,
    ttl = 0.22,
    concept?: string,
  ): void {
    this.transientBeams.push({
      beam: {
        id: this.allocViewId(),
        run: runId,
        from: [from[0], from[1], from[2]],
        to: [to[0], to[1], to[2]],
        measure,
        width,
        ...(concept !== undefined ? { concept } : {}),
      },
      expiresAt: this.time + ttl,
    });
    if (this.transientBeams.length > MAX_TRANSIENT_BEAMS) {
      this.transientBeams.splice(0, this.transientBeams.length - MAX_TRANSIENT_BEAMS);
    }
  }

  pushTransientEmitter(
    runId: number,
    channelId: ChannelId,
    measure: string,
    locus: SpatialLocusData,
    ttl = 0.25,
  ): void {
    this.transientEmitters.push({
      emitter: {
        id: this.allocViewId(),
        run: runId,
        instance: 1,
        node: Number(channelId),
        pos: [locus.pos[0], locus.pos[1], locus.pos[2]],
        forward: [locus.forward[0], locus.forward[1], locus.forward[2]],
        ...(locus.entityId !== undefined ? { actorId: locus.entityId } : {}),
        radius: locusEffectiveRadius(locus),
        coneCos: coneCosOfShape(locus.shape),
        parts: [{ concept: measure, sign: 1 }],
        progress: 1,
        ...(locus.shape !== undefined ? { shape: locus.shape } : {}),
      },
      expiresAt: this.time + ttl,
    });
    if (this.transientEmitters.length > MAX_TRANSIENT_EMITTERS) {
      this.transientEmitters.splice(0, this.transientEmitters.length - MAX_TRANSIENT_EMITTERS);
    }
  }

  clearPulses(): void {
    this.pulses.length = 0;
    this.pulseEntries.length = 0;
  }

  getPulses(): ChannelPulse[] {
    return this.pulseEntries.map((e) => e.pulse);
  }

  drainPulses(): ChannelPulse[] {
    const out = this.pulseEntries.map((e) => e.pulse);
    this.pulseEntries.length = 0;
    this.pulses.length = 0;
    return out;
  }

  getRipples(): WorldRipple[] {
    return this.ripples.slice();
  }

  getEvents(): WorldEvent[] {
    return this.events.slice();
  }

  /**
   * Decays ripples, transient pulses, transient beams/emitters, advances `this.time += dt`,
   * drains broken barriers into `brokenBarrierIds`, and refreshes `this.view`.
   */
  stepVisuals(dt: number): void {
    if (dt > 0 && Number.isFinite(dt)) {
      this.time += dt;
    }
    this.syncBrokenBarriers();

    // Prune expired ripples
    let w = 0;
    for (let i = 0; i < this.ripples.length; i++) {
      const r = this.ripples[i]!;
      if (this.time - r.t <= r.ttl) {
        this.ripples[w++] = r;
      }
    }
    this.ripples.length = w;

    // Prune decayed pulses
    w = 0;
    for (let i = 0; i < this.pulseEntries.length; i++) {
      const e = this.pulseEntries[i]!;
      if (this.time <= e.expiresAt) {
        this.pulseEntries[w++] = e;
      }
    }
    this.pulseEntries.length = w;
    this.pulses.length = 0;
    for (let i = 0; i < this.pulseEntries.length; i++) {
      this.pulses.push(this.pulseEntries[i]!.pulse);
    }

    // Prune expired transient beams
    w = 0;
    for (let i = 0; i < this.transientBeams.length; i++) {
      const b = this.transientBeams[i]!;
      if (this.time <= b.expiresAt) {
        this.transientBeams[w++] = b;
      }
    }
    this.transientBeams.length = w;

    // Prune expired transient emitters
    w = 0;
    for (let i = 0; i < this.transientEmitters.length; i++) {
      const e = this.transientEmitters[i]!;
      if (this.time <= e.expiresAt) {
        this.transientEmitters[w++] = e;
      }
    }
    this.transientEmitters.length = w;

    this.refreshView();
  }

  /** Convenience method stepping driver physics and visuals together. */
  step(dt: number): void {
    if (dt > 0 && Number.isFinite(dt)) {
      this.driver.step(dt);
    }
    this.stepVisuals(dt);
  }

  /** Rebuilds `this.view` snapshot from all live channels and transient visuals. */
  refreshView(): void {
    const carriers: ViewCarrier[] = [];
    const emitters: ViewEmitter[] = [];
    const modifiers: ViewModifier[] = [];
    const gates: ViewGate[] = [];
    const beams: ViewBeam[] = [];
    const tethers: ViewTether[] = [];
    const waves: ViewWave[] = [];

    for (const p of this.projectiles.values()) {
      carriers.push({
        id: p.viewId,
        run: p.runId,
        instance: 1,
        node: Number(p.channelId),
        pos: [p.state.pos[0], p.state.pos[1], p.state.pos[2]],
        vel: [p.state.vel[0], p.state.vel[1], p.state.vel[2]],
        radius: Math.max(0.08, p.radius),
        trail: p.trail.map((pt) => [pt[0], pt[1], pt[2]] as Vec3),
        concept: 'projectile',
        measure: p.measure,
      });
    }

    for (const b of this.boomerangs.values()) {
      carriers.push({
        id: b.viewId,
        run: b.runId,
        instance: 1,
        node: Number(b.channelId),
        pos: [b.state.pos[0], b.state.pos[1], b.state.pos[2]],
        vel: [b.state.vel[0], b.state.vel[1], b.state.vel[2]],
        radius: Math.max(0.1, b.radius),
        trail: b.trail.map((pt) => [pt[0], pt[1], pt[2]] as Vec3),
        concept: 'boomerang',
        measure: b.measure,
      });
    }

    for (const o of this.orbits.values()) {
      carriers.push({
        id: o.viewId,
        run: o.runId,
        instance: 1,
        node: Number(o.channelId),
        pos: [o.state.pos[0], o.state.pos[1], o.state.pos[2]],
        vel: [o.state.vel[0], o.state.vel[1], o.state.vel[2]],
        radius: 0.18,
        trail: o.trail.map((pt) => [pt[0], pt[1], pt[2]] as Vec3),
        concept: 'orbit',
        measure: o.measure,
      });
    }

    for (const em of this.activeEmitters.values()) {
      emitters.push({
        id: em.viewId,
        run: em.runId,
        instance: 1,
        node: Number(em.channelId),
        pos: [em.locus.pos[0], em.locus.pos[1], em.locus.pos[2]],
        forward: [em.locus.forward[0], em.locus.forward[1], em.locus.forward[2]],
        ...(em.locus.entityId !== undefined ? { actorId: em.locus.entityId } : {}),
        radius: locusEffectiveRadius(em.locus),
        coneCos: coneCosOfShape(em.locus.shape),
        parts: [{ concept: em.measure, sign: 1 }],
        progress: em.progress,
        ...(em.locus.shape !== undefined ? { shape: em.locus.shape } : {}),
      });
    }
    for (let i = 0; i < this.transientEmitters.length; i++) {
      emitters.push(this.transientEmitters[i]!.emitter);
    }

    for (const bar of this.barriers.values()) {
      const refreshed = refreshCasterBoundLocus(this, this.driver, bar.locus);
      if (refreshed !== bar.locus) {
        bar.locus = refreshed;
        this.driver.updateBarrier(bar.driverChannelId, refreshed, bar.strength);
      }
      modifiers.push({
        id: bar.viewId,
        run: bar.runId,
        instance: 1,
        node: Number(bar.channelId),
        pos: [bar.locus.pos[0], bar.locus.pos[1], bar.locus.pos[2]],
        forward: [bar.locus.forward[0], bar.locus.forward[1], bar.locus.forward[2]],
        ...(bar.locus.entityId !== undefined ? { actorId: bar.locus.entityId } : {}),
        radius: locusEffectiveRadius(bar.locus, 1.5),
        coneCos: coneCosOfShape(bar.locus.shape),
        concept: 'barrier',
        measure: bar.measure,
        strength: bar.strength,
        ...(bar.locus.shape !== undefined ? { shape: bar.locus.shape } : {}),
      });
    }

    for (const fld of this.fields.values()) {
      const refreshed = refreshCasterBoundLocus(this, this.driver, fld.locus);
      if (refreshed !== fld.locus) {
        fld.locus = refreshed;
        this.driver.updateField(fld.driverChannelId, refreshed, fld.value);
      }
      modifiers.push({
        id: fld.viewId,
        run: fld.runId,
        instance: 1,
        node: Number(fld.channelId),
        pos: [fld.locus.pos[0], fld.locus.pos[1], fld.locus.pos[2]],
        forward: [fld.locus.forward[0], fld.locus.forward[1], fld.locus.forward[2]],
        ...(fld.locus.entityId !== undefined ? { actorId: fld.locus.entityId } : {}),
        radius: locusEffectiveRadius(fld.locus, 2.0),
        coneCos: coneCosOfShape(fld.locus.shape),
        concept: fld.kind,
        measure: fld.measure,
        strength: fld.value,
        ...(fld.locus.shape !== undefined ? { shape: fld.locus.shape } : {}),
      });
    }

    for (const h of this.holds.values()) {
      gates.push({
        id: h.viewId,
        run: h.runId,
        instance: 1,
        node: Number(h.channelId),
        pos: [h.locus.pos[0], h.locus.pos[1], h.locus.pos[2]],
        forward: [h.locus.forward[0], h.locus.forward[1], h.locus.forward[2]],
        ...(h.locus.entityId !== undefined ? { actorId: h.locus.entityId } : {}),
        radius: Math.max(0.6, locusEffectiveRadius(h.locus, 0.7)),
        coneCos: coneCosOfShape(h.locus.shape),
        trigger: 'hold',
        ready: clamp(h.elapsed / Math.max(1e-6, h.duration), 0, 1),
        ...(h.locus.shape !== undefined ? { shape: h.locus.shape } : {}),
      });
    }

    for (const pr of this.pulseRepeats.values()) {
      const refreshed = refreshCasterBoundLocus(this, this.driver, pr.locus);
      if (refreshed !== pr.locus) pr.locus = refreshed;
      gates.push({
        id: pr.viewId,
        run: pr.runId,
        instance: 1,
        node: Number(pr.channelId),
        pos: [pr.locus.pos[0], pr.locus.pos[1], pr.locus.pos[2]],
        forward: [pr.locus.forward[0], pr.locus.forward[1], pr.locus.forward[2]],
        ...(pr.locus.entityId !== undefined ? { actorId: pr.locus.entityId } : {}),
        radius: Math.max(0.6, locusEffectiveRadius(pr.locus, 0.7)),
        coneCos: coneCosOfShape(pr.locus.shape),
        trigger: 'pulse_repeat',
        ready: clamp(pr.firedCount / Math.max(1, pr.count), 0, 1),
        ...(pr.locus.shape !== undefined ? { shape: pr.locus.shape } : {}),
      });
    }

    for (const ch of this.chains.values()) {
      gates.push({
        id: ch.viewId,
        run: ch.runId,
        instance: 1,
        node: Number(ch.channelId),
        pos: [ch.curPos[0], ch.curPos[1], ch.curPos[2]],
        forward: [ch.curForward[0], ch.curForward[1], ch.curForward[2]],
        radius: ch.jumpRange,
        coneCos: -1,
        trigger: 'chain',
        ready: clamp(ch.hitLoci.length / Math.max(1, ch.maxHops), 0, 1),
      });
    }

    for (const s of this.sensors.values()) {
      const refreshed = refreshCasterBoundLocus(this, this.driver, s.locus);
      if (refreshed !== s.locus) s.locus = refreshed;
      gates.push({
        id: s.viewId,
        run: s.runId,
        instance: 1,
        node: Number(s.channelId),
        pos: [s.locus.pos[0], s.locus.pos[1], s.locus.pos[2]],
        forward: [s.locus.forward[0], s.locus.forward[1], s.locus.forward[2]],
        ...(s.locus.entityId !== undefined ? { actorId: s.locus.entityId } : {}),
        radius: locusEffectiveRadius(s.locus, 1.0),
        coneCos: coneCosOfShape(s.locus.shape),
        trigger: s.concept,
        ready: s.timeout > 0 ? clamp(s.elapsed / s.timeout, 0, 1) : 1,
        ...(s.locus.shape !== undefined ? { shape: s.locus.shape } : {}),
      });
    }

    for (const bm of this.beams.values()) {
      beams.push({
        id: bm.viewId,
        run: bm.runId,
        from: [bm.from[0], bm.from[1], bm.from[2]],
        to: [bm.to[0], bm.to[1], bm.to[2]],
        measure: bm.measure,
        width: Math.max(0.08, bm.radius * 2),
        concept: 'beam',
      });
    }
    for (let i = 0; i < this.transientBeams.length; i++) {
      beams.push(this.transientBeams[i]!.beam);
    }

    for (const t of this.tethers.values()) {
      const fromEnt = t.fromEntityId ? this.driver.getEntity(t.fromEntityId) : null;
      const toEnt = t.toEntityId ? this.driver.getEntity(t.toEntityId) : null;
      const from = fromEnt
        ? fromEnt.pos
        : t.followCasterFrom
          ? (this.getCasterPos() ?? t.fromPos)
          : t.fromPos;
      const to = toEnt ? toEnt.pos : t.toPos;
      tethers.push({
        id: t.viewId,
        run: t.runId,
        from: [from[0], from[1], from[2]],
        to: [to[0], to[1], to[2]],
        measure: t.measure,
      });
    }

    for (const wv of this.waves.values()) {
      waves.push({
        id: wv.viewId,
        run: wv.runId,
        pos: [wv.state.origin[0], wv.state.origin[1], wv.state.origin[2]],
        radius: wv.state.radius,
        measure: wv.measure,
      });
    }

    this.view.carriers = carriers;
    this.view.emitters = emitters;
    this.view.modifiers = modifiers;
    this.view.gates = gates;
    this.view.joins = [];
    this.view.beams = beams;
    this.view.tethers = tethers;
    this.view.waves = waves;
  }

  getView(): LiveWorldView {
    this.refreshView();
    return this.view;
  }

  /** Resets all session channels, ledgers, driver registrations, and telemetry cleanly. */
  reset(): void {
    for (const bar of this.barriers.values()) {
      this.driver.removeBarrier(bar.driverChannelId);
    }
    for (const fld of this.fields.values()) {
      this.driver.removeField(fld.driverChannelId);
    }
    for (const t of this.tethers.values()) {
      this.driver.removeTether(t.driverChannelId);
    }
    this.driver.drainBrokenBarriers();

    this.runs.clear();
    this.inChannels.clear();
    this.openOutChannels.clear();
    this.holds.clear();
    this.pulseRepeats.clear();
    this.projectiles.clear();
    this.beams.clear();
    this.boomerangs.clear();
    this.orbits.clear();
    this.chains.clear();
    this.waves.clear();
    this.barriers.clear();
    this.fields.clear();
    this.tethers.clear();
    this.sensors.clear();
    this.activeEmitters.clear();
    this.trailBanks.clear();
    this.brokenBarrierIds.clear();

    this.ripples.length = 0;
    this.events.length = 0;
    this.pulses.length = 0;
    this.pulseEntries.length = 0;
    this.transientBeams.length = 0;
    this.transientEmitters.length = 0;
    this.eventCooldowns.clear();

    this.ledger.inflow = makeMeasureMap();
    this.ledger.absorbed = makeMeasureMap();
    this.ledger.unhandled = makeMeasureMap();
    this.ledger.diagnostics = 0;
    for (const k of Object.keys(this.cancelledByMeasure)) {
      delete this.cancelledByMeasure[k];
    }
    this.runLedgers.clear();
    this.compCancelledByMeasure.clear();
    this.compTotalInflow.sum = 0;
    this.compTotalInflow.comp = 0;
    this.compTotalAbsorbed.sum = 0;
    this.compTotalAbsorbed.comp = 0;
    this.compTotalUnhandled.sum = 0;
    this.compTotalUnhandled.comp = 0;
    this.compTotalCancelled.sum = 0;
    this.compTotalCancelled.comp = 0;

    this.maxImbalance = 0;
    this.time = 0;
    this.activeRunId = 1;
    this.refreshView();
  }
}

export function createSpatialSession(
  driver: SpatialWorldDriver,
  lexicon: CompiledLexicon,
): SpatialWorldSession {
  return new SpatialWorldSession(driver, lexicon);
}

/* ========================================================================= */
/* 5. Measure supply, dissipation and shared channel accounting               */
/* ========================================================================= */

function makeSpatialInHandler(measure: string): InHandler<SpatialWorldSession> {
  return {
    open(world, info, openCtx) {
      const runId = runIdOf(world, info.sourceTag);
      const key = channelKey(runId, info.channelId);
      const entryCount = Math.max(1, info.entryCount);

      const run = world.runs.get(runId);
      let share = 0;
      let ticksLeft = 1;
      let castDuration = 0;
      if (run) {
        if (info.entryIndex === 0) {
          run.remainingForEntries = run.totalBudget;
        }
        if (info.entryIndex >= entryCount - 1) {
          share = Math.max(0, run.remainingForEntries);
          run.remainingForEntries = 0;
        } else {
          share = run.totalBudget / entryCount;
          run.remainingForEntries = Math.max(0, run.remainingForEntries - share);
        }
        ticksLeft = run.streamTicks;
        castDuration = run.castDuration;

        if (run.locus !== undefined) {
          const decoded = decodeLocus(info.inLocus);
          if (!isSpatialLocus(decoded)) {
            openCtx.setOutLocus(encodeLocus(run.locus));
          }
        }
      }

      if (!(share > 0)) {
        openCtx.close();
        return;
      }

      const isStream = ticksLeft > 1 || castDuration > 0;
      world.inChannels.set(key, {
        key,
        runId,
        channelId: info.channelId,
        measure,
        remaining: share,
        ticksLeft,
        perTick: ticksLeft > 1 ? share / ticksLeft : share,
        castDuration,
        initialShare: share,
        isStream,
      });
    },

    step(world, info, inCtx) {
      const runId = runIdOf(world, info.sourceTag);
      const key = channelKey(runId, info.channelId);
      const st = world.inChannels.get(key);
      if (!st || !(st.remaining > 1e-12)) {
        inCtx.close();
        return;
      }

      const budgetCap =
        Number.isFinite(info.budget) && info.budget >= 0 ? info.budget : Number.POSITIVE_INFINITY;
      let want: number;
      if (st.isStream) {
        if (st.ticksLeft > 1) {
          want = Math.min(st.remaining, st.perTick);
          st.ticksLeft--;
        } else if (st.castDuration > 0) {
          want = info.dTau > 0 ? Math.min(st.remaining, (st.initialShare / st.castDuration) * info.dTau) : 0;
        } else {
          want = st.remaining;
          st.ticksLeft = 0;
        }
      } else {
        want = st.remaining;
      }

      const supply = clampFinite(Math.min(want, budgetCap), 0, budgetCap);
      if (supply > 0) {
        inCtx.supply(supply);
        st.remaining = Math.max(0, st.remaining - supply);
        world.recordInflow(measure, supply, runId);
        world.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'in',
          measure,
          concept: null,
          amount: supply,
        });
      }

      if (st.remaining <= 1e-12) {
        st.remaining = 0;
        inCtx.close();
      }
    },

    close(world, info) {
      const runId = runIdOf(world, info.sourceTag);
      world.inChannels.delete(channelKey(runId, info.channelId));
    },
  };
}

function recordDissipation(
  world: SpatialWorldSession,
  info: OutChannelPulseInfo | OutChannelStreamInfo,
  measure: string,
  isStream: boolean,
): void {
  const runId = runIdOf(world, info.sourceTag);
  world.recordUnhandled(measure, info.budget, runId);
  world.pushPulse({
    channelId: Number(info.channelId),
    runId,
    kind: 'unhandled',
    measure,
    concept: null,
    amount: info.budget,
  });
  if (info.budget > (isStream ? 1e-3 : 1e-4)) {
    const loc = decodeSpatialLocus(
      info.outLocus.byteLength > 0 ? info.outLocus : info.inLocus,
      world.driver,
    );
    world.pushRipple({
      pos: loc.pos,
      radius: isStream ? 0.4 : 0.45,
      ttl: isStream ? 0.25 : 0.3,
      kind: 'rest',
      concept: 'unhandled',
    });
  }
}

function makeSpatialOutNoneHandler(measure: string): OutNoneHandler<SpatialWorldSession> {
  return {
    pulse: (world, info) => recordDissipation(world, info, measure, false),
    stream: (world, info) => recordDissipation(world, info, measure, true),
  };
}

interface SpatialChannel {
  world: SpatialWorldSession;
  driver: SpatialWorldDriver;
  runId: number;
  key: string;
  concept: AlchemyConceptName;
  measure: string;
}

interface SpatialBehavior {
  open?(
    channel: SpatialChannel,
    info: OutChannelOpenInfo,
    openCtx: ChannelOpenContext,
    inLoc: SpatialLocusData,
  ): void;
  pulse?(channel: SpatialChannel, info: OutChannelPulseInfo, outCtx: OutChannelContext): void;
  stream(channel: SpatialChannel, info: OutChannelStreamInfo, outCtx: OutChannelContext): void;
  close?(world: SpatialWorldSession, key: string, info?: OutChannelCloseInfo): void;
}

type MeasureName = (id: MeasureId) => string;

function makeSpatialOutHandler(
  concept: AlchemyConceptName,
  measureName: MeasureName,
  behavior: SpatialBehavior,
): OutConceptHandler<SpatialWorldSession> {
  function channel(
    world: SpatialWorldSession,
    info: { sourceTag: bigint; channelId: ChannelId; measureId: MeasureId },
  ): SpatialChannel {
    const runId = runIdOf(world, info.sourceTag);
    const key = channelKey(runId, info.channelId);
    return { world, driver: world.driver, runId, key, concept, measure: measureName(info.measureId) };
  }

  return {
    open(world, info, openCtx) {
      const ch = channel(world, info);
      const { runId, key, measure } = ch;
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'out-open',
        measure,
        concept,
        amount: 0,
      });
      world.openOutChannels.set(key, runId);
      behavior.open?.(ch, info, openCtx, decodeSpatialLocus(info.inLocus, world.driver));
    },
    pulse(world, info, outCtx) {
      if (!outCtx) return recordDissipation(world, info, measureName(info.measureId), false);
      // Sealed carriers advance only on stream ticks.
      if (!behavior.pulse) return outCtx.consume(0);
      behavior.pulse(channel(world, info), info, outCtx);
    },
    stream(world, info, outCtx) {
      if (!outCtx) return recordDissipation(world, info, measureName(info.measureId), true);
      behavior.stream(channel(world, info), info, outCtx);
    },
    close(world, info) {
      const { runId, key, measure } = channel(world, info);
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'close',
        measure,
        concept,
        amount: 0,
      });
      world.openOutChannels.delete(key);
      behavior.close?.(world, key, info);
    },
  };
}

// Operators report the forwarded budget. Physical actions report the actual
// absorption, or omit telemetry when no positive budget was offered.
interface SpatialActionInput extends SpatialChannel {
  channelId: ChannelId;
  params: readonly number[];
  budget: number;
  inLoc: SpatialLocusData;
  outCtx: OutChannelContext;
  isStream: boolean;
  dt: number;
}

type SpatialAction = (input: SpatialActionInput) => number | undefined;

function directAction(action: SpatialAction): SpatialBehavior {
  function deliver(
    ch: SpatialChannel,
    info: OutChannelPulseInfo | OutChannelStreamInfo,
    outCtx: OutChannelContext,
  ): void {
    const { world, runId, measure, concept } = ch;
    const { channelId, params, budget } = info;
    const isStream = 'dTau' in info;
    const amount = action({
      ...ch,
      channelId,
      params,
      budget,
      inLoc: decodeSpatialLocus(info.inLocus, ch.driver),
      outCtx,
      isStream,
      dt: isStream ? info.dTau : 0,
    });
    if (amount === undefined) return;
    world.pushPulse({
      channelId: Number(channelId),
      runId,
      kind: isStream ? 'stream' : 'pulse',
      measure,
      concept,
      amount,
    });
  }
  return { pulse: deliver, stream: deliver };
}

/* ========================================================================= */
/* 6. Locus operators, aiming and echoes                                     */
/* ========================================================================= */

type LocusTransform = (
  inLoc: SpatialLocusData,
  params: readonly number[],
  driver: SpatialWorldDriver,
  world: SpatialWorldSession,
) => SpatialLocusData;

function shaper(transform: LocusTransform): SpatialBehavior {
  return {
    ...directAction(({ inLoc, params, driver, world, outCtx, budget }) => {
      outCtx.setOutLocus(encodeLocus(transform(inLoc, params, driver, world)));
      outCtx.consume(0);
      return budget;
    }),
    // FLOW consumers need the transformed locus before the initial split.
    open({ driver, world }, info, openCtx, inLoc) {
      openCtx.setOutLocus(encodeLocus(transform(inLoc, info.params, driver, world)));
    },
  };
}

const areaPolygon = shaper((inLoc, params) => {
  const sides = Math.floor(paramAt(params, 0, 0));
  const radius = Math.max(0.2, paramAt(params, 1, 3.0));
  return withSpatialShape(inLoc, { kind: 'polygon', sides, radius });
});

const areaCone = shaper((inLoc, params) => {
  const halfAngle = clamp(paramAt(params, 0, 0.9), 0.05, Math.PI);
  const fullAngle = clamp(halfAngle * 2, 0.1, Math.PI * 2);
  const range = Math.max(0.5, paramAt(params, 1, 7.0));
  return withSpatialShape(inLoc, { kind: 'cone', angle: fullAngle, range });
});

const areaWall = shaper((inLoc, params) => {
  const width = Math.max(0.2, paramAt(params, 0, 5.0));
  const thickness = Math.max(0.1, paramAt(params, 1, 1.0));
  return withSpatialShape(inLoc, { kind: 'wall', width, thickness });
});

const areaRing = shaper((inLoc, params) => {
  const innerRadius = Math.max(0, paramAt(params, 0, 1.5));
  const outerRadius = Math.max(innerRadius + 0.05, paramAt(params, 1, 4.0));
  return withSpatialShape(inLoc, { kind: 'ring', innerRadius, outerRadius });
});

const bindCaster = shaper((inLoc, _params, driver, world) => {
  const caster =
    (inLoc.sourceId !== undefined ? driver.getEntity(inLoc.sourceId) : null) ??
    driver.getCasterEntity();
  if (caster) {
    const savedPairPos: Vec3 | undefined =
      distInDims(inLoc.pos, caster.pos, driver.defaultNormal, driver.dims) > 0.5
        ? [inLoc.pos[0], inLoc.pos[1], inLoc.pos[2]]
        : inLoc.pairPos;
    return makeSpatialLocusData(caster.pos, inLoc.forward, inLoc.normal, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      entityId: caster.id,
      sourceId: caster.id,
      ...(savedPairPos !== undefined ? { pairPos: savedPairPos } : {}),
      ...(inLoc.pairEntityId !== undefined ? { pairEntityId: inLoc.pairEntityId } : {}),
      tag: 'caster',
    });
  }
  const livePos = world.getCasterPos();
  if (!livePos) return inLoc;
  const savedPairPos: Vec3 | undefined =
    distInDims(inLoc.pos, livePos, driver.defaultNormal, driver.dims) > 0.5
      ? [inLoc.pos[0], inLoc.pos[1], inLoc.pos[2]]
      : inLoc.pairPos;
  return makeSpatialLocusData(livePos, inLoc.forward, inLoc.normal, {
    ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
    ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
    ...(savedPairPos !== undefined ? { pairPos: savedPairPos } : {}),
    ...(inLoc.pairEntityId !== undefined ? { pairEntityId: inLoc.pairEntityId } : {}),
    tag: 'caster',
  });
});

const bindSurface = shaper((inLoc, params, driver) => {
  const maxDrop = Math.max(0.5, paramAt(params, 0, 12));
  const projected = driver.projectToSurface(inLoc.pos, maxDrop);
  return makeSpatialLocusData(projected.pos, inLoc.forward, projected.normal, {
    ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
    ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
    ...(projected.tag !== undefined ? { tag: projected.tag } : { tag: 'surface' }),
  });
});

const splitEcho: SpatialAction = ({ world, measure, params, budget, inLoc, outCtx }) => {
  const count = Math.max(1, Math.floor(paramAt(params, 0, 3)));
  const decay = clamp(paramAt(params, 1, 0.65), 0.1, 0.95);
  outCtx.consume(0);
  if (budget > 0) {
    const encoded = encodeLocus(inLoc);
    const totalFraction = 0.9;
    const denom = 1 - Math.pow(decay, count);
    const rawWeights: number[] = [];
    for (let k = 0; k < count; k++) {
      const normalized = denom > 1e-12 ? ((1 - decay) * Math.pow(decay, k)) / denom : 1 / count;
      rawWeights.push(normalized * totalFraction);
    }
    const gains = makeExactWeightedGains(rawWeights, totalFraction);
    for (let i = 0; i < gains.length; i++) {
      outCtx.addMatch(encoded, gains[i]!);
    }
    world.pushRipple({
      pos: inLoc.pos,
      radius: Math.max(0.8, locusEffectiveRadius(inLoc, 0.8)),
      ttl: 0.35,
      kind: 'pulse',
      concept: measure,
      label: `echo x${count}`,
    });
  }
  return budget;
};

const scatter: SpatialAction = ({ world, driver, measure, params, budget, inLoc, outCtx }) => {
  const count = Math.max(1, Math.floor(paramAt(params, 0, 3)));
  const spreadAngle = paramAt(params, 1, 0.6);
  const forwardDist = Math.max(0, paramAt(params, 2, 0));
  const origin =
    forwardDist > 0 ? addScaled(inLoc.pos, inLoc.forward, forwardDist) : inLoc.pos;
  const dirs = scatterDirections(
    inLoc.forward,
    inLoc.normal,
    count,
    Math.abs(spreadAngle),
    driver.dims,
  );
  if (spreadAngle < 0) dirs.reverse();

  const outTag = inLoc.tag === 'pulse-burst' ? 'pulse-burst' : 'scatter';
  const stripFormationShape =
    dirs.length > 1 &&
    inLoc.shape !== undefined &&
    (inLoc.shape.kind === 'wall' ||
      (inLoc.shape.kind === 'polygon' &&
        Math.floor(inLoc.shape.sides) >= 3 &&
        Math.floor(inLoc.shape.sides) < 16));
  const originLoc = makeSpatialLocusData(origin, inLoc.forward, inLoc.normal, {
    ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : { shape: { kind: 'point' } }),
    ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
    tag: outTag,
  });
  outCtx.setOutLocus(encodeLocus(originLoc));
  outCtx.consume(0);
  if (dirs.length > 0) {
    const totalFraction = dirs.length > 1 ? 0.95 : 1.0;
    const gains = makeExactEqualGains(dirs.length, totalFraction);
    for (let i = 0; i < dirs.length; i++) {
      const fanned = makeSpatialLocusData(origin, dirs[i]!, inLoc.normal, {
        ...(stripFormationShape || inLoc.shape === undefined
          ? { shape: { kind: 'point' } }
          : { shape: inLoc.shape }),
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        tag: outTag,
      });
      outCtx.addMatch(encodeLocus(fanned), gains[i]!);
    }
    world.pushRipple({
      pos: origin,
      radius: 0.9,
      ttl: 0.3,
      kind: 'spawn',
      concept: measure,
      label: `scatter x${dirs.length}`,
    });
  }
  return budget;
};

// The same sweep previews the FLOW endpoint at open and resolves MATCH on delivery.
function traceRay(driver: SpatialWorldDriver, inLoc: SpatialLocusData, params: readonly number[]) {
  const maxRange = Math.max(0.5, paramAt(params, 0, 18));
  const endMiss = addScaled(inLoc.pos, inLoc.forward, maxRange);
  const ignore = inLoc.sourceId !== undefined ? [inLoc.sourceId] : undefined;
  const swept = sweepSpatialSegment(driver, inLoc.pos, endMiss, 0.05, ignore);
  const outLoc =
    swept && swept.hit
      ? makeSpatialLocusData(swept.pos, inLoc.forward, swept.normal, {
          ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
          ...(swept.entityId !== undefined ? { entityId: swept.entityId } : {}),
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          ...(swept.surfaceTag !== undefined ? { tag: swept.surfaceTag } : { tag: 'raycast' }),
        })
      : makeSpatialLocusData(endMiss, inLoc.forward, inLoc.normal, {
          ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: 'raycast-miss',
        });
  return { outLoc, hit: swept?.hit };
}

const raycast: SpatialBehavior = {
  open({ driver }, info, openCtx, inLoc) {
    openCtx.setOutLocus(encodeLocus(traceRay(driver, inLoc, info.params).outLoc));
  },
  ...directAction(({ world, driver, runId, measure, params, budget, inLoc, outCtx }) => {
    const { outLoc, hit } = traceRay(driver, inLoc, params);
    const enc = encodeLocus(outLoc);
    outCtx.consume(0);
    outCtx.setOutLocus(enc);
    if (hit) {
      outCtx.addMatch(enc, 1.0);
      world.pushTransientBeam(runId, inLoc.pos, outLoc.pos, measure, 0.12, 0.22, 'raycast');
      world.pushRipple({
        pos: outLoc.pos,
        radius: 0.75,
        ttl: 0.3,
        kind: 'contact',
        concept: measure,
        label: 'raycast',
      });
      world.pushEventThrottled(`ray:${runId}:${measure}`, 0.15, {
        run: runId,
        type: 'raycast',
        detail: `raycast(${measure}) hit ${outLoc.entityId ? `#${outLoc.entityId}` : outLoc.tag ?? 'surface'}`,
      });
    } else {
      world.pushTransientBeam(runId, inLoc.pos, outLoc.pos, measure, 0.08, 0.18, 'raycast');
    }
    return budget;
  }),
};

/* ========================================================================= */
/* 7. Material delivery, alchemy and kinematics                              */
/* ========================================================================= */

function emitter(action: SpatialAction): SpatialBehavior {
  const direct = directAction(action);
  return {
    pulse: direct.pulse,
    open({ world, key, runId, measure, concept }, info, openCtx, inLoc) {
      const rate = Math.max(0, paramAt(info.params, 0, 0));
      if (info.flowKind === FlowKind.CONTINUOUS && rate > 0) {
        setEffectiveBandwidth(openCtx, info.topologyBandwidth, rate);
      }
      if (info.flowKind === FlowKind.CONTINUOUS) {
        world.activeEmitters.set(key, {
          key,
          runId,
          channelId: info.channelId,
          viewId: world.allocViewId(),
          concept,
          measure,
          locus: inLoc,
          progress: 0,
        });
      }
    },
    stream(ch, info, outCtx) {
      const em = ch.world.activeEmitters.get(ch.key);
      if (em) {
        em.locus = decodeSpatialLocus(info.inLocus, ch.driver);
        em.progress = clamp(em.progress + info.dTau, 0, 1);
      }
      direct.stream(ch, info, outCtx);
    },
    close(world, key) {
      world.activeEmitters.delete(key);
    },
  };
}

type DeliveryRadius = (locus: SpatialLocusData) => number;

const manifestRadius: DeliveryRadius = (loc) => locusEffectiveRadius(loc, 0.9);

// Native dispatch selects the opening shape. A stream can subsequently move
// to a different shape, so always honor the current locus in that case.
const deliveryRadii: Record<SpatialLocusTag, DeliveryRadius> = {
  [SPATIAL_LOCUS_TAG.POINT]: (loc) =>
    !loc.shape || loc.shape.kind === 'point' ? 0.9 : manifestRadius(loc),
  [SPATIAL_LOCUS_TAG.POLYGON]: (loc) =>
    loc.shape?.kind === 'polygon' ? loc.shape.radius : manifestRadius(loc),
  [SPATIAL_LOCUS_TAG.CONE]: (loc) =>
    loc.shape?.kind === 'cone' ? loc.shape.range : manifestRadius(loc),
  [SPATIAL_LOCUS_TAG.WALL]: (loc) =>
    loc.shape?.kind === 'wall' ? loc.shape.width * 0.5 : manifestRadius(loc),
  [SPATIAL_LOCUS_TAG.RING]: (loc) =>
    loc.shape?.kind === 'ring' ? loc.shape.outerRadius : manifestRadius(loc),
};

function manifest(radius: DeliveryRadius): SpatialBehavior {
  const base = emitter(
    ({ world, driver, key, runId, channelId, measure, budget, inLoc, outCtx, isStream, dt }) => {
      if (!(budget > 0)) {
        outCtx.consume(0);
        return;
      }
      // Skip open-air beam miss-tip surface spills (`tag === 'beam'` with no hit entity).
      if (isStream && inLoc.tag === 'beam' && inLoc.entityId === undefined) {
        outCtx.consume(0);
        return 0;
      }

      const isCarrierTrail =
        isStream && (inLoc.tag === 'projectile' || inLoc.tag === 'boomerang');
      const deliveryLoc =
        isCarrierTrail && HAZARDOUS_TRAIL_MEASURES.has(measure)
          ? makeSpatialLocusData(
              safeCarrierTrailPos(
                driver,
                inLoc.pos,
                inLoc.forward,
                inLoc.sourceId,
                measure === 'gunpowder' ? 6.5 : 3.7,
              ),
              inLoc.forward,
              inLoc.normal,
              {
                ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
                ...(inLoc.entityId !== undefined ? { entityId: inLoc.entityId } : {}),
                ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
                ...(inLoc.tag !== undefined ? { tag: inLoc.tag } : {}),
              },
            )
          : inLoc;

      const isFlyingTrailTag =
        inLoc.tag === 'projectile' || inLoc.tag === 'boomerang' || inLoc.tag === 'orbit';
      const isHitTrailTag =
        inLoc.tag === 'impact' ||
        inLoc.tag === 'bounce' ||
        inLoc.tag === 'pierce' ||
        inLoc.tag === 'boomerang-hit' ||
        inLoc.tag === 'orbit-hit';
      const bankKey = `${runId}:${measure}`;
      const existingBank = world.trailBanks.get(bankKey);
      const bankThreshold = driver.name === 'rpg' ? 3.5 : TRAIL_BANK_THRESHOLD;
      const shouldBankTrail =
        isStream &&
        driver.nativeMeasures.has(measure) &&
        TRAIL_BANK_DRIVERS.has(driver.name) &&
        TRAIL_BANK_MEASURES.has(measure) &&
        (isFlyingTrailTag || (isHitTrailTag && existingBank !== undefined));

      if (shouldBankTrail) {
        const prevBanked = existingBank ? existingBank.amount : 0;
        const total = prevBanked + budget;
        if (total < bankThreshold) {
          const activeChannels = existingBank?.activeChannels ?? new Set<string>();
          activeChannels.add(key);
          world.trailBanks.set(bankKey, {
            amount: total,
            measure,
            runId,
            locus: deliveryLoc,
            dt,
            activeChannels,
          });
          outCtx.consume(budget);
          world.recordAbsorbed(measure, budget, runId);
          outCtx.setOutLocus(encodeLocus(deliveryLoc));
          return budget;
        }
        world.trailBanks.delete(bankKey);
        const res = driver.applyManifest(deliveryLoc, measure, total, true, dt);
        const worldAbsorbed = clampFinite(res.absorbed, 0, total);
        let consumeNow: number;
        if (worldAbsorbed >= prevBanked) {
          consumeNow = clampFinite(worldAbsorbed - prevBanked, 0, budget);
        } else {
          consumeNow = 0;
          const unspentBank = prevBanked - worldAbsorbed;
          if (unspentBank > 1e-6) {
            const activeChannels = existingBank?.activeChannels ?? new Set<string>();
            activeChannels.add(key);
            world.trailBanks.set(bankKey, {
              amount: unspentBank,
              measure,
              runId,
              locus: deliveryLoc,
              dt,
              activeChannels,
            });
          }
        }
        outCtx.consume(consumeNow);
        world.recordAbsorbed(measure, consumeNow, runId);

        const hitPos = isFiniteVec(res.hitPos) ? res.hitPos : deliveryLoc.pos;
        const outLoc = makeSpatialLocusData(hitPos, deliveryLoc.forward, deliveryLoc.normal, {
          ...(deliveryLoc.shape !== undefined ? { shape: deliveryLoc.shape } : {}),
          ...(res.hitEntityId !== undefined
            ? { entityId: res.hitEntityId }
            : deliveryLoc.entityId !== undefined
              ? { entityId: deliveryLoc.entityId }
              : {}),
          ...(deliveryLoc.sourceId !== undefined ? { sourceId: deliveryLoc.sourceId } : {}),
          tag: 'manifest',
        });
        outCtx.setOutLocus(encodeLocus(outLoc));

        if (worldAbsorbed > 1e-6) {
          world.pushRipple({
            pos: hitPos,
            radius: Math.max(0.6, radius(deliveryLoc)),
            ttl: 0.25,
            kind: 'emit',
            concept: measure,
            sign: 1,
          });
          world.pushEventThrottled(`manifest:${runId}:${measure}`, 0.3, {
            run: runId,
            type: 'manifest',
            detail: `manifest(${measure}) trail=${worldAbsorbed.toFixed(1)}`,
          });
        }
        return consumeNow;
      }

      const res = driver.applyManifest(deliveryLoc, measure, budget, isStream, dt);
      const absorbed = clampFinite(res.absorbed, 0, budget);
      outCtx.consume(absorbed);
      world.recordAbsorbed(measure, absorbed, runId);

      const hitPos = isFiniteVec(res.hitPos) ? res.hitPos : deliveryLoc.pos;
      const outLoc = makeSpatialLocusData(hitPos, inLoc.forward, inLoc.normal, {
        ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
        ...(res.hitEntityId !== undefined
          ? { entityId: res.hitEntityId }
          : inLoc.entityId !== undefined
            ? { entityId: inLoc.entityId }
            : {}),
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        tag: 'manifest',
      });
      outCtx.setOutLocus(encodeLocus(outLoc));

      if (absorbed > 1e-6) {
        world.pushRipple({
          pos: hitPos,
          radius: Math.max(0.6, radius(inLoc)),
          ttl: isStream ? 0.25 : 0.45,
          kind: 'emit',
          concept: measure,
          sign: 1,
        });
        if (!isStream) {
          world.pushTransientEmitter(runId, channelId, measure, inLoc, 0.28);
        }
        world.pushEventThrottled(`manifest:${runId}:${measure}`, isStream ? 0.3 : 0.12, {
          run: runId,
          type: 'manifest',
          detail: `manifest(${measure}) absorbed=${absorbed.toFixed(1)}${res.hitEntityId ? ` on #${res.hitEntityId}` : ''}`,
        });
      }
      return absorbed;
    },
  );
  return {
    ...base,
    close(world, key, info) {
      base.close?.(world, key, info);
      for (const [bankKey, bank] of world.trailBanks) {
        if (!bank.activeChannels.delete(key)) continue;
        if (bank.activeChannels.size > 0) continue;
        world.trailBanks.delete(bankKey);
        if (bank.amount > 1e-6 && info?.reason !== CloseReason.CANCELLED) {
          const res = world.driver.applyManifest(bank.locus, bank.measure, bank.amount, false, 0);
          if (res.absorbed > 1e-6) {
            const hitPos = isFiniteVec(res.hitPos) ? res.hitPos : bank.locus.pos;
            world.pushRipple({
              pos: hitPos,
              radius: Math.max(0.6, radius(bank.locus)),
              ttl: 0.3,
              kind: 'emit',
              concept: bank.measure,
              sign: 1,
            });
          }
        }
      }
    },
  };
}

function refreshCasterBoundLocus(
  world: SpatialWorldSession,
  driver: SpatialWorldDriver,
  loc: SpatialLocusData,
): SpatialLocusData {
  let livePos: Vec3 | null = null;
  if (loc.entityId !== undefined) {
    const ent = driver.getEntity(loc.entityId);
    if (ent) livePos = ent.pos;
  }
  const casterBound =
    loc.tag === 'caster' ||
    (loc.entityId !== undefined && loc.sourceId !== undefined && loc.entityId === loc.sourceId);
  if (!livePos && casterBound) {
    livePos = world.getCasterPos();
  }
  if (!livePos) return loc;
  if (
    Math.abs(livePos[0] - loc.pos[0]) <= 1e-9 &&
    Math.abs(livePos[1] - loc.pos[1]) <= 1e-9 &&
    Math.abs(livePos[2] - loc.pos[2]) <= 1e-9
  ) {
    return loc;
  }
  return makeSpatialLocusData(livePos, loc.forward, loc.normal, {
    ...(loc.shape !== undefined ? { shape: loc.shape } : {}),
    ...(loc.entityId !== undefined ? { entityId: loc.entityId } : {}),
    ...(loc.sourceId !== undefined ? { sourceId: loc.sourceId } : {}),
    ...(loc.pairPos !== undefined ? { pairPos: loc.pairPos } : {}),
    ...(loc.pairEntityId !== undefined ? { pairEntityId: loc.pairEntityId } : {}),
    ...(loc.tag !== undefined ? { tag: loc.tag } : {}),
  });
}

interface CarrierFieldInfluence {
  thrust: number;
  drag: number;
  gravityScale: number;
  accel: Vec3;
  timeScale: number;
}

function sampleActiveFieldsForCarrier(
  world: SpatialWorldSession,
  driver: SpatialWorldDriver,
  pos: Vec3,
  carrierRunId: number,
  carrierRadius: number,
): CarrierFieldInfluence {
  let thrust = 0;
  let drag = 0;
  let gravityScale = 1;
  let ax = 0;
  let ay = 0;
  let az = 0;
  let timeScale = 1;

  if (world.fields.size === 0) {
    return { thrust, drag, gravityScale, accel: ZERO, timeScale };
  }

  const nrm = norm(driver.defaultNormal, [0, 0, 1]);
  for (const fld of world.fields.values()) {
    const loc = refreshCasterBoundLocus(world, driver, fld.locus);
    const hit = pointInSpatialLocus(pos, loc, driver.dims, carrierRadius);
    if (!hit.inside) continue;
    const w = clamp(hit.falloff, 0.2, 1);
    const isOwnTrailingField =
      fld.runId === carrierRunId &&
      (loc.tag === 'projectile' || loc.tag === 'boomerang');

    switch (fld.kind) {
      case 'accelerate': {
        const factor = clamp(fld.value, 1.05, 5);
        thrust += Math.log(factor) * 1.5 * w;
        timeScale *= 1 + (factor - 1) * 0.45 * w;
        break;
      }
      case 'damp': {
        const factor = clamp(fld.value, 0.05, 0.95);
        drag += -Math.log(factor) * (0.4 + 0.6 * w);
        timeScale *= clamp(1 - (1 - factor) * 0.65 * w, 0.2, 1);
        break;
      }
      case 'anchor': {
        if (isOwnTrailingField) break;
        const brake = clamp(fld.value * 0.14, 1.5, 16) * (0.4 + 0.6 * w);
        drag += brake;
        timeScale *= clamp(1 / (1 + fld.value * 0.06 * w), 0.12, 1);
        break;
      }
      case 'levitate': {
        gravityScale -= clamp(fld.value / 9.81, 0.1, 2.5) * (0.4 + 0.6 * w);
        break;
      }
      case 'attract':
      case 'repel':
      case 'vortex': {
        if (isOwnTrailingField) break;
        const toCenter = flattenVec(sub(loc.pos, pos), nrm, driver.dims);
        const d = len(toCenter);
        const accelMag = clamp(fld.value * 0.45, 0.5, 65) * (0.35 + 0.65 * w);
        if (fld.kind === 'attract') {
          if (d > 0.15) {
            const dir = scale(toCenter, accelMag / d);
            ax += dir[0];
            ay += dir[1];
            az += dir[2];
          }
        } else if (fld.kind === 'repel') {
          const away =
            d > 0.15
              ? scale(toCenter, -1 / d)
              : norm(flattenVec(loc.forward, nrm, driver.dims), [1, 0, 0]);
          ax += away[0] * accelMag;
          ay += away[1] * accelMag;
          az += away[2] * accelMag;
        } else if (d > 0.15) {
          const radDir = scale(toCenter, 1 / d);
          const tang = makeSpatialFrame(radDir, nrm, driver.dims).side;
          ax += tang[0] * accelMag * 0.9 + radDir[0] * accelMag * 0.35;
          ay += tang[1] * accelMag * 0.9 + radDir[1] * accelMag * 0.35;
          az += tang[2] * accelMag * 0.9 + radDir[2] * accelMag * 0.35;
        }
        break;
      }
      default:
        break;
    }
  }

  return {
    thrust: clamp(thrust, 0, 6),
    drag: clamp(drag, 0, 18),
    gravityScale: clamp(gravityScale, -1.5, 1.5),
    accel: flattenVec([ax, ay, az], nrm, driver.dims),
    timeScale: clamp(timeScale, 0.15, 2.5),
  };
}

function findNextTerrainChainHop(
  driver: SpatialWorldDriver,
  curPos: Vec3,
  curForward: Vec3,
  curNormal: Vec3,
  jumpRange: number,
  visitedPoints: readonly Vec3[],
): { pos: Vec3; normal: Vec3; tag: string } | null {
  const nrm = norm(driver.defaultNormal, [0, 0, 1]);
  const bounds = driver.getBounds();
  const minSep = visitedPoints.length === 0 ? 0.25 : 1.05;

  const isTooClose = (p: Vec3): boolean => {
    for (let i = 0; i < visitedPoints.length; i++) {
      if (distInDims(p, visitedPoints[i]!, nrm, driver.dims) < minSep) return true;
    }
    return false;
  };

  let best: { pos: Vec3; normal: Vec3; tag: string; score: number } | null = null;
  const consider = (pos: Vec3, normal: Vec3, tag: string | undefined): void => {
    if (!isFiniteVec(pos)) return;
    const cleanTag = tag ?? 'surface';
    if (cleanTag === 'boundary' || cleanTag === 'air') return;
    if (isOnOuterBoundary(pos, bounds, driver.dims, 0.08)) return;
    const d = distInDims(curPos, pos, nrm, driver.dims);
    if (d > jumpRange + 0.15) return;
    if (visitedPoints.length > 0 && d < 0.85) return;
    if (isTooClose(pos)) return;

    const dir = d > 1e-4 ? norm(flattenVec(sub(pos, curPos), nrm, driver.dims), curForward) : curForward;
    const forwardAlign = dot(dir, norm(flattenVec(curForward, nrm, driver.dims), [1, 0, 0]));
    const conductiveBonus = CONDUCTIVE_SURFACE_TAGS.has(cleanTag)
      ? cleanTag === 'metal' || cleanTag === 'water' || cleanTag === 'gunpowder' || cleanTag === 'acid'
        ? 120
        : 95
      : 0;
    const score = conductiveBonus + forwardAlign * 3.0 - d * 0.65;
    if (!best || score > best.score) {
      best = {
        pos: [pos[0], pos[1], pos[2]],
        normal: norm(normal, curNormal),
        tag: cleanTag,
        score,
      };
    }
  };

  // 1. Radial raycast fan (offset slightly off the current surface so consecutive hops leap cleanly)
  const rayDirs = scatterDirections(curForward, curNormal, 12, Math.PI * 2, driver.dims);
  const upDir = norm(isFiniteVec(driver.up) ? driver.up : [0, 1, 0], [0, 1, 0]);
  const liftedOrigin = visitedPoints.length > 0 ? addScaled(curPos, upDir, 0.35) : curPos;
  for (let i = 0; i < rayDirs.length; i++) {
    const dir = rayDirs[i]!;
    const origin = visitedPoints.length > 0 ? addScaled(liftedOrigin, dir, 0.35) : curPos;
    const maxR = Math.max(0.5, jumpRange - (visitedPoints.length > 0 ? 0.35 : 0));
    const res = driver.raycast(origin, dir, maxR);
    if (res.hit && isFiniteVec(res.pos)) {
      consider(res.pos, res.normal, res.surfaceTag);
    }
  }

  // 2. Surface-hugging horizontal probes (finds adjacent water/metal/gunpowder cells along pools & bridges)
  const frame = makeSpatialFrame(curForward, curNormal, driver.dims);
  const probeDirs: Vec3[] = [
    frame.forward,
    norm(addScaled(frame.forward, frame.side, 0.6), frame.forward),
    norm(addScaled(frame.forward, frame.side, -0.6), frame.forward),
    frame.side,
    scale(frame.side, -1),
    scale(frame.forward, -1),
  ];
  const probeSteps = [1.5, Math.min(jumpRange * 0.5, 3.0), Math.min(jumpRange * 0.85, 5.0)];
  for (let i = 0; i < probeDirs.length; i++) {
    const pDir = probeDirs[i]!;
    for (let j = 0; j < probeSteps.length; j++) {
      const stepDist = probeSteps[j]!;
      if (stepDist > jumpRange) continue;
      const probePt = addScaled(addScaled(curPos, upDir, 0.6), pDir, stepDist);
      const proj = driver.projectToSurface(probePt, Math.min(jumpRange, 8));
      consider(proj.pos, proj.normal, proj.tag);
    }
  }

  // 3. Direct drop on hop 0 if curPos hovers above terrain within jumpRange
  if (visitedPoints.length === 0 && !best) {
    const below = driver.projectToSurface(curPos, jumpRange);
    consider(below.pos, below.normal, below.tag);
  }

  return best;
}

function refreshLocusPosition(
  driver: SpatialWorldDriver,
  loc: SpatialLocusData,
  origin?: Vec3,
): SpatialLocusData | null {
  if (loc.entityId === undefined) return loc;
  const live = driver.getEntity(loc.entityId);
  if (!live) return null;
  const fwd = origin ? norm(sub(live.pos, origin), loc.forward) : loc.forward;
  return makeSpatialLocusData(live.pos, fwd, loc.normal, {
    ...(loc.shape !== undefined ? { shape: loc.shape } : {}),
    entityId: live.id,
    ...(loc.sourceId !== undefined ? { sourceId: loc.sourceId } : {}),
    ...(loc.pairPos !== undefined ? { pairPos: loc.pairPos } : {}),
    ...(loc.pairEntityId !== undefined ? { pairEntityId: loc.pairEntityId } : {}),
    ...(loc.tag !== undefined ? { tag: loc.tag } : {}),
  });
}

function neutralizeLiveCarriers(
  world: SpatialWorldSession,
  inLoc: SpatialLocusData,
  measure: string,
  budget: number,
  mode: 'transmute' | 'dispel',
  runId: number,
): { absorbed: number; count: number; hitPos: Vec3 } {
  let rem = budget;
  let absorbed = 0;
  let count = 0;
  let hitPos: Vec3 = inLoc.pos;
  const unitCost = mode === 'transmute' ? 28 : 24;

  const tryCarrier = (
    carrier: ProjectileChannelState | BoomerangChannelState,
  ): void => {
    if (rem <= 1e-6) return;
    if (carrier.runId === runId) return;
    if (mode === 'transmute' ? carrier.transmuted : carrier.dispelled) return;
    const test = pointInSpatialLocus(
      carrier.state.pos,
      inLoc,
      world.driver.dims,
      Math.max(0.6, carrier.radius + 0.8),
    );
    if (!test.inside) return;

    carrier.neutralized = true;
    carrier.hitLoci.length = 0;
    if (mode === 'transmute') {
      carrier.transmuted = true;
    } else {
      carrier.dispelled = true;
    }

    const cost = Math.min(rem, unitCost);
    if (mode === 'transmute') {
      const splashLoc = makeSpatialLocusData(
        carrier.state.pos,
        carrier.state.forward,
        carrier.state.normal,
        {
          shape: { kind: 'point' },
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: 'transmute',
        },
      );
      world.driver.applyManifest(splashLoc, measure, Math.min(cost, 18), false, 0);
    }

    absorbed += cost;
    rem -= cost;
    count++;
    hitPos = [carrier.state.pos[0], carrier.state.pos[1], carrier.state.pos[2]];
    world.pushRipple({
      pos: hitPos,
      radius: 0.9,
      ttl: 0.4,
      kind: mode === 'transmute' ? 'modulate' : 'fire',
      concept: measure,
      label: mode === 'transmute' ? `transmute:${measure}` : 'dispel:projectile',
    });
  };

  for (const proj of world.projectiles.values()) tryCarrier(proj);
  for (const boom of world.boomerangs.values()) tryCarrier(boom);
  return { absorbed: clampFinite(absorbed, 0, budget), count, hitPos };
}

const transmute: SpatialAction = ({ world, driver, runId, measure, budget, inLoc, outCtx }) => {
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  const carrierRes = neutralizeLiveCarriers(world, inLoc, measure, budget, 'transmute', runId);
  const remBudget = Math.max(0, budget - carrierRes.absorbed);
  const res =
    remBudget > 1e-6
      ? driver.applyTransmute(inLoc, measure, remBudget)
      : { absorbed: 0, converted: 0, hitPos: carrierRes.hitPos };
  const absorbed = clampFinite(carrierRes.absorbed + res.absorbed, 0, budget);
  const converted = carrierRes.count + res.converted;
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);
  const hitPos =
    carrierRes.count > 0
      ? carrierRes.hitPos
      : isFiniteVec(res.hitPos)
        ? res.hitPos
        : inLoc.pos;
  if (converted > 0 || absorbed > 1e-6) {
    world.pushRipple({
      pos: hitPos,
      radius: Math.max(0.7, locusEffectiveRadius(inLoc, 1.0)),
      ttl: 0.45,
      kind: 'modulate',
      concept: measure,
      label: `transmute:${measure}`,
    });
    world.pushEvent({
      run: runId,
      type: 'transmute',
      detail: `transmute(${measure}) converted=${converted.toFixed(1)} absorbed=${absorbed.toFixed(2)}`,
    });
  }
  return absorbed;
};

const excavate: SpatialAction = ({
  world,
  driver,
  runId,
  measure,
  params,
  budget,
  inLoc,
  outCtx,
}) => {
  const hardness = Math.max(0.1, paramAt(params, 0, 2.0));
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  // Reserve 25% honest residual capacity so downstream MATCH/REST payloads receive flux on success.
  const workBudget = budget * 0.75;
  const res = driver.applyExcavate(inLoc, measure, workBudget, hardness);
  const absorbed = clampFinite(res.absorbed, 0, workBudget);
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);
  const hitPos = isFiniteVec(res.hitPos) ? res.hitPos : inLoc.pos;
  if (res.carved > 0) {
    const hitLoc = makeSpatialLocusData(hitPos, inLoc.forward, inLoc.normal, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      tag: 'excavate',
    });
    const enc = encodeLocus(hitLoc);
    outCtx.setOutLocus(enc);
    outCtx.addMatch(enc, 0.75);
    world.pushRipple({
      pos: hitPos,
      radius: Math.max(0.8, locusEffectiveRadius(inLoc, 1.0)),
      ttl: 0.45,
      kind: 'contact',
      concept: measure,
      label: 'excavate',
    });
    world.pushEvent({
      run: runId,
      type: 'excavate',
      detail: `excavate(${measure}) carved=${res.carved.toFixed(1)}`,
    });
  }
  return absorbed;
};

const dispel: SpatialAction = ({
  world,
  driver,
  runId,
  measure,
  params,
  budget,
  inLoc,
  outCtx,
}) => {
  const strength = Math.max(0.1, paramAt(params, 0, 10));
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  const carrierRes = neutralizeLiveCarriers(world, inLoc, measure, budget, 'dispel', runId);
  const remBudget = Math.max(0, budget - carrierRes.absorbed);
  const res =
    remBudget > 1e-6
      ? driver.applyDispel(inLoc, measure, remBudget, strength)
      : { absorbed: 0, dispelled: 0, hitPos: carrierRes.hitPos };
  const absorbed = clampFinite(carrierRes.absorbed + res.absorbed, 0, budget);
  const dispelled = carrierRes.count + res.dispelled;
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);
  const hitPos =
    carrierRes.count > 0
      ? carrierRes.hitPos
      : isFiniteVec(res.hitPos)
        ? res.hitPos
        : inLoc.pos;
  if (dispelled > 0) {
    const hitLoc = makeSpatialLocusData(hitPos, inLoc.forward, inLoc.normal, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      tag: 'dispel',
    });
    const enc = encodeLocus(hitLoc);
    outCtx.setOutLocus(enc);
    outCtx.addMatch(enc, 1.0);
    world.pushRipple({
      pos: hitPos,
      radius: Math.max(1.0, locusEffectiveRadius(inLoc, 1.4)),
      ttl: 0.45,
      kind: 'fire',
      concept: measure,
      label: 'dispel',
    });
    world.pushEvent({
      run: runId,
      type: 'dispel',
      detail: `dispel(${measure}) cleared=${dispelled}`,
    });
  }
  return absorbed;
};

const imbue: SpatialAction = ({
  world,
  driver,
  runId,
  measure,
  params,
  budget,
  inLoc,
  outCtx,
}) => {
  const duration = Math.max(0.5, paramAt(params, 0, 6));
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  const res = driver.applyImbue(inLoc, measure, budget, duration);
  const absorbed = clampFinite(res.absorbed, 0, budget);
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);
  const hitPos = isFiniteVec(res.hitPos) ? res.hitPos : inLoc.pos;
  if (res.count > 0) {
    const hitLoc = makeSpatialLocusData(hitPos, inLoc.forward, inLoc.normal, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      ...(res.hitEntityId !== undefined ? { entityId: res.hitEntityId } : {}),
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      tag: `imbue:${measure}`,
    });
    const enc = encodeLocus(hitLoc);
    outCtx.setOutLocus(enc);
    outCtx.addMatch(enc, 1.0);
    world.pushRipple({
      pos: hitPos,
      radius: Math.max(0.75, locusEffectiveRadius(inLoc, 1.0)),
      ttl: 0.45,
      kind: 'modulate',
      concept: measure,
      label: `imbue:${measure}`,
    });
    world.pushEventThrottled(`imbue:${runId}:${measure}`, 0.2, {
      run: runId,
      type: 'imbue',
      detail: `imbue(${measure}) count=${res.count} absorbed=${absorbed.toFixed(1)}`,
    });
  }
  return absorbed;
};

const catalyze: SpatialAction = ({
  world,
  driver,
  runId,
  measure,
  params,
  budget,
  inLoc,
  outCtx,
}) => {
  const boost = Math.max(0.5, paramAt(params, 0, 2));
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  const res = driver.applyCatalyze(inLoc, measure, budget, boost);
  const absorbed = clampFinite(res.absorbed, 0, budget);
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);
  const hitPos = isFiniteVec(res.hitPos) ? res.hitPos : inLoc.pos;
  if (res.reactions > 0) {
    const hitLoc = makeSpatialLocusData(hitPos, inLoc.forward, inLoc.normal, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      tag: 'catalyze',
    });
    const enc = encodeLocus(hitLoc);
    outCtx.setOutLocus(enc);
    outCtx.addMatch(enc, 1.0);
    world.pushRipple({
      pos: hitPos,
      radius: Math.max(1.0, locusEffectiveRadius(inLoc, 1.4)),
      ttl: 0.5,
      kind: 'fire',
      concept: measure,
      label: `catalyze x${res.reactions}`,
    });
    world.pushEventThrottled(`cat:${runId}:${measure}`, 0.15, {
      run: runId,
      type: 'catalyze',
      detail: `catalyze(${measure}) rx=${res.reactions} absorbed=${absorbed.toFixed(1)}`,
    });
  }
  return absorbed;
};

const distill: SpatialAction = ({
  world,
  driver,
  runId,
  measure,
  params,
  budget,
  inLoc,
  outCtx,
}) => {
  const purity = Math.max(0.1, paramAt(params, 0, 1.5));
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  const res = driver.applyDistill(inLoc, measure, budget, purity);
  const absorbed = clampFinite(res.absorbed, 0, budget);
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);
  const hitPos = isFiniteVec(res.hitPos) ? res.hitPos : inLoc.pos;
  if (res.refined > 0 || absorbed > 1e-6) {
    world.pushRipple({
      pos: hitPos,
      radius: Math.max(0.75, locusEffectiveRadius(inLoc, 1.0)),
      ttl: 0.4,
      kind: 'modulate',
      concept: measure,
      label: 'distill',
    });
    world.pushEventThrottled(`distill:${runId}:${measure}`, 0.2, {
      run: runId,
      type: 'distill',
      detail: `distill(${measure}) refined=${res.refined.toFixed(1)} absorbed=${absorbed.toFixed(1)}`,
    });
  }
  return absorbed;
};

const alloy: SpatialAction = ({
  world,
  driver,
  runId,
  measure,
  params,
  budget,
  inLoc,
  outCtx,
}) => {
  const temper = Math.max(0.5, paramAt(params, 0, 2));
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  const res = driver.applyAlloy(inLoc, measure, budget, temper);
  const absorbed = clampFinite(res.absorbed, 0, budget);
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);
  const hitPos = isFiniteVec(res.hitPos) ? res.hitPos : inLoc.pos;
  if (res.hardened > 0 || absorbed > 1e-6) {
    world.pushRipple({
      pos: hitPos,
      radius: Math.max(0.75, locusEffectiveRadius(inLoc, 1.0)),
      ttl: 0.4,
      kind: 'modulate',
      concept: measure,
      label: 'alloy',
    });
    world.pushEventThrottled(`alloy:${runId}:${measure}`, 0.2, {
      run: runId,
      type: 'alloy',
      detail: `alloy(${measure}) hardened=${res.hardened.toFixed(1)} absorbed=${absorbed.toFixed(1)}`,
    });
  }
  return absorbed;
};

function clampVirtualCasterPos(
  driver: SpatialWorldDriver,
  pos: Vec3,
): Vec3 {
  const bounds = driver.getBounds();
  const mx = Math.min(0.5, Math.max(0, (bounds.max[0] - bounds.min[0]) * 0.25));
  const my = Math.min(0.5, Math.max(0, (bounds.max[1] - bounds.min[1]) * 0.25));
  const x = clamp(pos[0], bounds.min[0] + mx, bounds.max[0] - mx);
  const y = clamp(pos[1], bounds.min[1] + my, bounds.max[1] - my);
  if (driver.dims === 3) {
    const minZ = Math.min(bounds.min[2] + 0.55, bounds.max[2] - 0.1);
    const maxZ = Math.max(minZ, bounds.max[2] - 0.5);
    return [x, y, clamp(pos[2], minZ, maxZ)];
  }
  return [x, y, bounds.min[2]];
}

const teleport: SpatialAction = ({
  world,
  driver,
  runId,
  measure,
  params,
  budget,
  inLoc,
  outCtx,
}) => {
  const maxRange = Math.max(0.5, paramAt(params, 0, 12));
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  const casterEnt =
    (inLoc.sourceId !== undefined ? driver.getEntity(inLoc.sourceId) : null) ??
    driver.getCasterEntity();
  const casterId = casterEnt?.id ?? inLoc.sourceId;
  const liveCasterPos = casterEnt?.pos ?? world.getCasterPos();

  const isSensorTag =
    inLoc.tag === 'sense_hostile' ||
    inLoc.tag === 'sense_entity' ||
    inLoc.tag === 'sense_ally' ||
    inLoc.tag === 'sense_vitality' ||
    inLoc.tag === 'sense_motion';
  const isImpactTag =
    inLoc.tag === 'impact' ||
    inLoc.tag === 'bounce' ||
    inLoc.tag === 'pierce' ||
    inLoc.tag === 'boomerang-hit' ||
    inLoc.tag === 'wave-hit' ||
    inLoc.tag === 'chain';
  const hasOtherTarget = inLoc.entityId !== undefined && inLoc.entityId !== casterId;

  // Sensor-locked non-caster entities relocate THAT entity:
  // - electric / kinetic pulls the locked target toward the caster (Homebringer)
  // - mana / radiance displaces the locked target away to a clear spot (Circle of Displacement)
  const relocateOtherEntity = isSensorTag && hasOtherTarget;
  const pullLockedTarget =
    relocateOtherEntity && (measure === 'electric' || measure === 'kinetic');
  const displaceLockedTarget = relocateOtherEntity && !pullLockedTarget;

  const subjectEntityId = relocateOtherEntity ? inLoc.entityId : casterId;
  const subjectEnt = subjectEntityId !== undefined ? driver.getEntity(subjectEntityId) : null;
  const origin: Vec3 = relocateOtherEntity
    ? (subjectEnt?.pos ?? inLoc.pos)
    : (liveCasterPos ?? subjectEnt?.pos ?? inLoc.pos);

  const isExplicitAnchor =
    inLoc.pairPos !== undefined || inLoc.tag === 'hold' || inLoc.tag === 'caster';
  const isOpenAirDestination =
    inLoc.tag === 'projectile' ||
    inLoc.tag === 'raycast-miss' ||
    inLoc.tag === 'scatter';
  const isSolidHitDestination =
    inLoc.tag === 'raycast' || inLoc.tag === 'match' || isImpactTag;

  let targetPos: Vec3;
  if (pullLockedTarget) {
    if (liveCasterPos) {
      const toTarget = flattenVec(sub(origin, liveCasterPos), driver.defaultNormal, driver.dims);
      const pullDir =
        len(toTarget) > 1e-4
          ? norm(toTarget)
          : norm(flattenVec(inLoc.forward, driver.defaultNormal, driver.dims), [1, 0, 0]);
      const standoff = Math.max(2.4, (casterEnt?.radius ?? 0.45) + (subjectEnt?.radius ?? 0.4) + 1.5);
      targetPos = addScaled(liveCasterPos, pullDir, standoff);
    } else {
      const backDir = norm(
        scale(flattenVec(inLoc.forward, driver.defaultNormal, driver.dims), -1),
        [-1, 0, 0],
      );
      targetPos = addScaled(origin, backDir, Math.min(maxRange - 0.1, 5.5));
    }
  } else if (displaceLockedTarget) {
    const away = liveCasterPos
      ? flattenVec(sub(origin, liveCasterPos), driver.defaultNormal, driver.dims)
      : ZERO;
    const dispDir =
      len(away) > 1e-4
        ? norm(away)
        : norm(flattenVec(inLoc.forward, driver.defaultNormal, driver.dims), [1, 0, 0]);
    const side = norm(
      flattenVec([-dispDir[1], dispDir[0], 0], driver.defaultNormal, driver.dims),
      [0, 1, 0],
    );
    const dispRange = Math.min(maxRange - 0.1, 8.5);
    const clearance = Math.max(0.85, (subjectEnt?.radius ?? 0.4) + 0.35);
    const diagPos = norm(addScaled(dispDir, side, 0.85), dispDir);
    const diagNeg = norm(addScaled(dispDir, side, -0.85), dispDir);
    const candidateDirs: Vec3[] = [dispDir, diagPos, diagNeg, side, scale(side, -1)];

    let bestPos: Vec3 = origin;
    let bestDist = 0;
    for (let i = 0; i < candidateDirs.length; i++) {
      const dir = candidateDirs[i]!;
      const ray = driver.raycast(origin, dir, dispRange, subjectEntityId);
      const clearDist =
        ray.hit && isFiniteVec(ray.pos) ? Math.max(0, ray.dist - clearance) : dispRange;
      if (clearDist > bestDist) {
        bestDist = clearDist;
        bestPos = addScaled(origin, dir, clearDist);
      }
      if (bestDist >= dispRange * 0.75) break;
    }
    targetPos = bestPos;
  } else if (inLoc.pairPos !== undefined) {
    targetPos = [inLoc.pairPos[0], inLoc.pairPos[1], inLoc.pairPos[2]];
  } else if (inLoc.tag === 'hold' || inLoc.tag === 'caster') {
    // Explicit recall anchor: ALWAYS warp back to inLoc.pos (stay put if already there).
    targetPos = [inLoc.pos[0], inLoc.pos[1], inLoc.pos[2]];
  } else if (isOpenAirDestination) {
    targetPos = [inLoc.pos[0], inLoc.pos[1], inLoc.pos[2]];
  } else if (isSolidHitDestination) {
    const toOrigin = sub(origin, inLoc.pos);
    const rawNormal =
      driver.dims === 2
        ? flattenVec(inLoc.normal, driver.defaultNormal, 2)
        : inLoc.entityId !== undefined
          ? flattenVec(toOrigin, driver.up, 3)
          : inLoc.normal;
    const outwardNormal =
      len(rawNormal) > 1e-4 && dot(rawNormal, toOrigin) > -1e-4
        ? norm(rawNormal)
        : norm(scale(inLoc.forward, -1), [-1, 0, 0]);
    const backoff = inLoc.entityId !== undefined ? 1.1 : 0.85;
    targetPos = addScaled(inLoc.pos, outwardNormal, backoff);
  } else if (distInDims(inLoc.pos, origin, driver.defaultNormal, driver.dims) > 0.25) {
    targetPos = [inLoc.pos[0], inLoc.pos[1], inLoc.pos[2]];
  } else {
    // Direct bare `in -> teleport` forward blink along heading.
    const ray = driver.raycast(origin, inLoc.forward, maxRange, subjectEntityId);
    if (ray.hit && isFiniteVec(ray.pos)) {
      const clearance = Math.max(0.85, (subjectEnt?.radius ?? 0.35) + 0.35);
      if (ray.dist <= clearance + 0.15) {
        targetPos = origin;
      } else {
        const flatRayNormal =
          driver.dims === 2 ? flattenVec(ray.normal, driver.defaultNormal, 2) : ray.normal;
        const backDir =
          len(flatRayNormal) > 1e-4 && dot(flatRayNormal, sub(origin, ray.pos)) > -1e-4
            ? norm(flatRayNormal)
            : norm(scale(inLoc.forward, -1), [-1, 0, 0]);
        targetPos = addScaled(ray.pos, backDir, clearance);
      }
    } else {
      targetPos = addScaled(origin, inLoc.forward, Math.max(0.1, maxRange - 0.1));
    }
  }

  const travelDist = distInDims(origin, targetPos, driver.defaultNormal, driver.dims);
  if (travelDist > maxRange - 0.05 && travelDist > 1e-6) {
    const stepDir = norm(
      flattenVec(sub(targetPos, origin), driver.defaultNormal, driver.dims),
      inLoc.forward,
    );
    targetPos = addScaled(origin, stepDir, Math.max(0.1, maxRange - 0.1));
  }

  let res: { absorbed: number; moved: boolean; newPos: Vec3 };
  if (relocateOtherEntity) {
    res = driver.applyTeleport(subjectEntityId, origin, targetPos, maxRange, budget);
  } else if (casterEnt) {
    res = driver.applyTeleport(casterEnt.id, origin, targetPos, maxRange, budget);
    if (!res.moved && travelDist > 0.25) {
      // Corner backoff: step closer along origin -> targetPos if the exact tile is blocked.
      for (const frac of [0.85, 0.65, 0.45, 0.25]) {
        const fallbackPos: Vec3 = [
          origin[0] + (targetPos[0] - origin[0]) * frac,
          origin[1] + (targetPos[1] - origin[1]) * frac,
          origin[2] + (targetPos[2] - origin[2]) * frac,
        ];
        const retry = driver.applyTeleport(casterEnt.id, origin, fallbackPos, maxRange, budget);
        if (retry.moved) {
          res = retry;
          break;
        }
      }
    }
    if (res.moved && isFiniteVec(res.newPos)) {
      world.setCasterPos(res.newPos);
    }
  } else if (world.getCasterPos() !== null) {
    // Non-RPG spatial worlds (rigid2d, sand, kinematic3d, rapier3d, voxel3d):
    // genuinely relocate the live playable caster position ("ourselves").
    const safePos = clampVirtualCasterPos(driver, targetPos);
    const movedDist = distInDims(origin, safePos, driver.defaultNormal, driver.dims);
    if (movedDist > 0.05 && movedDist <= maxRange + 1e-6) {
      world.setCasterPos(safePos);
      res = {
        absorbed: clampFinite(Math.max(1, movedDist * 2.5), 0, budget),
        moved: true,
        newPos: safePos,
      };
    } else {
      res = { absorbed: 0, moved: false, newPos: origin };
    }
  } else {
    res = driver.applyTeleport(subjectEntityId, origin, targetPos, maxRange, budget);
  }

  const absorbed = clampFinite(res.absorbed, 0, budget);
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);

  const newPos = isFiniteVec(res.newPos) ? res.newPos : origin;
  const newLoc = makeSpatialLocusData(newPos, inLoc.forward, inLoc.normal, {
    ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
    ...(subjectEntityId !== undefined ? { entityId: subjectEntityId } : {}),
    ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
    tag: 'teleport',
  });
  const enc = encodeLocus(newLoc);
  outCtx.setOutLocus(enc);
  if (res.moved) {
    outCtx.addMatch(enc, 1.0);
    world.pushTransientBeam(runId, origin, newPos, 'teleport', 0.18, 0.45);
    world.pushRipple({
      pos: origin,
      radius: 0.95,
      ttl: 0.45,
      kind: 'teleport',
      concept: measure,
      label: isExplicitAnchor ? 'return' : 'teleport',
    });
    world.pushRipple({
      pos: newPos,
      radius: 1.25,
      ttl: 0.55,
      kind: 'teleport',
      concept: measure,
      label: isExplicitAnchor ? 'return' : 'teleport',
    });
    world.pushEvent({
      run: runId,
      type: 'teleport',
      detail: `teleport(${subjectEntityId ?? 'caster'}) dist=${dist(origin, newPos).toFixed(2)}`,
    });
  } else if (isExplicitAnchor) {
    // Already standing on the saved Return anchor: emit a subtle in-place recall pulse.
    world.pushRipple({
      pos: origin,
      radius: 1.0,
      ttl: 0.45,
      kind: 'teleport',
      concept: measure,
      label: 'return',
    });
    world.pushEvent({
      run: runId,
      type: 'teleport',
      detail: `return(${subjectEntityId ?? 'caster'}) anchor dist=0.00`,
    });
  }
  return absorbed;
};

const swap: SpatialAction = ({
  world,
  driver,
  runId,
  measure,
  params,
  budget,
  inLoc,
  outCtx,
}) => {
  const maxRange = Math.max(0.5, paramAt(params, 0, 12));
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  const sourceEnt =
    (inLoc.sourceId !== undefined ? driver.getEntity(inLoc.sourceId) : null) ??
    driver.getCasterEntity();
  const isTargetedCarrier =
    inLoc.tag === 'impact' ||
    inLoc.tag === 'bounce' ||
    inLoc.tag === 'pierce' ||
    inLoc.tag === 'boomerang-hit' ||
    inLoc.tag === 'wave-hit' ||
    inLoc.tag === 'chain' ||
    inLoc.tag === 'raycast' ||
    inLoc.tag === 'raycast-miss' ||
    inLoc.tag === 'projectile';

  let targetId: string | undefined;
  if (inLoc.pairEntityId !== undefined && inLoc.pairEntityId !== sourceEnt?.id) {
    targetId = inLoc.pairEntityId;
  } else if (inLoc.entityId !== undefined && inLoc.entityId !== sourceEnt?.id) {
    targetId = inLoc.entityId;
  } else {
    // On a wall/empty-space carrier hit, only match an entity right at the hit point
    // (never reach 30m across the room to swap with an unrelated creature).
    const searchRadius = isTargetedCarrier ? 1.2 : maxRange;
    const excl = new Set<string>();
    if (sourceEnt) excl.add(sourceEnt.id);
    const nearest = findNearestEntity(driver, inLoc.pos, searchRadius, excl, { allowCloaked: true });
    targetId = nearest?.id;
  }

  let res: { absorbed: number; swapped: boolean; posA: Vec3; posB: Vec3 };
  const liveVirtualCaster = !sourceEnt ? world.getCasterPos() : null;
  const targetEnt = targetId !== undefined ? driver.getEntity(targetId) : null;

  if (sourceEnt) {
    res =
      targetId !== undefined
        ? driver.applySwap(sourceEnt.id, targetId, maxRange, budget)
        : { absorbed: 0, swapped: false, posA: sourceEnt.pos, posB: sourceEnt.pos };
    if (res.swapped && isFiniteVec(res.posA)) {
      world.setCasterPos(res.posA);
    }
  } else if (liveVirtualCaster && targetEnt) {
    // Non-RPG entity worlds (rigid2d, kinematic3d, rapier3d, voxel3d):
    // genuinely swap the playable caster position with the struck body/mob.
    const oldCasterPos: Vec3 = [liveVirtualCaster[0], liveVirtualCaster[1], liveVirtualCaster[2]];
    const oldTargetPos: Vec3 = [targetEnt.pos[0], targetEnt.pos[1], targetEnt.pos[2]];
    const d = distInDims(oldCasterPos, oldTargetPos, driver.defaultNormal, driver.dims);
    if (d <= maxRange + 1e-6 && d > 0.05) {
      const moveTarget = driver.applyTeleport(targetEnt.id, oldTargetPos, oldCasterPos, maxRange, budget);
      if (moveTarget.moved) {
        const newCasterPos = clampVirtualCasterPos(driver, oldTargetPos);
        world.setCasterPos(newCasterPos);
        res = {
          absorbed: clampFinite(Math.max(moveTarget.absorbed, Math.max(2, d * 3.0)), 0, budget),
          swapped: true,
          posA: newCasterPos,
          posB: moveTarget.newPos,
        };
      } else {
        res = { absorbed: 0, swapped: false, posA: oldCasterPos, posB: oldTargetPos };
      }
    } else {
      res = { absorbed: 0, swapped: false, posA: oldCasterPos, posB: oldTargetPos };
    }
  } else if (!isTargetedCarrier) {
    res = driver.applySwap(undefined, targetId, maxRange, budget);
  } else {
    res = { absorbed: 0, swapped: false, posA: inLoc.pos, posB: inLoc.pos };
  }

  const absorbed = clampFinite(res.absorbed, 0, budget);
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);

  if (res.swapped) {
    // Emit outLocus at the swapped opponent's NEW position (res.posB) so downstream
    // offensive payloads strike the displaced target instead of self-nuking the caster.
    const outLoc = makeSpatialLocusData(res.posB, inLoc.forward, inLoc.normal, {
      ...(targetId !== undefined ? { entityId: targetId } : {}),
      ...(sourceEnt ? { sourceId: sourceEnt.id, pairEntityId: sourceEnt.id } : {}),
      pairPos: res.posA,
      tag: 'swap',
    });
    const enc = encodeLocus(outLoc);
    outCtx.setOutLocus(enc);
    outCtx.addMatch(enc, 1.0);
    world.pushTransientBeam(runId, res.posA, res.posB, 'teleport', 0.16, 0.4);
    world.pushRipple({
      pos: res.posA,
      radius: 0.95,
      ttl: 0.45,
      kind: 'teleport',
      concept: measure,
      label: 'swap',
    });
    world.pushRipple({
      pos: res.posB,
      radius: 0.95,
      ttl: 0.45,
      kind: 'teleport',
      concept: measure,
      label: 'swap',
    });
    world.pushEvent({
      run: runId,
      type: 'swap',
      detail: `swap(${sourceEnt?.id ?? 'caster'} <-> ${targetId ?? '?'})`,
    });
  }
  return absorbed;
};

const launch: SpatialAction = ({
  world,
  driver,
  runId,
  measure,
  params,
  budget,
  inLoc,
  outCtx,
}) => {
  const impulseScale = Math.max(0.1, paramAt(params, 0, 6));
  if (!(budget > 0)) {
    outCtx.consume(0);
    return;
  }
  // Reserve 25% honest kinetic wake residual when launching bodies so REST payloads fire.
  const workBudget = budget * 0.75;
  const virtualCasterPos = driver.getCasterEntity() === null ? world.getCasterPos() : null;

  const tryVirtualCasterDash = (): number | null => {
    if (!virtualCasterPos) return null;
    const dashDir = norm(flattenVec(inLoc.forward, driver.defaultNormal, driver.dims), [1, 0, 0]);
    const rawDist = clamp(
      Math.sqrt(Math.max(0.5, workBudget * 0.08)) * Math.sqrt(impulseScale),
      1.4,
      5.5,
    );
    const ray = driver.raycast(virtualCasterPos, dashDir, rawDist);
    const clearDist =
      ray.hit && isFiniteVec(ray.pos) ? Math.max(0, ray.dist - 0.55) : rawDist;
    const targetPos = clampVirtualCasterPos(driver, addScaled(virtualCasterPos, dashDir, clearDist));
    const movedDist = distInDims(virtualCasterPos, targetPos, driver.defaultNormal, driver.dims);
    if (!(movedDist > 0.05)) return null;

    world.setCasterPos(targetPos);
    const dashAbsorbed = clampFinite(Math.max(2, movedDist * 4.5), 0, workBudget);
    outCtx.consume(dashAbsorbed);
    world.recordAbsorbed(measure, dashAbsorbed, runId);
    const hitLoc = makeSpatialLocusData(targetPos, inLoc.forward, inLoc.normal, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      tag: 'launch',
    });
    outCtx.setOutLocus(encodeLocus(hitLoc));
    world.pushTransientBeam(
      runId,
      virtualCasterPos,
      targetPos,
      measure === 'kinetic' ? 'kinetic' : 'teleport',
      0.16,
      0.35,
      'launch',
    );
    world.pushRipple({
      pos: virtualCasterPos,
      radius: 0.75,
      ttl: 0.35,
      kind: 'teleport',
      concept: 'kinetic',
      label: 'dash',
    });
    world.pushRipple({
      pos: targetPos,
      radius: Math.max(0.95, locusEffectiveRadius(inLoc, 1.0)),
      ttl: 0.4,
      kind: 'contact',
      concept: measure,
      label: 'launch',
    });
    world.pushEventThrottled(`launch:${runId}:${measure}`, 0.15, {
      run: runId,
      type: 'launch',
      detail: `launch(${measure}) caster dash dist=${movedDist.toFixed(2)}m`,
    });
    return dashAbsorbed;
  };

  if (virtualCasterPos !== null && inLoc.tag === 'caster') {
    const dashed = tryVirtualCasterDash();
    if (dashed !== null) return dashed;
  }

  const res = driver.applyLaunch(inLoc, measure, workBudget, impulseScale);
  if (
    !res.launched &&
    virtualCasterPos !== null &&
    inLoc.entityId === undefined &&
    inLoc.tag === undefined
  ) {
    const dashed = tryVirtualCasterDash();
    if (dashed !== null) return dashed;
  }

  const absorbed = clampFinite(res.absorbed, 0, workBudget);
  outCtx.consume(absorbed);
  world.recordAbsorbed(measure, absorbed, runId);
  const hitPos = isFiniteVec(res.hitPos) ? res.hitPos : inLoc.pos;
  if (res.launched) {
    const hitLoc = makeSpatialLocusData(hitPos, inLoc.forward, inLoc.normal, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      ...(res.hitEntityId !== undefined ? { entityId: res.hitEntityId } : {}),
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      tag: 'launch',
    });
    outCtx.setOutLocus(encodeLocus(hitLoc));
    world.pushRipple({
      pos: hitPos,
      radius: Math.max(0.8, locusEffectiveRadius(inLoc, 1.0)),
      ttl: 0.4,
      kind: 'contact',
      concept: measure,
      label: 'launch',
    });
    world.pushEventThrottled(`launch:${runId}:${measure}`, 0.15, {
      run: runId,
      type: 'launch',
      detail: `launch(${measure}) impulse=${impulseScale.toFixed(1)}${res.hitEntityId ? ` on #${res.hitEntityId}` : ''}`,
    });
  }
  return absorbed;
};

/* ========================================================================= */
/* 8. Timers, carriers and persistent world effects                           */
/* ========================================================================= */

// hold(duration): sealed B_eff = 0 timer
const hold: SpatialBehavior = {
  open({ world, runId, key, measure }, info, openCtx, inLoc) {
    const duration = Math.max(0.02, paramAt(info.params, 0, 1.0));
    setEffectiveBandwidth(openCtx, info.topologyBandwidth, 0);
    // Preserve the exact frozen cast anchor locus (tag `'hold'` unless explicitly `'caster'`)
    // so downstream `teleport` (e.g. Return) always recalls to this point and never raycasts forward.
    const anchorLoc = makeSpatialLocusData(inLoc.pos, inLoc.forward, inLoc.normal, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      ...(inLoc.entityId !== undefined ? { entityId: inLoc.entityId } : {}),
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      ...(inLoc.pairPos !== undefined ? { pairPos: inLoc.pairPos } : {}),
      ...(inLoc.pairEntityId !== undefined ? { pairEntityId: inLoc.pairEntityId } : {}),
      tag: inLoc.tag === 'caster' ? 'caster' : 'hold',
    });
    openCtx.setOutLocus(encodeLocus(anchorLoc));
    world.holds.set(key, {
      key,
      runId,
      channelId: info.channelId,
      viewId: world.allocViewId(),
      measure,
      duration,
      elapsed: 0,
      locus: anchorLoc,
    });
  },

  stream({ world, runId, key, measure }, info, outCtx) {
    const h = world.holds.get(key);
    if (!h) {
      outCtx.close();
      return;
    }
    h.elapsed += info.dTau;
    if (h.elapsed >= h.duration - 1e-9) {
      outCtx.setOutLocus(encodeLocus(h.locus));
      outCtx.close();
      world.pushRipple({
        pos: h.locus.pos,
        radius: Math.max(0.8, locusEffectiveRadius(h.locus, 0.9)),
        ttl: 0.4,
        kind: 'fire',
        concept: measure,
        label: 'hold',
      });
      world.pushEvent({
        run: runId,
        type: 'hold',
        detail: `hold(${measure}) released after ${h.elapsed.toFixed(2)}s`,
      });
    }
  },

  close(world, key) {
    world.holds.delete(key);
  },
};

// pulse_repeat(count, interval): timed multi-burst emitting live MATCH flux on each beat
const pulseRepeat: SpatialBehavior = {
  open({ world, driver, runId, key, measure }, info, openCtx, inLoc) {
    const count = Math.max(1, Math.floor(paramAt(info.params, 0, 3)));
    const interval = Math.max(0.02, paramAt(info.params, 1, 0.25));
    const prDuration = Math.max(0.1, count * interval);
    const pulseBandwidth =
      count <= 1
        ? 0
        : info.flowKind === FlowKind.CONTINUOUS
          ? clamp(64 / prDuration, 16, 160)
          : prDuration >= 0.6
            ? clamp(32 / prDuration, 12, 96)
            : clamp(15 / prDuration, 8, 48);
    setEffectiveBandwidth(openCtx, info.topologyBandwidth, pulseBandwidth);
    const liveLoc = refreshCasterBoundLocus(world, driver, inLoc);
    openCtx.setOutLocus(encodeLocus(liveLoc));
    world.pulseRepeats.set(key, {
      key,
      runId,
      channelId: info.channelId,
      viewId: world.allocViewId(),
      measure,
      count,
      interval,
      elapsed: 0,
      firedCount: 0,
      activeBurstTtl: 0,
      activeBurstLoc: null,
      firedLoci: [],
      locus: liveLoc,
    });
  },

  stream({ world, driver, runId, key, measure, concept }, info, outCtx) {
    const pr = world.pulseRepeats.get(key);
    if (!pr) {
      outCtx.consume(0);
      outCtx.close();
      return;
    }
    const rawInLoc = decodeSpatialLocus(info.inLocus, driver);
    const liveInLoc = refreshCasterBoundLocus(world, driver, rawInLoc);
    pr.locus = liveInLoc;
    outCtx.setOutLocus(encodeLocus(liveInLoc));
    pr.elapsed += info.dTau;

    const makeBurstLoc = (loc: SpatialLocusData): SpatialLocusData =>
      makeSpatialLocusData(loc.pos, loc.forward, loc.normal, {
        ...(loc.shape !== undefined ? { shape: loc.shape } : {}),
        ...(loc.entityId !== undefined ? { entityId: loc.entityId } : {}),
        ...(loc.sourceId !== undefined ? { sourceId: loc.sourceId } : {}),
        tag: 'pulse-burst',
      });

    const targetBursts = Math.min(pr.count, Math.floor((pr.elapsed + 1e-9) / pr.interval));
    let newBurstFired = false;
    while (pr.firedCount < targetBursts) {
      pr.firedCount++;
      pr.firedLoci.push(liveInLoc);
      newBurstFired = true;
      if (pr.firedCount < pr.count) {
        pr.activeBurstTtl = Math.min(pr.interval * 0.55, 0.18);
        pr.activeBurstLoc = makeBurstLoc(liveInLoc);
      }
      world.pushRipple({
        pos: liveInLoc.pos,
        radius: 0.75,
        ttl: 0.3,
        kind: 'pulse',
        concept: measure,
        label: `burst ${pr.firedCount}/${pr.count}`,
      });
      world.pushEventThrottled(`pr:${runId}:${key}`, 0.12, {
        run: runId,
        type: 'pulse_repeat',
        detail: `pulse_repeat(${measure}) burst ${pr.firedCount}/${pr.count}`,
      });
    }

    if (pr.firedCount >= pr.count) {
      outCtx.consume(0);
      const finalLoc = makeBurstLoc(liveInLoc);
      outCtx.setOutLocus(encodeLocus(finalLoc));
      outCtx.addMatch(encodeLocus(finalLoc), 0.85);
      outCtx.close();
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else if ((newBurstFired || pr.activeBurstTtl > 0) && info.budget > 0) {
      outCtx.consume(0);
      const burstLoc = pr.activeBurstLoc
        ? makeBurstLoc(refreshCasterBoundLocus(world, driver, pr.activeBurstLoc))
        : makeBurstLoc(liveInLoc);
      outCtx.setOutLocus(encodeLocus(burstLoc));
      outCtx.addMatch(encodeLocus(burstLoc), 1.0);
      pr.activeBurstTtl = Math.max(0, pr.activeBurstTtl - info.dTau);
      if (pr.activeBurstTtl <= 1e-9) pr.activeBurstLoc = null;
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else {
      const charge = clampFinite(info.budget, 0, info.budget);
      outCtx.consume(charge);
      if (charge > 0) {
        world.recordAbsorbed(measure, charge, runId);
      }
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: charge,
      });
    }
  },

  close(world, key) {
    world.pulseRepeats.delete(key);
  },
};

function safeCarrierTrailPos(
  driver: SpatialWorldDriver,
  pos: Vec3,
  forward: Vec3,
  sourceId?: string,
  clearanceOverride?: number,
): Vec3 {
  const sourceEnt =
    (sourceId !== undefined ? driver.getEntity(sourceId) : null) ?? driver.getCasterEntity();
  if (!sourceEnt) return pos;
  const nrm = norm(driver.defaultNormal, [0, 0, 1]);
  const minClearance =
    clearanceOverride !== undefined
      ? Math.max(clearanceOverride, sourceEnt.radius + clearanceOverride - 0.35)
      : Math.max(3.7, sourceEnt.radius + 3.3);
  const rel = flattenVec(sub(pos, sourceEnt.pos), nrm, driver.dims);
  const d = len(rel);
  if (d >= minClearance) return pos;
  const dir =
    d > 1e-3
      ? scale(rel, 1 / d)
      : norm(flattenVec(forward, nrm, driver.dims), [1, 0, 0]);
  const bounds = driver.getBounds();
  const raw = flattenPos(
    addScaled(sourceEnt.pos, dir, minClearance),
    sourceEnt.pos,
    nrm,
    driver.dims,
  );
  const margin = 0.4;
  return [
    clamp(raw[0], bounds.min[0] + margin, bounds.max[0] - margin),
    clamp(raw[1], bounds.min[1] + margin, bounds.max[1] - margin),
    driver.dims === 3
      ? clamp(raw[2], bounds.min[2] + margin, bounds.max[2] - margin)
      : raw[2],
  ];
}

// projectile(speed, gravity, bounce, pierce, homing, radius, lifetime)
const projectile: SpatialBehavior = {
  open({ world, driver, runId, key, measure }, info, openCtx, inLoc) {
    const speed = Math.max(0.5, paramAt(info.params, 0, 24));
    const gravityParam = paramAt(info.params, 1, 0);
    const bounce = Math.max(0, Math.floor(paramAt(info.params, 2, 0)));
    const pierce = Math.max(0, Math.floor(paramAt(info.params, 3, 0)));
    const homing = Math.max(0, paramAt(info.params, 4, 0));
    const radius = Math.max(0.04, paramAt(info.params, 5, 0.16));
    const lifetime = clamp(paramAt(info.params, 6, PROJECTILE_MAX_LIFETIME), 0.05, 10);

    const isBallisticBurst =
      inLoc.tag === 'pulse-burst' ||
      inLoc.tag === 'orbit-hit' ||
      inLoc.tag === 'boomerang-hit' ||
      inLoc.tag === 'wave-hit' ||
      inLoc.tag === 'chain';

    if (info.flowKind === FlowKind.CONTINUOUS && !isBallisticBurst) {
      const beamIgnore = inLoc.sourceId !== undefined ? [inLoc.sourceId] : [];
      const beamRange = Math.max(14, Math.min(40, speed * 0.9));
      let aimDir = inLoc.forward;
      if (homing > 0) {
        const homingPos = findHomingTarget(driver, inLoc.pos, beamIgnore, beamRange);
        if (homingPos) {
          const toTarget = flattenVec(sub(homingPos, inLoc.pos), driver.defaultNormal, driver.dims);
          if (len(toTarget) > 1e-4) aimDir = norm(toTarget, inLoc.forward);
        }
      }
      const { tip, hits } = sweepBeamRay(
        driver,
        inLoc.pos,
        aimDir,
        radius,
        speed,
        pierce,
        inLoc.sourceId,
      );
      const lastHit = hits.length > 0 ? hits[hits.length - 1]! : null;
      const tipTag = lastHit ? (lastHit.surfaceTag ?? 'beam-hit') : 'beam';
      openCtx.setOutLocus(
        encodeLocus(
          makeSpatialLocusData(tip, aimDir, lastHit?.normal ?? inLoc.normal, {
            ...(lastHit?.entityId !== undefined ? { entityId: lastHit.entityId } : {}),
            ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
            tag: tipTag,
          }),
        ),
      );
      world.beams.set(key, {
        key,
        runId,
        channelId: info.channelId,
        viewId: world.allocViewId(),
        measure,
        speed,
        pierce,
        homing,
        radius,
        from: [inLoc.pos[0], inLoc.pos[1], inLoc.pos[2]],
        to: [tip[0], tip[1], tip[2]],
      });
      return;
    }

    // Finite positive flight bandwidth unseals FLOW trails/orbits/shields at live carrier outLocus
    // and live MATCH hits on pierce/bounce while keeping range consistent across cast budgets.
    const multiHit = bounce > 0 || pierce > 0;
    const runBudget = world.runs.get(runId)?.totalBudget ?? 120;
    const budgetScale = clamp(runBudget / 120, 0.35, 2.5);
    const baseFluxPerMeter =
      inLoc.tag === 'scatter'
        ? 0.55
        : speed <= 14
          ? 1.2
          : homing > 0
            ? 1.6
            : 2.5;
    const rawBw = speed * baseFluxPerMeter * budgetScale;
    const maxBw = inLoc.tag === 'scatter' ? 36.0 : speed <= 14 ? 42.0 : 260.0;
    const flightBandwidth = clamp(rawBw, 8.0, maxBw);
    setEffectiveBandwidth(openCtx, info.topologyBandwidth, flightBandwidth);
    const state = createProjectileState(inLoc, speed, {
      dims: driver.dims,
      bounces: bounce,
      pierces: pierce,
    });
    openCtx.setOutLocus(
      encodeLocus(
        makeSpatialLocusData(state.pos, state.forward, state.normal, {
          shape: { kind: 'point' },
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: 'projectile',
        }),
      ),
    );
    world.projectiles.set(key, {
      key,
      runId,
      channelId: info.channelId,
      viewId: world.allocViewId(),
      measure,
      speed,
      gravityParam,
      homing,
      radius,
      lifetime,
      multiHit,
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      state,
      trail: [[state.pos[0], state.pos[1], state.pos[2]]],
      hitLoci: [],
      activeHits: [],
      activeHitTtl: 0,
    });
  },

  stream({ world, driver, runId, key, measure, concept }, info, outCtx) {
    const beam = world.beams.get(key);
    if (beam) {
      const inLoc = decodeSpatialLocus(info.inLocus, driver);
      const beamIgnore = inLoc.sourceId !== undefined ? [inLoc.sourceId] : [];
      const beamRange = Math.max(14, Math.min(40, beam.speed * 0.9));
      let aimDir = inLoc.forward;
      if (beam.homing > 0) {
        const homingPos = findHomingTarget(driver, inLoc.pos, beamIgnore, beamRange);
        if (homingPos) {
          const toTarget = flattenVec(sub(homingPos, inLoc.pos), driver.defaultNormal, driver.dims);
          if (len(toTarget) > 1e-4) aimDir = norm(toTarget, inLoc.forward);
        }
      }
      const { tip, hits } = sweepBeamRay(
        driver,
        inLoc.pos,
        aimDir,
        beam.radius,
        beam.speed,
        beam.pierce,
        inLoc.sourceId,
      );
      beam.from = [inLoc.pos[0], inLoc.pos[1], inLoc.pos[2]];
      beam.to = [tip[0], tip[1], tip[2]];

      const lastHit = hits.length > 0 ? hits[hits.length - 1]! : null;
      const tipTag = lastHit ? (lastHit.surfaceTag ?? 'beam-hit') : 'beam';
      const tipLoc = makeSpatialLocusData(tip, aimDir, lastHit?.normal ?? inLoc.normal, {
        ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
        ...(lastHit?.entityId !== undefined ? { entityId: lastHit.entityId } : {}),
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        tag: tipTag,
      });
      outCtx.setOutLocus(encodeLocus(tipLoc));
      outCtx.consume(0);
      if (hits.length > 0 && info.budget > 0) {
        const gains = makeExactEqualGains(hits.length, 1.0);
        for (let i = 0; i < hits.length; i++) {
          const h = hits[i]!;
          const hitLoc = makeSpatialLocusData(h.pos, aimDir, h.normal, {
            ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
            ...(h.entityId !== undefined ? { entityId: h.entityId } : {}),
            ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
            tag: h.surfaceTag ?? 'beam-hit',
          });
          outCtx.addMatch(encodeLocus(hitLoc), gains[i]!);
        }
        world.pushEventThrottled(`beam:${runId}:${measure}`, 0.25, {
          run: runId,
          type: 'beam',
          detail: `beam(${measure}) hit x${hits.length}`,
        });
      }
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
      return;
    }

    const proj = world.projectiles.get(key);
    if (!proj) {
      outCtx.consume(0);
      outCtx.close();
      return;
    }
    if (proj.neutralized) {
      outCtx.consume(0);
      outCtx.close();
      return;
    }

    const fieldInf = sampleActiveFieldsForCarrier(
      world,
      driver,
      proj.state.pos,
      proj.runId,
      proj.radius,
    );
    let stepState = proj.state;
    if (len(fieldInf.accel) > 1e-6 && info.dTau > 0) {
      const nrm = norm(driver.defaultNormal, [0, 0, 1]);
      let nextVel = flattenVec(addScaled(proj.state.vel, fieldInf.accel, info.dTau), nrm, driver.dims);
      const maxSpd = Math.max(proj.speed * 3.5, 90);
      const curSpd = len(nextVel);
      if (curSpd > maxSpd) {
        nextVel = scale(nextVel, maxSpd / curSpd);
      }
      stepState = {
        ...proj.state,
        vel: nextVel,
        forward: curSpd > 1e-6 ? norm(nextVel, proj.state.forward) : proj.state.forward,
      };
    }

    const homingTarget =
      proj.homing > 0 ? findHomingTarget(driver, stepState.pos, stepState.ignoredIds) : null;
    const stepRes = stepProjectileCarrier(stepState, info.dTau, {
      dims: driver.dims,
      radius: proj.radius,
      gravity: gravityVectorForParam(driver, proj.gravityParam),
      gravityScale: fieldInf.gravityScale,
      thrust: fieldInf.thrust,
      drag: fieldInf.drag,
      restitution: 0.85,
      homingTarget,
      homingRate: proj.homing,
      maxTime: proj.lifetime,
      probe: makeDriverProbe(driver),
    });
    const maxSpd = Math.max(proj.speed * 3.5, 90);
    const postSpd = len(stepRes.state.vel);
    proj.state =
      postSpd > maxSpd
        ? { ...stepRes.state, vel: scale(stepRes.state.vel, maxSpd / postSpd) }
        : stepRes.state;
    pushTrail(proj.trail, proj.state.pos);

    const curLoc = makeSpatialLocusData(proj.state.pos, proj.state.forward, proj.state.normal, {
      shape: { kind: 'point' },
      ...(proj.sourceId !== undefined ? { sourceId: proj.sourceId } : {}),
      tag: 'projectile',
    });
    outCtx.setOutLocus(encodeLocus(curLoc));

    const outOfBounds = isOutOfBounds(proj.state.pos, driver.getBounds(), driver.dims);
    const contacts = stepRes.contacts;
    const tickHits: SpatialLocusData[] = [];

    for (let i = 0; i < contacts.length; i++) {
      const c = contacts[i]!;
      const entityId =
        c.hit.kind === 'body' && c.hit.id !== undefined ? String(c.hit.id) : undefined;
      const hitLoc = makeSpatialLocusData(c.pos, c.forward, c.normal, {
        shape: { kind: 'point' },
        ...(entityId !== undefined ? { entityId } : {}),
        ...(proj.sourceId !== undefined ? { sourceId: proj.sourceId } : {}),
        tag: c.kind,
      });
      proj.hitLoci.push(hitLoc);
      tickHits.push(hitLoc);
      outCtx.setOutLocus(encodeLocus(hitLoc));
      world.pushRipple({
        pos: c.pos,
        radius: c.kind === 'impact' ? 1.0 : 0.65,
        ttl: 0.35,
        kind: 'contact',
        concept: measure,
        label: c.kind,
      });
      world.pushEventThrottled(`proj:${runId}:${c.kind}`, 0.12, {
        run: runId,
        type: 'projectile',
        detail: `projectile(${measure}) ${c.kind}${entityId ? ` -> #${entityId}` : ''}`,
      });
    }

    if (tickHits.length > 0) {
      proj.activeHits = tickHits;
      proj.activeHitTtl = 0.14;
    }

    if (proj.state.stopped || stepRes.expired || outOfBounds) {
      outCtx.consume(0);
      if (proj.hitLoci.length > 0) {
        const refreshed: SpatialLocusData[] = [];
        for (let i = 0; i < proj.hitLoci.length; i++) {
          const loc = proj.hitLoci[i]!;
          refreshed.push(refreshLocusPosition(driver, loc) ?? loc);
        }
        const lastHit = refreshed[refreshed.length - 1]!;
        outCtx.setOutLocus(encodeLocus(lastHit));
        const totalFraction = proj.multiHit && stepRes.expired ? 0.85 : 1.0;
        const gains = makeExactEqualGains(refreshed.length, totalFraction);
        for (let i = 0; i < refreshed.length; i++) {
          outCtx.addMatch(encodeLocus(refreshed[i]!), gains[i]!);
        }
      } else {
        // Emit the exact final open-air position on REST expiry so teleport bolts and timed
        // explosions land cleanly where the projectile vanished.
        const endLoc = makeSpatialLocusData(
          clampVirtualCasterPos(driver, proj.state.pos),
          proj.state.forward,
          proj.state.normal,
          {
            shape: { kind: 'point' },
            ...(proj.sourceId !== undefined ? { sourceId: proj.sourceId } : {}),
            tag: 'projectile',
          },
        );
        outCtx.setOutLocus(encodeLocus(endLoc));
      }
      outCtx.close();
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else if (proj.activeHits.length > 0 && proj.activeHitTtl > 0 && info.budget > 0) {
      // Live per-contact MATCH emission on pierce/bounce without waiting for expiry.
      outCtx.consume(0);
      const liveLoci: SpatialLocusData[] = [];
      for (let i = 0; i < proj.activeHits.length; i++) {
        const loc = proj.activeHits[i]!;
        liveLoci.push(refreshLocusPosition(driver, loc) ?? loc);
      }
      const gains = makeExactEqualGains(liveLoci.length, 1.0);
      for (let i = 0; i < liveLoci.length; i++) {
        outCtx.addMatch(encodeLocus(liveLoci[i]!), gains[i]!);
      }
      proj.activeHitTtl = Math.max(0, proj.activeHitTtl - info.dTau);
      if (proj.activeHitTtl <= 1e-9) proj.activeHits = [];
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else {
      // Honest kinetic flight propulsion during airborne ticks prevents mid-flight REST leakage.
      const propulsion = clampFinite(info.budget, 0, info.budget);
      outCtx.consume(propulsion);
      if (propulsion > 0) {
        world.recordAbsorbed(measure, propulsion, runId);
      }
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: propulsion,
      });
    }
  },

  close(world, key) {
    world.projectiles.delete(key);
    world.beams.delete(key);
  },
};

// boomerang(speed, returnDist, radius)
const boomerang: SpatialBehavior = {
  open({ world, driver, runId, key, measure }, info, openCtx, inLoc) {
    const speed = Math.max(1, paramAt(info.params, 0, 18));
    const returnDist = Math.max(1, paramAt(info.params, 1, 8));
    const radius = Math.max(0.05, paramAt(info.params, 2, 0.25));
    const duration = Math.max(0.35, (2.2 * returnDist) / speed);
    const flightBandwidth = clamp(36 / Math.max(0.35, duration), 18.0, 56.0);
    setEffectiveBandwidth(openCtx, info.topologyBandwidth, flightBandwidth);
    const state = createBoomerangState(inLoc, driver.dims);
    openCtx.setOutLocus(
      encodeLocus(
        makeSpatialLocusData(state.pos, state.forward, state.normal, {
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: 'boomerang',
        }),
      ),
    );
    world.boomerangs.set(key, {
      key,
      runId,
      channelId: info.channelId,
      viewId: world.allocViewId(),
      measure,
      maxRange: returnDist,
      duration,
      radius,
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      wasReturning: false,
      ignore: inLoc.sourceId !== undefined ? [inLoc.sourceId] : [],
      state,
      trail: [[state.pos[0], state.pos[1], state.pos[2]]],
      hitLoci: [],
      activeHit: null,
      activeHitTtl: 0,
      fieldOffset: [0, 0, 0],
      lastSurfaceHitPos: null,
    });
  },

  stream({ world, driver, runId, key, measure, concept }, info, outCtx) {
    const boom = world.boomerangs.get(key);
    if (!boom) {
      outCtx.consume(0);
      outCtx.close();
      return;
    }
    if (boom.neutralized) {
      outCtx.consume(0);
      outCtx.close();
      return;
    }

    const fieldInf = sampleActiveFieldsForCarrier(
      world,
      driver,
      boom.state.pos,
      boom.runId,
      boom.radius,
    );
    const effDt = info.dTau * fieldInf.timeScale;
    const nrm = norm(driver.defaultNormal, [0, 0, 1]);
    if (len(fieldInf.accel) > 1e-6 && info.dTau > 0) {
      boom.fieldOffset = flattenVec(
        addScaled(boom.fieldOffset, fieldInf.accel, info.dTau * info.dTau * 3.5),
        nrm,
        driver.dims,
      );
      const offLen = len(boom.fieldOffset);
      if (offLen > 3.5) {
        boom.fieldOffset = scale(boom.fieldOffset, 3.5 / offLen);
      }
    } else if (len(boom.fieldOffset) > 1e-5 && info.dTau > 0) {
      boom.fieldOffset = scale(boom.fieldOffset, Math.exp(-3.0 * info.dTau));
    }

    const anchorEnt =
      (boom.sourceId !== undefined ? driver.getEntity(boom.sourceId) : null) ??
      driver.getCasterEntity();
    const liveAnchor = anchorEnt?.pos ?? world.getCasterPos();
    const stepRes = stepBoomerangCarrier(boom.state, effDt, {
      dims: driver.dims,
      maxRange: boom.maxRange,
      duration: boom.duration,
      radius: boom.radius,
      ...(liveAnchor ? { anchor: liveAnchor } : {}),
      ignore: boom.ignore,
      probe: makeDriverProbe(driver),
    });
    const returnFade = clamp(1 - Math.max(0, (stepRes.progress - 0.75) * 4), 0, 1);
    const shiftedPos =
      returnFade > 1e-4 && len(boom.fieldOffset) > 1e-5
        ? flattenPos(
            addScaled(stepRes.state.pos, boom.fieldOffset, returnFade),
            stepRes.state.origin,
            nrm,
            driver.dims,
          )
        : stepRes.state.pos;
    boom.state = shiftedPos === stepRes.state.pos ? stepRes.state : { ...stepRes.state, pos: shiftedPos };
    pushTrail(boom.trail, boom.state.pos);

    // Reset hit ignore list on return leg so boomerang can strike targets on both passes
    if (stepRes.returning && !boom.wasReturning) {
      boom.wasReturning = true;
      boom.ignore = boom.sourceId !== undefined ? [boom.sourceId] : [];
      boom.lastSurfaceHitPos = null;
    }

    const inLoc = decodeSpatialLocus(info.inLocus, driver);
    const curLoc = boomerangStateToLocus(boom.state, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      ...(boom.sourceId !== undefined ? { sourceId: boom.sourceId } : {}),
      tag: 'boomerang',
    });
    outCtx.setOutLocus(encodeLocus(curLoc));

    if (stepRes.hit) {
      if (stepRes.hit.kind === 'body') {
        const entityId = stepRes.hit.id !== undefined ? String(stepRes.hit.id) : undefined;
        if (entityId !== undefined) boom.ignore.push(entityId);
        const hitLoc = makeSpatialLocusData(
          stepRes.hit.point,
          boom.state.forward,
          stepRes.hit.normal,
          {
            ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
            ...(entityId !== undefined ? { entityId } : {}),
            ...(boom.sourceId !== undefined ? { sourceId: boom.sourceId } : {}),
            tag: 'boomerang-hit',
          },
        );
        boom.hitLoci.push(hitLoc);
        boom.activeHit = hitLoc;
        boom.activeHitTtl = 0.18;
        world.pushRipple({
          pos: stepRes.hit.point,
          radius: 0.75,
          ttl: 0.35,
          kind: 'contact',
          concept: measure,
          label: 'boomerang',
        });
        world.pushEventThrottled(`boom:${runId}:${key}`, 0.15, {
          run: runId,
          type: 'boomerang',
          detail: `boomerang(${measure}) hit${entityId ? ` #${entityId}` : ''}`,
        });
      } else if (
        !boom.lastSurfaceHitPos ||
        distInDims(
          stepRes.hit.point,
          boom.lastSurfaceHitPos,
          driver.defaultNormal,
          driver.dims,
        ) > 1.2
      ) {
        boom.lastSurfaceHitPos = [
          stepRes.hit.point[0],
          stepRes.hit.point[1],
          stepRes.hit.point[2],
        ];
        const hitLoc = makeSpatialLocusData(
          stepRes.hit.point,
          boom.state.forward,
          stepRes.hit.normal,
          {
            ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
            ...(boom.sourceId !== undefined ? { sourceId: boom.sourceId } : {}),
            tag: 'boomerang-hit',
          },
        );
        boom.hitLoci.push(hitLoc);
        boom.activeHit = hitLoc;
        boom.activeHitTtl = 0.18;
        world.pushRipple({
          pos: stepRes.hit.point,
          radius: 0.65,
          ttl: 0.35,
          kind: 'contact',
          concept: measure,
          label: 'boomerang',
        });
        world.pushEventThrottled(`boom:${runId}:${key}`, 0.15, {
          run: runId,
          type: 'boomerang',
          detail: `boomerang(${measure}) hit surface`,
        });
      }
    }

    if (boom.state.returned) {
      outCtx.consume(0);
      if (boom.hitLoci.length > 0) {
        const refreshed: SpatialLocusData[] = [];
        for (let i = 0; i < boom.hitLoci.length; i++) {
          const loc = boom.hitLoci[i]!;
          refreshed.push(refreshLocusPosition(driver, loc) ?? loc);
        }
        const gains = makeExactEqualGains(refreshed.length, 0.85);
        for (let i = 0; i < refreshed.length; i++) {
          outCtx.addMatch(encodeLocus(refreshed[i]!), gains[i]!);
        }
      }
      outCtx.close();
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else if (boom.activeHit && boom.activeHitTtl > 0 && info.budget > 0) {
      outCtx.consume(0);
      const freshHit = refreshLocusPosition(driver, boom.activeHit) ?? boom.activeHit;
      outCtx.addMatch(encodeLocus(freshHit), 1.0);
      boom.activeHitTtl = Math.max(0, boom.activeHitTtl - info.dTau);
      if (boom.activeHitTtl <= 1e-9) boom.activeHit = null;
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else {
      const propulsion = clampFinite(info.budget, 0, info.budget);
      outCtx.consume(propulsion);
      if (propulsion > 0) {
        world.recordAbsorbed(measure, propulsion, runId);
      }
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: propulsion,
      });
    }
  },

  close(world, key) {
    world.boomerangs.delete(key);
  },
};

// orbit(radius, angularSpeed, phaseOffset, duration)
const orbit: SpatialBehavior = {
  open({ world, driver, runId, key, measure }, info, openCtx, inLoc) {
    const radius = Math.max(0.3, paramAt(info.params, 0, 2.5));
    const angularSpeed = paramAt(info.params, 1, 4);
    const phaseOffset = paramAt(info.params, 2, 0);
    const duration = Math.max(0.1, paramAt(info.params, 3, 4));
    const orbitBandwidth =
      info.flowKind === FlowKind.CONTINUOUS
        ? clamp(160 / Math.max(0.5, duration), 32, 96)
        : clamp(96 / Math.max(0.5, duration), 24, 72);
    setEffectiveBandwidth(openCtx, info.topologyBandwidth, orbitBandwidth);
    const followCaster =
      inLoc.tag !== 'projectile' &&
      inLoc.tag !== 'impact' &&
      inLoc.tag !== 'bounce' &&
      inLoc.tag !== 'pierce' &&
      inLoc.tag !== 'raycast' &&
      inLoc.tag !== 'beam' &&
      inLoc.tag !== 'beam-hit' &&
      inLoc.tag !== 'boomerang' &&
      inLoc.tag !== 'boomerang-hit' &&
      inLoc.tag !== 'wave-hit' &&
      inLoc.tag !== 'chain' &&
      inLoc.tag !== 'surface' &&
      (inLoc.tag === 'caster' ||
        (inLoc.entityId !== undefined && inLoc.sourceId !== undefined && inLoc.entityId === inLoc.sourceId) ||
        (inLoc.entityId === undefined && inLoc.tag === undefined));
    const anchorEnt = followCaster
      ? (inLoc.sourceId !== undefined ? driver.getEntity(inLoc.sourceId) : null) ??
        driver.getCasterEntity()
      : inLoc.entityId !== undefined
        ? driver.getEntity(inLoc.entityId)
        : null;
    const anchorPos = anchorEnt?.pos ?? (followCaster ? world.getCasterPos() : null);
    const baseLoc = anchorPos
      ? makeSpatialLocusData(anchorPos, inLoc.forward, inLoc.normal, {
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        })
      : inLoc;
    const state = createOrbitState(baseLoc, radius, phaseOffset, driver.dims);
    openCtx.setOutLocus(
      encodeLocus(
        orbitStateToLocus(state, {
          ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: 'orbit',
        }),
      ),
    );
    world.orbits.set(key, {
      key,
      runId,
      channelId: info.channelId,
      viewId: world.allocViewId(),
      measure,
      radius,
      angularSpeed,
      duration,
      followCaster,
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      state,
      trail: [[state.pos[0], state.pos[1], state.pos[2]]],
      hitCooldowns: new Map<string, number>(),
      hitLoci: new Map<string, SpatialLocusData>(),
      activeStrike: null,
      activeStrikeTtl: 0,
    });
    world.pushEventThrottled(`orbit-open:${runId}:${measure}`, 0.2, {
      run: runId,
      type: 'orbit',
      detail: `orbit(${measure}) r=${radius.toFixed(1)}m`,
    });
  },

  stream({ world, driver, runId, key, measure, concept }, info, outCtx) {
    const orb = world.orbits.get(key);
    if (!orb) {
      outCtx.consume(0);
      outCtx.close();
      return;
    }

    // Decay per-entity contact cooldowns
    for (const [eid, rem] of orb.hitCooldowns) {
      const next = rem - info.dTau;
      if (next <= 0) orb.hitCooldowns.delete(eid);
      else orb.hitCooldowns.set(eid, next);
    }

    const inLoc = decodeSpatialLocus(info.inLocus, driver);
    const anchorEnt = orb.followCaster
      ? (orb.sourceId !== undefined ? driver.getEntity(orb.sourceId) : null) ??
        driver.getCasterEntity()
      : inLoc.entityId !== undefined
        ? driver.getEntity(inLoc.entityId)
        : null;
    const anchorPos =
      anchorEnt?.pos ?? (orb.followCaster ? world.getCasterPos() : null) ?? inLoc.pos;

    const ignore: string[] = [];
    if (orb.sourceId !== undefined) ignore.push(orb.sourceId);
    if (measure !== 'cohesion') {
      const entities = driver.getEntities();
      for (let i = 0; i < entities.length; i++) {
        const e = entities[i]!;
        if (e.team === 'ally') ignore.push(e.id);
      }
    }
    for (const eid of orb.hitCooldowns.keys()) ignore.push(eid);

    const stepRes = stepOrbitCarrier(orb.state, info.dTau, {
      dims: driver.dims,
      radius: orb.radius,
      angularSpeed: orb.angularSpeed,
      anchor: anchorPos,
      probeRadius: 0.55,
      ignore,
      probe: makeDriverProbe(driver),
    });
    orb.state = stepRes.state;
    pushTrail(orb.trail, orb.state.pos);

    const curLoc = orbitStateToLocus(orb.state, {
      ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
      ...(orb.sourceId !== undefined ? { sourceId: orb.sourceId } : {}),
      tag: 'orbit',
    });
    outCtx.setOutLocus(encodeLocus(curLoc));

    const expired = orb.state.elapsed >= orb.duration - 1e-9;
    let liveHitLoc: SpatialLocusData | null = null;
    if (stepRes.hit && stepRes.hit.kind === 'body') {
      const entityId = stepRes.hit.id !== undefined ? String(stepRes.hit.id) : undefined;
      if (entityId !== undefined) orb.hitCooldowns.set(entityId, 0.25);
      liveHitLoc = makeSpatialLocusData(
        stepRes.hit.point,
        orb.state.forward,
        stepRes.hit.normal,
        {
          shape: { kind: 'point' },
          ...(entityId !== undefined ? { entityId } : {}),
          ...(orb.sourceId !== undefined ? { sourceId: orb.sourceId } : {}),
          tag: 'orbit-hit',
        },
      );
      orb.hitLoci.set(entityId ?? `hit:${orb.hitLoci.size}`, liveHitLoc);
      orb.activeStrike = liveHitLoc;
      orb.activeStrikeTtl = 0.24;
      world.pushRipple({
        pos: stepRes.hit.point,
        radius: 0.65,
        ttl: 0.3,
        kind: 'contact',
        concept: measure,
        label: 'orbit',
      });
      world.pushEventThrottled(`orbit-hit:${runId}:${key}`, 0.25, {
        run: runId,
        type: 'orbit',
        detail: `orbit(${measure}) struck ${entityId ? `#${entityId}` : 'target'}`,
      });
    }

    if (expired) {
      outCtx.consume(0);
      const refreshed: SpatialLocusData[] = [];
      for (const loc of orb.hitLoci.values()) {
        const fresh = refreshLocusPosition(driver, loc);
        if (fresh) refreshed.push(fresh);
      }
      if (refreshed.length > 0) {
        const gains = makeExactEqualGains(refreshed.length, 0.8);
        for (let i = 0; i < refreshed.length; i++) {
          outCtx.addMatch(encodeLocus(refreshed[i]!), gains[i]!);
        }
      }
      outCtx.close();
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else if ((liveHitLoc || (orb.activeStrike && orb.activeStrikeTtl > 0)) && info.budget > 0) {
      outCtx.consume(0);
      const strikeLoc = liveHitLoc ?? orb.activeStrike!;
      const freshLoc = refreshLocusPosition(driver, strikeLoc) ?? strikeLoc;
      outCtx.addMatch(encodeLocus(freshLoc), 1.0);
      orb.activeStrikeTtl = Math.max(0, orb.activeStrikeTtl - info.dTau);
      if (orb.activeStrikeTtl <= 1e-9) orb.activeStrike = null;
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else {
      // Honest orbital sustainment prevents mid-orbit leakage into unwired REST / premature terminal waves.
      const sustain = clampFinite(info.budget, 0, info.budget);
      outCtx.consume(sustain);
      if (sustain > 0) {
        world.recordAbsorbed(measure, sustain, runId);
      }
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: sustain,
      });
    }
  },

  close(world, key) {
    world.orbits.delete(key);
  },
};

// chain(maxHops, jumpRange)
const chain: SpatialBehavior = {
  open({ world, runId, key, measure }, info, openCtx, inLoc) {
    const maxHops = Math.max(1, Math.floor(paramAt(info.params, 0, 4)));
    const jumpRange = Math.max(0.5, paramAt(info.params, 1, 6));
    const chainDuration = Math.max(0.12, maxHops * CHAIN_HOP_CADENCE);
    const chainBandwidth = clamp(24 / chainDuration, 45, 180);
    setEffectiveBandwidth(openCtx, info.topologyBandwidth, chainBandwidth);
    openCtx.setOutLocus(encodeLocus(inLoc));
    const visited = new Set<string>();
    if (inLoc.sourceId !== undefined) visited.add(inLoc.sourceId);
    world.chains.set(key, {
      key,
      runId,
      channelId: info.channelId,
      viewId: world.allocViewId(),
      measure,
      maxHops,
      jumpRange,
      ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
      hopsLeft: maxHops,
      hopTimer: CHAIN_HOP_CADENCE,
      curPos: [inLoc.pos[0], inLoc.pos[1], inLoc.pos[2]],
      curForward: [inLoc.forward[0], inLoc.forward[1], inLoc.forward[2]],
      curNormal: [inLoc.normal[0], inLoc.normal[1], inLoc.normal[2]],
      ...(inLoc.entityId !== undefined ? { initialEntityId: inLoc.entityId } : {}),
      visited,
      visitedPoints: [],
      hitLoci: [],
    });
  },

  stream({ world, driver, runId, key, measure, concept }, info, outCtx) {
    const ch = world.chains.get(key);
    if (!ch) {
      outCtx.consume(0);
      outCtx.close();
      return;
    }

    const entities = driver.getEntities();
    const newHops: SpatialLocusData[] = [];
    ch.hopTimer += info.dTau;
    while (ch.hopTimer >= CHAIN_HOP_CADENCE - 1e-9 && ch.hopsLeft > 0) {
      ch.hopTimer = Math.max(0, ch.hopTimer - CHAIN_HOP_CADENCE);

      if (entities.length === 0) {
        // Entity-less world (e.g. Sand 2D): hop across conductive/terrain raycast hits.
        const terrainHop = findNextTerrainChainHop(
          driver,
          ch.curPos,
          ch.curForward,
          ch.curNormal,
          ch.jumpRange,
          ch.visitedPoints,
        );
        if (!terrainHop) {
          ch.hopsLeft = 0;
          break;
        }
        const dir = norm(sub(terrainHop.pos, ch.curPos), ch.curForward);
        const hopLoc = makeSpatialLocusData(terrainHop.pos, dir, terrainHop.normal, {
          shape: { kind: 'point' },
          ...(ch.sourceId !== undefined ? { sourceId: ch.sourceId } : {}),
          tag: 'chain',
        });
        world.pushTransientBeam(runId, ch.curPos, terrainHop.pos, measure, 0.14, 0.34, 'chain');
        world.pushRipple({
          pos: terrainHop.pos,
          radius: 0.75,
          ttl: 0.35,
          kind: 'contact',
          concept: measure,
          label: `chain #${ch.hitLoci.length + 1}`,
        });
        ch.hitLoci.push(hopLoc);
        newHops.push(hopLoc);
        ch.visitedPoints.push([terrainHop.pos[0], terrainHop.pos[1], terrainHop.pos[2]]);
        ch.curPos = [terrainHop.pos[0], terrainHop.pos[1], terrainHop.pos[2]];
        ch.curForward = dir;
        ch.hopsLeft--;
        outCtx.setOutLocus(encodeLocus(hopLoc));
        world.pushEventThrottled(`chain:${runId}:${key}`, 0.1, {
          run: runId,
          type: 'chain',
          detail: `chain(${measure}) hop #${ch.hitLoci.length} -> ${terrainHop.tag}`,
        });
        continue;
      }

      let nextTarget: SpatialEntitySnapshot | null = null;
      if (
        ch.hitLoci.length === 0 &&
        ch.initialEntityId !== undefined &&
        !ch.visited.has(ch.initialEntityId)
      ) {
        const initial = driver.getEntity(ch.initialEntityId);
        if (initial && !initial.cloaked) {
          nextTarget = initial;
        }
      }
      if (!nextTarget) {
        nextTarget = findNearestEntity(driver, ch.curPos, ch.jumpRange, ch.visited, {
          allowCloaked: false,
          preferHostile: true,
        });
      }

      if (!nextTarget) {
        ch.hopsLeft = 0;
        break;
      }

      const dir = norm(sub(nextTarget.pos, ch.curPos), ch.curForward);
      const hopLoc = makeSpatialLocusData(nextTarget.pos, dir, ch.curNormal, {
        entityId: nextTarget.id,
        ...(ch.sourceId !== undefined ? { sourceId: ch.sourceId } : {}),
        tag: 'chain',
      });
      world.pushTransientBeam(runId, ch.curPos, nextTarget.pos, measure, 0.14, 0.34, 'chain');
      world.pushRipple({
        pos: nextTarget.pos,
        radius: 0.75,
        ttl: 0.35,
        kind: 'contact',
        concept: measure,
        label: `chain #${ch.hitLoci.length + 1}`,
      });

      ch.hitLoci.push(hopLoc);
      newHops.push(hopLoc);
      ch.visited.add(nextTarget.id);
      ch.curPos = [nextTarget.pos[0], nextTarget.pos[1], nextTarget.pos[2]];
      ch.curForward = dir;
      ch.hopsLeft--;
      outCtx.setOutLocus(encodeLocus(hopLoc));
      world.pushEventThrottled(`chain:${runId}:${key}`, 0.1, {
        run: runId,
        type: 'chain',
        detail: `chain(${measure}) hop #${ch.hitLoci.length} -> #${nextTarget.id}`,
      });
    }

    if (ch.hopsLeft <= 0) {
      outCtx.consume(0);
      if (ch.hitLoci.length > 0) {
        const refreshed: SpatialLocusData[] = [];
        for (let i = 0; i < ch.hitLoci.length; i++) {
          const loc = ch.hitLoci[i]!;
          refreshed.push(refreshLocusPosition(driver, loc) ?? loc);
        }
        const gains = makeExactEqualGains(refreshed.length);
        for (let i = 0; i < refreshed.length; i++) {
          outCtx.addMatch(encodeLocus(refreshed[i]!), gains[i]!);
        }
      }
      outCtx.close();
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else if (newHops.length > 0 && info.budget > 0) {
      outCtx.consume(0);
      const gains = makeExactEqualGains(newHops.length, 1.0);
      for (let i = 0; i < newHops.length; i++) {
        outCtx.addMatch(encodeLocus(newHops[i]!), gains[i]!);
      }
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else if (ch.hitLoci.length > 0 && info.budget > 0) {
      outCtx.consume(0);
      const lastHop = ch.hitLoci[ch.hitLoci.length - 1]!;
      const fresh = refreshLocusPosition(driver, lastHop) ?? lastHop;
      outCtx.addMatch(encodeLocus(fresh), 1.0);
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: info.budget,
      });
    } else {
      const arc = clampFinite(info.budget, 0, info.budget);
      outCtx.consume(arc);
      if (arc > 0) {
        world.recordAbsorbed(measure, arc, runId);
      }
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: arc,
      });
    }
  },

  close(world, key) {
    world.chains.delete(key);
  },
};

function wave(scanTerrain: boolean): SpatialBehavior {
  return {
    open({ world, driver, runId, key, measure }, info, openCtx, inLoc) {
      const expandSpeed = Math.max(0.5, paramAt(info.params, 0, 10));
      const maxRadius = Math.max(0.5, paramAt(info.params, 1, 8));
      const waveDuration = Math.max(0.15, maxRadius / expandSpeed);
      const waveBandwidth = clamp(18 / waveDuration, 10, 56);
      setEffectiveBandwidth(openCtx, info.topologyBandwidth, waveBandwidth);
      const state = createWaveState(inLoc, Math.max(0.6, expandSpeed * 0.08), 0);
      const initRing = makeSpatialLocusData(state.origin, state.forward, state.normal, {
        shape: { kind: 'ring', innerRadius: 0, outerRadius: 0.25 },
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        tag: 'wave',
      });
      openCtx.setOutLocus(encodeLocus(initRing));
      const hitEntityIds = new Set<string>();
      if (inLoc.sourceId !== undefined) hitEntityIds.add(inLoc.sourceId);
      const surfaceHits = scanTerrain
        ? scanWaveSurfaceHits(
            driver,
            state.origin,
            state.forward,
            state.normal,
            maxRadius,
            inLoc.sourceId,
          )
        : [];
      world.waves.set(key, {
        key,
        runId,
        channelId: info.channelId,
        viewId: world.allocViewId(),
        measure,
        expandSpeed,
        maxRadius,
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        state,
        hitEntityIds,
        hitLoci: [],
        activeHits: [],
        activeHitTtl: 0,
        surfaceHits,
      });
      world.pushEventThrottled(`wave-open:${runId}:${measure}`, 0.2, {
        run: runId,
        type: 'wave',
        detail: `wave(${measure}) maxR=${maxRadius.toFixed(1)}m`,
      });
    },

    stream({ world, driver, runId, key, measure, concept }, info, outCtx) {
      const wv = world.waves.get(key);
      if (!wv) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }

      const stepRes = stepWaveCarrier(wv.state, info.dTau, {
        speed: wv.expandSpeed,
        maxRadius: wv.maxRadius,
      });
      wv.state = stepRes.state;
      const ringLoc = makeSpatialLocusData(
        stepRes.locus.pos,
        stepRes.locus.forward,
        stepRes.locus.normal,
        {
          shape: {
            kind: 'ring',
            innerRadius: stepRes.innerRadius,
            outerRadius: stepRes.outerRadius,
          },
          ...(wv.sourceId !== undefined ? { sourceId: wv.sourceId } : {}),
          tag: 'wave',
        },
      );
      outCtx.setOutLocus(encodeLocus(ringLoc));

      const entities = driver.getEntities();
      const nrm = norm(driver.defaultNormal, [0, 0, 1]);
      const tickHits: SpatialLocusData[] = [];
      for (let i = 0; i < entities.length; i++) {
        const e = entities[i]!;
        if (wv.hitEntityIds.has(e.id)) continue;
        if (measure !== 'cohesion' && e.team === 'ally') continue;
        const d = distInDims(wv.state.origin, e.pos, nrm, driver.dims);
        if (
          d >= Math.max(0, stepRes.innerRadius - e.radius) &&
          d <= stepRes.outerRadius + e.radius
        ) {
          wv.hitEntityIds.add(e.id);
          const outDir = norm(sub(e.pos, wv.state.origin), wv.state.forward);
          const hitLoc = makeSpatialLocusData(e.pos, outDir, wv.state.normal, {
            shape: { kind: 'point' },
            entityId: e.id,
            ...(wv.sourceId !== undefined ? { sourceId: wv.sourceId } : {}),
            tag: 'wave-hit',
          });
          wv.hitLoci.push(hitLoc);
          tickHits.push(hitLoc);
          world.pushRipple({
            pos: e.pos,
            radius: 0.75,
            ttl: 0.35,
            kind: 'contact',
            concept: measure,
            label: 'wave',
          });
        }
      }

      const entityHitCount = wv.hitEntityIds.size - (wv.sourceId !== undefined ? 1 : 0);
      const allowSurfaceHits =
        measure !== 'radiance' || (entities.length === 0 && entityHitCount <= 0);
      if (allowSurfaceHits) {
        for (let i = 0; i < wv.surfaceHits.length; i++) {
          const sh = wv.surfaceHits[i]!;
          if (!sh.fired && wv.state.radius >= sh.dist - 1e-6) {
            sh.fired = true;
            wv.hitLoci.push(sh.locus);
            tickHits.push(sh.locus);
            world.pushRipple({
              pos: sh.locus.pos,
              radius: 0.85,
              ttl: 0.35,
              kind: 'contact',
              concept: measure,
              label: 'wave-surface',
            });
          }
        }
      }

      if (tickHits.length > 0) {
        wv.activeHits = tickHits;
        wv.activeHitTtl = 0.14;
        world.pushEventThrottled(`wave:${runId}:${key}`, 0.2, {
          run: runId,
          type: 'wave',
          detail: `wave(${measure}) r=${wv.state.radius.toFixed(1)}m hits=${wv.hitLoci.length}`,
        });
      }

      if (wv.state.finished) {
        outCtx.consume(0);
        const refreshed: SpatialLocusData[] = [];
        for (let i = 0; i < wv.hitLoci.length; i++) {
          const loc = wv.hitLoci[i]!;
          if (loc.entityId !== undefined) {
            const fresh = refreshLocusPosition(driver, loc, wv.state.origin);
            if (fresh) refreshed.push(fresh);
          } else {
            refreshed.push(loc);
          }
        }
        if (refreshed.length > 0) {
          const gains = makeExactEqualGains(refreshed.length, 0.9);
          for (let i = 0; i < refreshed.length; i++) {
            outCtx.addMatch(encodeLocus(refreshed[i]!), gains[i]!);
          }
        }
        outCtx.close();
        world.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure,
          concept,
          amount: info.budget,
        });
      } else if (wv.activeHits.length > 0 && wv.activeHitTtl > 0 && info.budget > 0) {
        outCtx.consume(0);
        const liveHits: SpatialLocusData[] = [];
        for (let i = 0; i < wv.activeHits.length; i++) {
          const loc = wv.activeHits[i]!;
          if (loc.entityId !== undefined) {
            liveHits.push(refreshLocusPosition(driver, loc, wv.state.origin) ?? loc);
          } else {
            liveHits.push(loc);
          }
        }
        const gains = makeExactEqualGains(liveHits.length, 1.0);
        for (let i = 0; i < liveHits.length; i++) {
          outCtx.addMatch(encodeLocus(liveHits[i]!), gains[i]!);
        }
        wv.activeHitTtl = Math.max(0, wv.activeHitTtl - info.dTau);
        if (wv.activeHitTtl <= 1e-9) wv.activeHits = [];
        world.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure,
          concept,
          amount: info.budget,
        });
      } else {
        const prop = clampFinite(info.budget, 0, info.budget);
        outCtx.consume(prop);
        if (prop > 0) {
          world.recordAbsorbed(measure, prop, runId);
        }
        world.pushPulse({
          channelId: Number(info.channelId),
          runId,
          kind: 'stream',
          measure,
          concept,
          amount: prop,
        });
      }
    },

    close(world, key) {
      world.waves.delete(key);
    },
  };
}

// barrier(strength, upkeep)
const barrier: SpatialBehavior = {
  open({ world, driver, runId, key, measure }, info, openCtx, inLoc) {
    const strength = Math.max(1, paramAt(info.params, 0, 40));
    const upkeep = Math.max(0.5, paramAt(info.params, 1, 10));
    setEffectiveBandwidth(openCtx, info.topologyBandwidth, upkeep);
    const liveLoc = refreshCasterBoundLocus(world, driver, inLoc);
    openCtx.setOutLocus(encodeLocus(liveLoc));
    const driverChId = world.allocDriverChannelId();
    driver.setBarrier(driverChId, liveLoc, measure, strength);
    world.barriers.set(key, {
      key,
      runId,
      channelId: info.channelId,
      driverChannelId: driverChId,
      viewId: world.allocViewId(),
      measure,
      strength,
      upkeep,
      locus: liveLoc,
    });
    world.pushEventThrottled(`bar-open:${runId}:${measure}`, 0.15, {
      run: runId,
      type: 'barrier',
      detail: `barrier(${measure}) raised hp=${strength.toFixed(0)}`,
    });
  },

  stream({ world, driver, runId, key, measure, concept }, info, outCtx) {
    const bar = world.barriers.get(key);
    if (!bar) {
      outCtx.consume(0);
      outCtx.close();
      return;
    }
    world.syncBrokenBarriers();
    if (world.brokenBarrierIds.delete(bar.driverChannelId)) {
      outCtx.consume(0);
      outCtx.close();
      world.pushRipple({
        pos: bar.locus.pos,
        radius: Math.max(1.0, locusEffectiveRadius(bar.locus, 1.5)),
        ttl: 0.5,
        kind: 'contact',
        concept: measure,
        label: 'barrier-broken',
      });
      world.pushEvent({
        run: runId,
        type: 'barrier',
        detail: `barrier(${measure}) shattered by world impact`,
      });
      return;
    }

    const rawInLoc = decodeSpatialLocus(info.inLocus, driver);
    const liveLoc = refreshCasterBoundLocus(world, driver, rawInLoc);
    bar.locus = liveLoc;
    driver.updateBarrier(bar.driverChannelId, liveLoc, bar.strength);
    outCtx.setOutLocus(encodeLocus(liveLoc));
    const upkeepCost = clampFinite(bar.upkeep * info.dTau, 0, info.budget);
    outCtx.consume(upkeepCost);
    world.recordAbsorbed(measure, upkeepCost, runId);
    world.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: 'stream',
      measure,
      concept,
      amount: upkeepCost,
    });
  },

  close(world, key) {
    const bar = world.barriers.get(key);
    if (bar) {
      world.driver.removeBarrier(bar.driverChannelId);
      world.brokenBarrierIds.delete(bar.driverChannelId);
      world.barriers.delete(key);
    }
  },
};

function field(kind: SpatialFieldKind): SpatialBehavior {
  return {
    open({ world, driver, runId, key, measure }, info, openCtx, inLoc) {
      const value = paramAt(info.params, 0, 10);
      const upkeep = Math.max(0.5, paramAt(info.params, 1, 10));
      setEffectiveBandwidth(openCtx, info.topologyBandwidth, upkeep);
      const liveLoc = refreshCasterBoundLocus(world, driver, inLoc);
      openCtx.setOutLocus(encodeLocus(liveLoc));
      const driverChId = world.allocDriverChannelId();
      driver.setField(driverChId, kind, liveLoc, measure, value);
      world.fields.set(key, {
        key,
        runId,
        channelId: info.channelId,
        driverChannelId: driverChId,
        viewId: world.allocViewId(),
        kind,
        measure,
        value,
        upkeep,
        locus: liveLoc,
      });
      world.pushEventThrottled(`fld-open:${runId}:${kind}:${measure}`, 0.15, {
        run: runId,
        type: 'field',
        detail: `${kind}(${measure}) active val=${value.toFixed(1)}`,
      });
    },

    stream({ world, driver, runId, key, measure, concept }, info, outCtx) {
      const fld = world.fields.get(key);
      if (!fld) {
        outCtx.consume(0);
        outCtx.close();
        return;
      }
      const rawInLoc = decodeSpatialLocus(info.inLocus, driver);
      const liveLoc = refreshCasterBoundLocus(world, driver, rawInLoc);
      fld.locus = liveLoc;
      driver.updateField(fld.driverChannelId, liveLoc, fld.value);
      outCtx.setOutLocus(encodeLocus(liveLoc));
      const upkeepCost = clampFinite(fld.upkeep * info.dTau, 0, info.budget);
      outCtx.consume(upkeepCost);
      world.recordAbsorbed(measure, upkeepCost, runId);
      world.pushPulse({
        channelId: Number(info.channelId),
        runId,
        kind: 'stream',
        measure,
        concept,
        amount: upkeepCost,
      });
    },

    close(world, key) {
      const fld = world.fields.get(key);
      if (fld) {
        world.driver.removeField(fld.driverChannelId);
        world.fields.delete(key);
      }
    },
  };
}

// tether(stiffness, maxLength, upkeep)
const tether: SpatialBehavior = {
  open({ world, driver, runId, key, measure }, info, openCtx, inLoc) {
    const stiffness = Math.max(0.5, paramAt(info.params, 0, 18));
    const maxLength = Math.max(0.5, paramAt(info.params, 1, 8));
    const upkeep = Math.max(0.5, paramAt(info.params, 2, 8));
    setEffectiveBandwidth(openCtx, info.topologyBandwidth, upkeep);

    const fromEnt =
      (inLoc.sourceId !== undefined ? driver.getEntity(inLoc.sourceId) : null) ??
      driver.getCasterEntity();
    const isUntargetedOrigin =
      inLoc.tag === undefined ||
      inLoc.tag === 'caster' ||
      inLoc.tag === 'hold' ||
      inLoc.tag === 'scatter';

    let toEnt: SpatialEntitySnapshot | null = null;
    if (inLoc.pairEntityId !== undefined && inLoc.pairEntityId !== fromEnt?.id) {
      toEnt = driver.getEntity(inLoc.pairEntityId);
    } else if (inLoc.entityId !== undefined && inLoc.entityId !== fromEnt?.id) {
      toEnt = driver.getEntity(inLoc.entityId);
    } else {
      // Restrict fallback nearest-entity search on targeted carriers (raycast/projectile/impact)
      // to <= 1.2m so wall misses anchor to the wall point rather than ghost-grabbing across the room.
      const searchRadius = isUntargetedOrigin ? maxLength : 1.2;
      const excl = new Set<string>();
      if (fromEnt) excl.add(fromEnt.id);
      toEnt = findNearestEntity(driver, inLoc.pos, searchRadius, excl, { allowCloaked: true });
    }

    const liveCasterPos = fromEnt ? fromEnt.pos : world.getCasterPos();
    const followCasterFrom = !fromEnt && liveCasterPos !== null;
    const fromPos: Vec3 = liveCasterPos ?? inLoc.pos;
    const toPos: Vec3 = toEnt ? toEnt.pos : (inLoc.pairPos ?? inLoc.pos);
    const driverChId = world.allocDriverChannelId();
    driver.setTether(
      driverChId,
      fromPos,
      toPos,
      fromEnt?.id,
      toEnt?.id,
      measure,
      stiffness,
      maxLength,
    );
    openCtx.setOutLocus(
      encodeLocus(
        makeSpatialLocusData(toPos, inLoc.forward, inLoc.normal, {
          ...(toEnt ? { entityId: toEnt.id } : {}),
          ...(fromEnt ? { sourceId: fromEnt.id, pairEntityId: fromEnt.id } : {}),
          pairPos: fromPos,
          tag: 'tether',
        }),
      ),
    );
    world.tethers.set(key, {
      key,
      runId,
      channelId: info.channelId,
      driverChannelId: driverChId,
      viewId: world.allocViewId(),
      measure,
      stiffness,
      maxLength,
      upkeep,
      followCasterFrom,
      fromPos: [fromPos[0], fromPos[1], fromPos[2]],
      toPos: [toPos[0], toPos[1], toPos[2]],
      ...(fromEnt ? { fromEntityId: fromEnt.id } : {}),
      ...(toEnt ? { toEntityId: toEnt.id } : {}),
    });
    world.pushEventThrottled(`teth-open:${runId}:${measure}`, 0.15, {
      run: runId,
      type: 'tether',
      detail: `tether(${measure}) len=${dist(fromPos, toPos).toFixed(1)}m${toEnt ? ` -> #${toEnt.id}` : ''}`,
    });
  },

  stream({ world, driver, runId, key, measure, concept }, info, outCtx) {
    const t = world.tethers.get(key);
    if (!t) {
      outCtx.consume(0);
      outCtx.close();
      return;
    }
    if (driver.isTetherSnapped?.(t.driverChannelId)) {
      outCtx.consume(0);
      outCtx.close();
      world.pushRipple({
        pos: t.toPos,
        radius: 0.9,
        ttl: 0.4,
        kind: 'contact',
        concept: measure,
        label: 'tether-snapped',
      });
      world.pushEvent({
        run: runId,
        type: 'tether',
        detail: `tether(${measure}) snapped`,
      });
      return;
    }
    const fromEnt = t.fromEntityId ? driver.getEntity(t.fromEntityId) : null;
    const toEnt = t.toEntityId ? driver.getEntity(t.toEntityId) : null;
    if (fromEnt) {
      t.fromPos = [fromEnt.pos[0], fromEnt.pos[1], fromEnt.pos[2]];
    } else if (t.followCasterFrom) {
      const liveCaster = world.getCasterPos();
      if (liveCaster) t.fromPos = [liveCaster[0], liveCaster[1], liveCaster[2]];
    }
    if (toEnt) t.toPos = [toEnt.pos[0], toEnt.pos[1], toEnt.pos[2]];

    const upkeepCost = clampFinite(t.upkeep * info.dTau, 0, info.budget);
    outCtx.consume(upkeepCost);
    world.recordAbsorbed(measure, upkeepCost, runId);
    world.pushPulse({
      channelId: Number(info.channelId),
      runId,
      kind: 'stream',
      measure,
      concept,
      amount: upkeepCost,
    });
  },

  close(world, key) {
    const t = world.tethers.get(key);
    if (t) {
      world.driver.removeTether(t.driverChannelId);
      world.tethers.delete(key);
    }
  },
};

/* ========================================================================= */
/* 9. Immediate and timed sensors                                             */
/* ========================================================================= */

interface SensorEvalResult {
  matched: boolean;
  targetLocus: SpatialLocusData;
  detail: string;
}

type SensorProbe = (
  world: SpatialWorldSession,
  inLoc: SpatialLocusData,
  measure: string,
  param0: number,
  concept: AlchemyConceptName,
) => SensorEvalResult;

const senseSubstance: SensorProbe = ({ driver }, inLoc, measure, param0) => {
  const threshold = Math.max(0.01, param0);
  const res = driver.querySubstance(inLoc, measure);
  const matched = Number.isFinite(res.concentration) && res.concentration >= threshold;
  const targetLocus = makeSpatialLocusData(res.hitPos, inLoc.forward, inLoc.normal, {
    ...(inLoc.shape !== undefined ? { shape: inLoc.shape } : {}),
    ...(res.entityId !== undefined ? { entityId: res.entityId } : {}),
    ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
    tag: `sense:${measure}`,
  });
  return {
    matched,
    targetLocus,
    detail: `sense_substance(${measure})=${res.concentration.toFixed(2)}/${threshold.toFixed(2)}`,
  };
};

function isHostileEntity(
  e: SpatialEntitySnapshot,
  casterTeam: string,
  hasEnemiesInWorld: boolean,
): boolean {
  if (e.cloaked) return false;
  if (e.team === casterTeam || e.team === 'ally') return false;
  return e.team === 'enemy' || (!hasEnemiesInWorld && e.team === 'neutral');
}

function senseEntities(
  matches: (
    e: SpatialEntitySnapshot,
    casterTeam: string,
    inLoc: SpatialLocusData,
    hasEnemiesInWorld: boolean,
  ) => boolean,
  opts?: { preferInjuredAlly?: boolean },
): SensorProbe {
  return ({ driver }, inLoc, _measure, param0, concept) => {
    const entities = driver.getEntities();
    const minCount = Math.max(1, Math.floor(param0));
    const caster =
      (inLoc.sourceId !== undefined ? driver.getEntity(inLoc.sourceId) : null) ??
      driver.getCasterEntity();
    const casterId = caster?.id ?? inLoc.sourceId;
    const casterTeam = caster?.team ?? 'player';
    const hasEnemies = entities.some((ent) => ent.team === 'enemy');
    const matchesPredicate = (e: SpatialEntitySnapshot) =>
      matches(e, casterTeam, inLoc, hasEnemies);

    const rawBoundEntity =
      inLoc.entityId !== undefined ? driver.getEntity(inLoc.entityId) : null;
    const boundInsideArea =
      rawBoundEntity !== null &&
      (!inLoc.shape ||
        inLoc.shape.kind === 'point' ||
        pointInSpatialLocus(rawBoundEntity.pos, inLoc, driver.dims, rawBoundEntity.radius).inside);
    const boundEntity = boundInsideArea ? rawBoundEntity : null;
    const boundIsFullHpCaster =
      opts?.preferInjuredAlly &&
      boundEntity !== null &&
      boundEntity.id === casterId &&
      boundEntity.maxHp > 0 &&
      boundEntity.hp >= boundEntity.maxHp - 1e-6;
    if (boundEntity && !boundIsFullHpCaster && matchesPredicate(boundEntity) && minCount <= 1) {
      return {
        matched: true,
        targetLocus: makeSpatialLocusData(boundEntity.pos, inLoc.forward, inLoc.normal, {
          shape: { kind: 'point' },
          entityId: boundEntity.id,
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: concept,
        }),
        detail: `${concept} bound=${boundEntity.id}`,
      };
    }

    let count = 0;
    let bestEntity: SpatialEntitySnapshot | null = null;
    let bestTier = Infinity;
    let bestScore = Infinity;

    const scoreCandidate = (e: SpatialEntitySnapshot, d: number): [number, number] => {
      if (!opts?.preferInjuredAlly) return [0, d];
      const injured = e.maxHp > 0 && e.hp < e.maxHp - 1e-6;
      const ratio = e.maxHp > 0 ? e.hp / e.maxHp : 1;
      if (injured) {
        // Priority 0: injured teammates/allies (lowest HP ratio first, preferring non-caster allies on tie)
        return [0, ratio + (e.id === casterId ? 0.01 : 0) + d * 1e-4];
      }
      if (e.id !== casterId) {
        // Priority 1: healthy non-caster allies
        return [1, d];
      }
      // Priority 2: full-HP caster (only when no other ally is in range)
      return [2, d];
    };

    const consider = (e: SpatialEntitySnapshot, d: number): void => {
      const [tier, score] = scoreCandidate(e, d);
      if (tier < bestTier || (tier === bestTier && score < bestScore)) {
        bestTier = tier;
        bestScore = score;
        bestEntity = e;
      }
    };

    if (boundEntity && matchesPredicate(boundEntity)) {
      count = 1;
      consider(boundEntity, 0);
    }

    for (let i = 0; i < entities.length; i++) {
      const e = entities[i]!;
      if (boundEntity && e.id === boundEntity.id) continue;
      if (!matchesPredicate(e)) continue;

      const test = pointInSpatialLocus(e.pos, inLoc, driver.dims, e.radius);
      if (!test.inside) continue;
      count++;
      consider(e, test.dist);
    }

    const chosenEntity = bestEntity as SpatialEntitySnapshot | null;
    const matched = count >= minCount;
    const targetLocus = chosenEntity
      ? makeSpatialLocusData(chosenEntity.pos, inLoc.forward, inLoc.normal, {
          shape: { kind: 'point' },
          entityId: chosenEntity.id,
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: concept,
        })
      : inLoc;
    return {
      matched,
      targetLocus,
      detail: `${concept} count=${count}/${minCount}`,
    };
  };
}

type VitalityTeamMode = 'auto' | 'friendly' | 'hostile';

function makeSenseVitality(mode: VitalityTeamMode): SensorProbe {
  return ({ driver }, inLoc, measure, param0) => {
    const entities = driver.getEntities();
    const hpRatio = clamp(param0, 0.01, 1);
    const caster =
      (inLoc.sourceId !== undefined ? driver.getEntity(inLoc.sourceId) : null) ??
      driver.getCasterEntity();
    const casterId = caster?.id ?? inLoc.sourceId;
    const casterTeam = caster?.team ?? 'player';
    const hasEnemies = entities.some((ent) => ent.team === 'enemy');

    let effectiveMode: 'friendly' | 'hostile' | 'any';
    if (mode !== 'auto') {
      effectiveMode = mode;
    } else if (
      measure === 'cohesion' ||
      inLoc.tag === 'sense_ally' ||
      inLoc.tag === 'caster'
    ) {
      effectiveMode = 'friendly';
    } else if (
      HOSTILE_VITALITY_MEASURES.has(measure) ||
      inLoc.tag === 'sense_hostile' ||
      inLoc.tag === 'wave-hit' ||
      inLoc.tag === 'impact' ||
      inLoc.tag === 'pierce' ||
      inLoc.tag === 'bounce' ||
      inLoc.tag === 'boomerang-hit' ||
      inLoc.tag === 'chain' ||
      inLoc.tag === 'raycast'
    ) {
      effectiveMode = 'hostile';
    } else {
      effectiveMode = 'any';
    }

    const acceptsTeam = (e: SpatialEntitySnapshot): boolean => {
      if (effectiveMode === 'friendly') {
        if (inLoc.tag === 'caster' && casterId !== undefined) {
          return e.id === casterId;
        }
        return e.team === 'ally' || e.team === casterTeam;
      }
      if (effectiveMode === 'hostile') {
        return isHostileEntity(e, casterTeam, hasEnemies);
      }
      return !e.cloaked || e.id === inLoc.sourceId;
    };

    let bestEntity: SpatialEntitySnapshot | null = null;
    let lowestRatio = Infinity;

    // Prioritize explicitly bound entity if present and team-compatible
    if (inLoc.entityId !== undefined) {
      const bound = driver.getEntity(inLoc.entityId);
      if (bound && acceptsTeam(bound) && bound.maxHp > 0 && bound.hp / bound.maxHp <= hpRatio) {
        bestEntity = bound;
        lowestRatio = bound.hp / bound.maxHp;
      }
    }

    if (!bestEntity && inLoc.tag !== 'caster') {
      for (let i = 0; i < entities.length; i++) {
        const e = entities[i]!;
        if (!acceptsTeam(e)) continue;
        if (!(e.maxHp > 0)) continue;
        const ratio = e.hp / e.maxHp;
        if (ratio > hpRatio) continue;
        const test = pointInSpatialLocus(e.pos, inLoc, driver.dims, e.radius);
        if (!test.inside) continue;
        if (ratio < lowestRatio) {
          lowestRatio = ratio;
          bestEntity = e;
        }
      }
    }

    const matched = bestEntity !== null;
    const targetLocus = bestEntity
      ? makeSpatialLocusData(bestEntity.pos, inLoc.forward, inLoc.normal, {
          shape: { kind: 'point' },
          entityId: bestEntity.id,
          ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
          tag: 'sense_vitality',
        })
      : inLoc;
    return {
      matched,
      targetLocus,
      detail: `sense_vitality(${effectiveMode}) ratio=${matched ? lowestRatio.toFixed(2) : 'none'}/${hpRatio.toFixed(2)}`,
    };
  };
}

const senseVitality: SensorProbe = makeSenseVitality('auto');

const senseMotion: SensorProbe = (world, inLoc, _measure, param0) => {
  const driver = world.driver;
  const entities = driver.getEntities();
  const skipSource = inLoc.shape?.kind === 'ring' || inLoc.tag === 'caster';
  const includeSource =
    !skipSource &&
    inLoc.entityId !== undefined &&
    inLoc.sourceId !== undefined &&
    inLoc.entityId === inLoc.sourceId;
  const minSpeed = Math.max(0.1, param0);
  let fastestPos: Vec3 | null = null;
  let fastestEntityId: string | undefined;
  let fastestSpeed = 0;

  if (inLoc.entityId !== undefined) {
    const bound = driver.getEntity(inLoc.entityId);
    if (
      bound &&
      !(skipSource && inLoc.sourceId !== undefined && bound.id === inLoc.sourceId) &&
      (!bound.cloaked || bound.id === inLoc.sourceId) &&
      pointInSpatialLocus(bound.pos, inLoc, driver.dims, bound.radius).inside
    ) {
      const spd = len(bound.vel);
      if (spd >= minSpeed) {
        fastestSpeed = spd;
        fastestPos = bound.pos;
        fastestEntityId = bound.id;
      }
    }
  }

  if (fastestPos === null) {
    for (let i = 0; i < entities.length; i++) {
      const e = entities[i]!;
      if (e.cloaked) continue;
      if (!includeSource && inLoc.sourceId !== undefined && e.id === inLoc.sourceId) continue;
      const spd = len(e.vel);
      if (spd < minSpeed) continue;
      const test = pointInSpatialLocus(e.pos, inLoc, driver.dims, e.radius);
      if (!test.inside) continue;
      if (spd > fastestSpeed) {
        fastestSpeed = spd;
        fastestPos = e.pos;
        fastestEntityId = e.id;
      }
    }

    const casterPos =
      (inLoc.sourceId !== undefined ? driver.getEntity(inLoc.sourceId)?.pos : undefined) ??
      world.getCasterPos();
    const nrm = norm(driver.defaultNormal, [0, 0, 1]);
    const areaR = locusEffectiveRadius(inLoc, 0);
    const ownShotSafeDist = Math.max(2.5, Math.min(4.8, areaR * 0.72));
    const isOwnNearbyShot = (
      carrierSourceId: string | undefined,
      carrierPos: Vec3,
      carrierOrigin: Vec3,
    ): boolean => {
      if (!casterPos) return false;
      const sameCaster =
        (inLoc.sourceId !== undefined && carrierSourceId === inLoc.sourceId) ||
        (inLoc.sourceId === undefined &&
          distInDims(carrierOrigin, casterPos, nrm, driver.dims) <= 1.2);
      if (!sameCaster) return false;
      return distInDims(carrierPos, casterPos, nrm, driver.dims) < ownShotSafeDist;
    };

    // Also detect live projectiles / boomerangs moving through inLoc
    for (const proj of world.projectiles.values()) {
      const spd = len(proj.state.vel);
      if (spd < minSpeed) continue;
      if (isOwnNearbyShot(proj.sourceId, proj.state.pos, proj.state.origin)) continue;
      const test = pointInSpatialLocus(proj.state.pos, inLoc, driver.dims, proj.radius);
      if (test.inside && spd > fastestSpeed) {
        fastestSpeed = spd;
        fastestPos = proj.state.pos;
        fastestEntityId = undefined;
      }
    }
    for (const boom of world.boomerangs.values()) {
      const spd = len(boom.state.vel);
      if (spd < minSpeed) continue;
      if (isOwnNearbyShot(boom.sourceId, boom.state.pos, boom.state.origin)) continue;
      const test = pointInSpatialLocus(boom.state.pos, inLoc, driver.dims, boom.radius);
      if (test.inside && spd > fastestSpeed) {
        fastestSpeed = spd;
        fastestPos = boom.state.pos;
        fastestEntityId = undefined;
      }
    }
  }

  const matched = fastestPos !== null;
  const targetLocus = fastestPos
    ? makeSpatialLocusData(fastestPos, inLoc.forward, inLoc.normal, {
        shape: { kind: 'point' },
        ...(fastestEntityId !== undefined ? { entityId: fastestEntityId } : {}),
        ...(inLoc.sourceId !== undefined ? { sourceId: inLoc.sourceId } : {}),
        tag: 'sense_motion',
      })
    : inLoc;
  return {
    matched,
    targetLocus,
    detail: `sense_motion speed=${fastestSpeed.toFixed(2)}/${minSpeed.toFixed(2)}`,
  };
};

function sensor(probe: SensorProbe): SpatialBehavior {
  const immediate = directAction(({ world, runId, concept, measure, params, inLoc, outCtx, budget }) => {
    const param0 = paramAt(params, 0, 1);
    const liveInLoc = refreshCasterBoundLocus(world, world.driver, inLoc);
    const res = probe(world, liveInLoc, measure, param0, concept);
    outCtx.consume(0);
    if (res.matched) {
      const enc = encodeLocus(res.targetLocus);
      outCtx.setOutLocus(enc);
      outCtx.addMatch(enc, 1.0);
      if (dist(liveInLoc.pos, res.targetLocus.pos) > 1.2) {
        world.pushTransientBeam(runId, liveInLoc.pos, res.targetLocus.pos, 'teleport', 0.12, 0.32);
      }
      world.pushRipple({
        pos: res.targetLocus.pos,
        radius: Math.max(0.7, locusEffectiveRadius(liveInLoc, 0.9)),
        ttl: 0.35,
        kind: 'match',
        concept: measure,
        label: concept,
      });
      world.pushEvent({
        run: runId,
        type: 'sensor',
        detail: `${res.detail} triggered`,
      });
    }
    return budget;
  });

  return {
    open({ world, driver, key, runId, measure, concept }, info, openCtx, inLoc) {
      const param0 = paramAt(info.params, 0, 1);
      const timeout = Math.max(0, paramAt(info.params, 1, 0));
      if (timeout > 0) {
        setEffectiveBandwidth(openCtx, info.topologyBandwidth, 0);
        const liveLoc = refreshCasterBoundLocus(world, driver, inLoc);
        openCtx.setOutLocus(encodeLocus(liveLoc));
        world.sensors.set(key, {
          key,
          runId,
          channelId: info.channelId,
          viewId: world.allocViewId(),
          concept,
          measure,
          param0,
          timeout,
          elapsed: 0,
          locus: liveLoc,
        });
      }
    },
    pulse: immediate.pulse,
    stream(ch, info, outCtx) {
      const { world, driver, key, runId, measure, concept } = ch;
      const sensor = world.sensors.get(key);
      if (!sensor) return immediate.stream(ch, info, outCtx);
      const rawInLoc = decodeSpatialLocus(info.inLocus, driver);
      const inLoc = refreshCasterBoundLocus(world, driver, rawInLoc);
      sensor.locus = inLoc;
      outCtx.setOutLocus(encodeLocus(inLoc));
      sensor.elapsed += info.dTau;

      const evalRes = probe(world, inLoc, measure, sensor.param0, concept);
      if (evalRes.matched) {
        const enc = encodeLocus(evalRes.targetLocus);
        outCtx.setOutLocus(enc);
        outCtx.addMatch(enc, 1.0);
        outCtx.close();
        world.pushRipple({
          pos: evalRes.targetLocus.pos,
          radius: Math.max(0.9, locusEffectiveRadius(inLoc, 1.1)),
          ttl: 0.45,
          kind: 'fire',
          concept: measure,
          label: sensor.concept,
        });
        world.pushEvent({
          run: runId,
          type: 'sensor',
          detail: `${evalRes.detail} triggered`,
        });
      } else if (sensor.elapsed >= sensor.timeout - 1e-9) {
        outCtx.close();
        world.pushRipple({
          pos: inLoc.pos,
          radius: Math.max(0.7, locusEffectiveRadius(inLoc, 0.9)),
          ttl: 0.35,
          kind: 'rest',
          concept: measure,
          label: `${sensor.concept}-timeout`,
        });
      }
    },
    close(world, key) {
      world.sensors.delete(key);
    },
  };
}

/* ========================================================================= */
/* 10. OGMR Specialized Spatial Adapter Factory                              */
/* ========================================================================= */

const spatialBehaviors: Record<AlchemyConceptName, SpatialBehavior> = {
  hold,
  pulse_repeat: pulseRepeat,
  split_echo: directAction(splitEcho),

  area_polygon: areaPolygon,
  area_cone: areaCone,
  area_wall: areaWall,
  area_ring: areaRing,
  bind_caster: bindCaster,
  bind_surface: bindSurface,
  scatter: directAction(scatter),
  raycast,

  projectile,
  boomerang,
  orbit,
  chain,
  wave: wave(false),
  teleport: directAction(teleport),
  swap: directAction(swap),
  launch: directAction(launch),
  tether,
  barrier,

  attract: field('attract'),
  repel: field('repel'),
  vortex: field('vortex'),
  levitate: field('levitate'),
  accelerate: field('accelerate'),
  damp: field('damp'),
  weaken: field('weaken'),
  anchor: field('anchor'),
  cloak: field('cloak'),

  sense_entity: sensor(
    senseEntities((e, _team, loc) =>
      !e.cloaked && (loc.entityId === loc.sourceId || e.id !== loc.sourceId),
    ),
  ),
  sense_hostile: sensor(
    senseEntities((e, team, _loc, hasEnemies) => isHostileEntity(e, team, hasEnemies)),
  ),
  sense_ally: sensor(
    senseEntities((e, team) => e.team === 'ally' || e.team === team, {
      preferInjuredAlly: true,
    }),
  ),
  sense_substance: sensor(senseSubstance),
  sense_vitality: sensor(senseVitality),
  sense_motion: sensor(senseMotion),

  manifest: manifest(manifestRadius),
  transmute: emitter(transmute),
  excavate: directAction(excavate),
  dispel: directAction(dispel),
  imbue: directAction(imbue),
  catalyze: directAction(catalyze),
  distill: directAction(distill),
  alloy: directAction(alloy),
};

function hasSpatialBehavior(name: string): name is AlchemyConceptName {
  return Object.hasOwn(spatialBehaviors, name);
}

// These driver operations use the incoming measure as the material or reagent.
const materialConcepts = new Set<AlchemyConceptName>([
  'transmute', 'imbue', 'catalyze', 'distill', 'alloy',
]);

// Preserve the dominant shape (including implicit vs explicit points), paired
// endpoints and weighted identifiers as well as the normalized spatial frame.
function spatialMerge(
  accepts: (locus: SpatialLocusData) => boolean,
): MergeLociFn<SpatialWorldSession> {
  return (_world, entries, sink) => {
    const decoded: Array<{ locus: SpatialLocusData; weight: number }> = [];
    for (const { locus, weight } of entries) {
      if (!(weight > 0) || !Number.isFinite(weight)) continue;
      const loc = decodeLocus(locus);
      if (isSpatialLocus(loc) && accepts(loc)) decoded.push({ locus: loc, weight });
    }
    if (!decoded.length) return false;
    sink.write(encodeLocus(mergeSpatialLociWeighted(decoded)));
    return true;
  };
}

export function createSpatialAdapter(
  ctx: Context,
  lexicon: CompiledLexicon,
): Adapter<SpatialWorldSession> {
  using ab = new AdapterBuilder<SpatialWorldSession>(ctx);
  ab.setStrictFlags(
    AdapterStrictFlags.IN |
    AdapterStrictFlags.OUT_CONCEPT |
    AdapterStrictFlags.OUT_NONE |
    AdapterStrictFlags.LOCUS_TOTAL,
  );
  ab.setUnhandledLocusPolicy(UnhandledLocusPolicy.REST);
  ab.setClassifyLocus((_world, bytes) => classifySpatialLocus(bytes));

  for (const [measureId, measureName] of lexicon.measureNames) {
    if (isPrototypeKeyMeasure(measureName)) {
      throw new Error(
        `createSpatialAdapter: unsupported prototype-key measure "${measureName}"`,
      );
    }
    ab.setInHandler(LOCUS_TAG_ANY, measureId, makeSpatialInHandler(measureName));
    const none = makeSpatialOutNoneHandler(measureName);
    ab.setOutHandler(LOCUS_TAG_ANY, measureId, CONCEPT_ID_NONE, none);
  }
  if (lexicon.measureNames.size === 0) {
    // Native build requires at least one IN step. No graph in a measureless
    // lexicon can open this channel, and it cannot supply any measure.
    ab.setInHandler(LOCUS_TAG_ANY, 0xffff_ffff, { step: (_world, _info, inCtx) => inCtx.close() });
  }

  const resolveMeasure: MeasureName = (id) => lexicon.measureNames.get(id) ?? `measure#${id}`;
  for (const [conceptId, conceptName] of lexicon.conceptNames) {
    if (!hasSpatialBehavior(conceptName)) {
      throw new Error(`Unknown spatial concept "${conceptName}" (id ${conceptId}) in ${lexicon.id}`);
    }
    const behavior = spatialBehaviors[conceptName];
    const handler = makeSpatialOutHandler(conceptName, resolveMeasure, behavior);
    ab.setOutHandler(LOCUS_TAG_ANY, MEASURE_ID_NONE, conceptId, handler);

    if (conceptName === 'manifest') {
      for (const tag of Object.values(SPATIAL_LOCUS_TAG)) {
        const delivery = makeSpatialOutHandler(conceptName, resolveMeasure, manifest(deliveryRadii[tag]));
        ab.setOutHandler(tag, MEASURE_ID_NONE, conceptId, delivery);
      }
    } else if (conceptName === 'sense_vitality') {
      for (const [measureId, measureName] of lexicon.measureNames) {
        if (measureName === 'cohesion') {
          const exact = makeSpatialOutHandler(
            conceptName,
            () => measureName,
            sensor(makeSenseVitality('friendly')),
          );
          ab.setOutHandler(LOCUS_TAG_ANY, measureId, conceptId, exact);
        } else if (HOSTILE_VITALITY_MEASURES.has(measureName)) {
          const exact = makeSpatialOutHandler(
            conceptName,
            () => measureName,
            sensor(makeSenseVitality('hostile')),
          );
          ab.setOutHandler(LOCUS_TAG_ANY, measureId, conceptId, exact);
        }
      }
    } else if (conceptName === 'wave' || materialConcepts.has(conceptName)) {
      for (const [measureId, measureName] of lexicon.measureNames) {
        // Only terrain-coupled waves scan for and deliver surface hits.
        if (conceptName === 'wave' && !WAVE_TERRAIN_MEASURES.has(measureName)) continue;
        const specialized = conceptName === 'wave' ? wave(true) : behavior;
        const exact = makeSpatialOutHandler(conceptName, () => measureName, specialized);
        ab.setOutHandler(LOCUS_TAG_ANY, measureId, conceptId, exact);
      }
    }
  }

  const { POINT, POLYGON, CONE, WALL, RING } = SPATIAL_LOCUS_TAG;
  ab.setMergeLociForLocus(POINT, spatialMerge(({ shape }) => !shape || shape.kind === 'point'));
  ab.setMergeLociForLocus(POLYGON, spatialMerge((loc) => loc.shape?.kind === 'polygon'));
  ab.setMergeLociForLocus(CONE, spatialMerge((loc) => loc.shape?.kind === 'cone'));
  ab.setMergeLociForLocus(WALL, spatialMerge((loc) => loc.shape?.kind === 'wall'));
  ab.setMergeLociForLocus(RING, spatialMerge((loc) => loc.shape?.kind === 'ring'));
  ab.setMergeLoci(spatialMerge(() => true));

  ab.setDiagnostic((world, diag: DiagnosticInfo) => {
    world.ledger.diagnostics++;
    const runId = diag.sourceTag !== 0n ? Number(diag.sourceTag) : world.activeRunId;
    world.pushEvent({
      run: runId,
      type: 'diagnostic',
      detail: `code=${diag.code} ch=${diag.channelId} reported=${diag.reported} clamped=${diag.clamped}`,
    });
  });

  ab.setCancelResidual((world, info: CancelResidualInfo) => {
    if (!(info.amount > 0) || !Number.isFinite(info.amount)) return;
    const measureName = resolveMeasure(info.measureId);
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
