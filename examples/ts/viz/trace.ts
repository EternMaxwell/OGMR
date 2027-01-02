/**
 * Deterministic OGMR v1.0.0 Trace Runner & Overview Matrix Summarizer (`viz/trace.ts`).
 *
 * Compiles any `ogmr-graph/1.0.0` document across the 5-lexicon `CompiledLexiconRegistry`
 * through the native OGMR runtime (enforcing strict layer validation against `doc.lexicon` before
 * building on the world's runtime lexicon), creates an isolated `Scene` via
 * `worlds/scenes.ts`, executes deterministically at `dt = 1/30`, collects world
 * drawables, carrier/beam trajectories, emitter/modifier/gate regions, events, and
 * exact open-system conservation ledgers, and guarantees full disposal of both native
 * handles and Rapier3D WASM worlds.
 */
import {
  Adapter,
  Context,
  ExecutionState,
  Graph,
  OgmrError,
} from '@ogmr/node';
import {
  compileGraphDoc,
  isLexiconId,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
} from '../presets/lexicon.ts';
import type { LexiconId, V1GraphDoc } from '../presets/types.ts';
import { isSpatialLocus, type SpatialShape } from '../kits/locus.ts';
import type { Vec3 } from '../kits/vec.ts';
import type { OccultSession } from '../worlds/occult/adapter.ts';
import {
  createScene,
  type DomainKind,
  type LiveWorldView,
  type LocusOverride,
  type WorldRipple,
} from '../worlds/scenes.ts';
import type { SocialSession } from '../worlds/social/adapter.ts';
import type { SpatialWorldSession } from '../worlds/spatial-adapter.ts';
import { CATALOGUE_BY_ID } from './catalogue.ts';
import { lookOf, type Drawable, type Panel } from './draw.ts';
import {
  describeLexiconWorldIncompatibility,
  flattenGraphDoc,
  formatValidationError,
  isAutoInNode,
  isCompiledLexiconRegistry,
  isLexiconCompatibleWithWorld,
  type FormattedValidationError,
} from './lexicons-api.ts';

/* ========================================================================= */
/* 1. Public Trace & Summary Contracts                                       */
/* ========================================================================= */

export interface RecordTraceOptions {
  preset?: string;
  budget?: number;
  actions?: readonly string[];
  yaw?: number;
  pitch?: number;
  actorId?: string;
  dt?: number;
  every?: number;
  maxSeconds?: number;
  settle?: number;
  seed?: number;
  spatialAdapter?: Adapter<SpatialWorldSession>;
  socialAdapter?: Adapter<SocialSession>;
  occultAdapter?: Adapter<OccultSession>;
}

export interface TraceCastInfo {
  origin?: Vec3;
  forward?: Vec3;
  actorId?: string;
  budget: number;
}

export interface TracePath {
  payload: string | null;
  pts: Vec3[];
}

export interface TraceArea {
  kind: 'emitter' | 'modifier' | 'gate';
  pos: Vec3;
  forward?: Vec3;
  radius: number;
  coneCos: number;
  shape?: SpatialShape;
  concept?: string;
  sign?: number;
  strength?: number;
  trigger?: string;
  path?: Vec3[];
}

export interface TraceSummaryEvent {
  t: number;
  type: string;
  detail: string;
  pos?: Vec3;
  actorId?: string;
}

export interface TraceFrame {
  t: number;
  view: LiveWorldView;
  draw: Drawable[];
  inflow: Record<string, number>;
  absorbed: Record<string, number>;
  unhandled: Record<string, number>;
  held: number;
  cancelled: number;
  cancelledByMeasure: Record<string, number>;
  delivered: Record<string, number>;
  net: Record<string, number>;
}

export interface TraceRunStats {
  done: boolean;
  cancelled: boolean;
  t: number;
  error: string | null;
  validationError?: FormattedValidationError | null;
  adapterErrors: number;
  imbalance: number;
  delivered: number;
  inflow: number;
  unhandled: number;
  cancelledFlux: number;
  held: number;
  diagnostics: number;
}

export interface TraceResult {
  world: string;
  domain: DomainKind;
  lexiconId: LexiconId;
  graphLexicon: LexiconId;
  compatible: boolean;
  panels: Panel[];
  key: Array<[string, string]>;
  cast: TraceCastInfo;
  graph: V1GraphDoc;
  first: Drawable[];
  last: Drawable[];
  frames: TraceFrame[];
  paths: TracePath[];
  areas: TraceArea[];
  events: TraceSummaryEvent[];
  inflow: Record<string, number>;
  absorbed: Record<string, number>;
  unhandled: Record<string, number>;
  held: number;
  cancelled: number;
  cancelledByMeasure: Record<string, number>;
  dissipated: Record<string, number>;
  diagnostics: number;
  maxImbalance: number;
  delivered: Record<string, number>;
  net: Record<string, number>;
  metrics: {
    before: Record<string, number>;
    after: Record<string, number>;
  };
  result: TraceRunStats;
}

export interface TraceSummary {
  world: string;
  domain: DomainKind;
  lexiconId: LexiconId;
  graphLexicon: LexiconId;
  compatible: boolean;
  panels: Panel[];
  cast: TraceCastInfo;
  result: TraceRunStats;
  first: Drawable[];
  last: Drawable[];
  paths: TracePath[];
  areas: TraceArea[];
  events: TraceSummaryEvent[];
  delivered: Record<string, number>;
  net: Record<string, number>;
  inflow: Record<string, number>;
  absorbed: Record<string, number>;
  unhandled: Record<string, number>;
  held: number;
  cancelled: number;
  cancelledByMeasure: Record<string, number>;
  dissipated: Record<string, number>;
  diagnostics: number;
  maxImbalance: number;
}

/* ========================================================================= */
/* 2. Reachable-Only Graph Inspection Helpers (Measures & Continuous Flows)  */
/* ========================================================================= */

function resolveHelperLexicon(
  doc: V1GraphDoc,
  bundleOrRegistry?: CompiledLexicon | CompiledLexiconRegistry,
): CompiledLexicon | undefined {
  if (!bundleOrRegistry) return undefined;
  return isCompiledLexiconRegistry(bundleOrRegistry)
    ? bundleOrRegistry.forGraph(doc)
    : bundleOrRegistry;
}

/**
 * Maps every measure referenced in `doc` to `+1` (OGMR v1.0.0 uses distinct positive
 * domain measures with zero synthetic negative-sign parameters).
 */
export function extractMeasureSigns(
  doc: V1GraphDoc,
  bundle?: CompiledLexicon | CompiledLexiconRegistry,
): Map<string, number> {
  const signs = new Map<string, number>();
  const flat = flattenGraphDoc(doc, resolveHelperLexicon(doc, bundle));
  for (let i = 0; i < flat.nodes.length; i++) {
    const n = flat.nodes[i]!.node;
    const measure =
      typeof n.measure === 'string' && n.measure.length > 0
        ? n.measure
        : (flat.inferredMeasures[i] ?? null);
    if (measure) {
      signs.set(measure, 1);
    }
  }
  return signs;
}

const PULSE_ONLY_CONCEPTS: ReadonlySet<string> = new Set([
  'hold',
  'pulse_repeat',
  'chain',
  'propagate',
  'walk_bloodline',
  'walk_covenant',
  'walk_resonance',
  'walk_curse',
]);

const SENSOR_TIMEOUT_INDEX: Readonly<Record<string, number>> = {
  sense_entity: 1,
  sense_hostile: 1,
  sense_ally: 1,
  sense_substance: 1,
  sense_vitality: 1,
  sense_motion: 1,
  sense_measure: 1,
  sense_leader: 0,
  sense_swing: 0,
  divine_entity: 1,
  divine_measure: 1,
  divine_tie: 0,
};

const STREAMING_MATCH_CONCEPTS: ReadonlySet<string> = new Set([
  'scatter',
  'split_echo',
  'raycast',
  ...Object.keys(SENSOR_TIMEOUT_INDEX),
]);

function readSensorTimeout(concept: string, params: unknown): number {
  const idx = SENSOR_TIMEOUT_INDEX[concept];
  if (idx === undefined) return 0;
  if (Array.isArray(params)) {
    const raw = params[idx];
    return typeof raw === 'number' && Number.isFinite(raw) ? raw : 0;
  }
  if (params && typeof params === 'object') {
    const raw = (params as Record<string, unknown>).timeout;
    return typeof raw === 'number' && Number.isFinite(raw) ? raw : 0;
  }
  return 0;
}

function readManifestRate(params: unknown): number {
  if (Array.isArray(params)) {
    const raw = params[0];
    return typeof raw === 'number' && Number.isFinite(raw) ? raw : 0;
  }
  if (params && typeof params === 'object') {
    const raw = (params as Record<string, unknown>).rate;
    return typeof raw === 'number' && Number.isFinite(raw) ? raw : 0;
  }
  return 0;
}

/**
 * Returns `true` when `doc` drives a continuous `projectile` beam (fed from an AUTO IN
 * node without crossing any LIF `threshold > 0`, true pulse-emitting concept, or timed
 * sealed sensor) or a continuous rate-controlled `manifest` / `transmute` emitter (`rate > 0`).
 */
export function hasContinuousJet(
  doc: V1GraphDoc,
  bundle?: CompiledLexicon | CompiledLexiconRegistry,
): boolean {
  const flat = flattenGraphDoc(doc, resolveHelperLexicon(doc, bundle));
  const nodeCount = flat.nodes.length;
  if (nodeCount === 0) return false;

  const inDegree = new Array<number>(nodeCount).fill(0);
  const outEdges: Array<Array<{ to: number; exit: string }>> = Array.from(
    { length: nodeCount },
    () => [],
  );

  for (const edge of flat.edges) {
    inDegree[edge.toFlatIdx] = (inDegree[edge.toFlatIdx] ?? 0) + 1;
    outEdges[edge.fromFlatIdx]!.push({ to: edge.toFlatIdx, exit: edge.exit });
  }

  const visited = new Uint8Array(nodeCount);
  const queue: number[] = [];

  for (let i = 0; i < nodeCount; i++) {
    const fn = flat.nodes[i]!;
    if (isAutoInNode(fn.node, inDegree[i] ?? 0)) {
      visited[i] = 1;
      queue.push(i);
    }
  }

  while (queue.length > 0) {
    const u = queue.shift()!;
    const n = flat.nodes[u]!.node;
    const threshold =
      typeof n.threshold === 'number' && Number.isFinite(n.threshold) ? n.threshold : 0;
    if (threshold > 0) {
      // LIF gate converts continuous inflow into discrete pulses.
      continue;
    }

    const concept = typeof n.concept === 'string' ? n.concept : null;
    if (concept === 'projectile') {
      return true;
    }
    if (concept === 'manifest' || concept === 'transmute') {
      if (readManifestRate(n.params) > 0) {
        return true;
      }
    }
    if (concept === 'raycast') {
      // Sustained cutting/laser beams (e.g., luminous-drill, plasma-cutter, digging-bolt)
      // route `raycast --match-->` directly into un-gated `excavate`/`manifest` effects
      // without intermediate targeting/delay/teleport/swap/area-shaper stages.
      let hasDirectBeamEffect = false;
      let hasNonBeamTarget = false;
      for (const edge of outEdges[u]!) {
        if (edge.exit !== 'match') continue;
        const tn = flat.nodes[edge.to]!.node;
        const tThresh =
          typeof tn.threshold === 'number' && Number.isFinite(tn.threshold) ? tn.threshold : 0;
        const tc = typeof tn.concept === 'string' ? tn.concept : null;
        if (tThresh > 0 || tc === null) {
          hasNonBeamTarget = true;
        } else if (tc === 'excavate' || tc === 'manifest') {
          hasDirectBeamEffect = true;
        } else {
          hasNonBeamTarget = true;
        }
      }
      if (hasDirectBeamEffect && !hasNonBeamTarget) {
        return true;
      }
    }
    if (concept === 'area_cone') {
      // Sustained cutting/spray cones (e.g., chainsaw, flame-cone, acid-terrain-melt, liquid jets)
      // route `area_cone --flow-->` directly into un-gated `manifest`/`excavate` effects
      // without `barrier`, `hold`, `pulse_repeat`, `launch`, or `repel` stages.
      let hasDirectConeEffect = false;
      let hasNonJetTarget = false;
      for (const edge of outEdges[u]!) {
        if (edge.exit !== 'flow') continue;
        const tn = flat.nodes[edge.to]!.node;
        const tThresh =
          typeof tn.threshold === 'number' && Number.isFinite(tn.threshold) ? tn.threshold : 0;
        const tc = typeof tn.concept === 'string' ? tn.concept : null;
        if (tThresh > 0 || tc === null) {
          hasNonJetTarget = true;
        } else if (tc === 'manifest' || tc === 'excavate') {
          hasDirectConeEffect = true;
        } else if (tc === 'hold' || tc === 'barrier' || tc === 'pulse_repeat' || tc === 'teleport' || tc === 'swap') {
          hasNonJetTarget = true;
        }
      }
      if (hasDirectConeEffect && !hasNonJetTarget) {
        return true;
      }
    }
    if (concept && PULSE_ONLY_CONCEPTS.has(concept)) {
      continue;
    }
    if (concept && concept in SENSOR_TIMEOUT_INDEX && readSensorTimeout(concept, n.params) > 0) {
      // Timed sensors seal (B_eff = 0) and convert continuous inflow into discrete pulses.
      continue;
    }

    const allowMatchRest = concept !== null && STREAMING_MATCH_CONCEPTS.has(concept);
    for (const edge of outEdges[u]!) {
      const propagatesContinuous =
        edge.exit === 'none' ||
        edge.exit === 'flow' ||
        (allowMatchRest && (edge.exit === 'match' || edge.exit === 'rest'));
      if (!propagatesContinuous) continue;
      if (!visited[edge.to]) {
        visited[edge.to] = 1;
        queue.push(edge.to);
      }
    }
  }

  return false;
}

function sumValues(rec: Readonly<Record<string, number>>): number {
  let total = 0;
  for (const v of Object.values(rec)) {
    if (Number.isFinite(v)) total += v;
  }
  return total;
}

function ledgerScalar(value: unknown): number {
  if (typeof value === 'number') {
    return Number.isFinite(value) && value > 0 ? value : 0;
  }
  if (value && typeof value === 'object') {
    return sumValues(value as Readonly<Record<string, number>>);
  }
  return 0;
}

function copyCancelledByMeasure(ledger: unknown): Record<string, number> {
  const raw = (ledger as { cancelledByMeasure?: Record<string, number> } | null | undefined)
    ?.cancelledByMeasure;
  return raw && typeof raw === 'object' ? { ...raw } : {};
}

function buildNetMap(
  absorbed: Readonly<Record<string, number>>,
  signs: ReadonlyMap<string, number>,
): Record<string, number> {
  const net: Record<string, number> = {};
  for (const [m, v] of Object.entries(absorbed)) {
    const s = signs.get(m) ?? 1;
    net[m] = v * s;
  }
  return net;
}

function resolveCoord(
  pos: readonly [number, number, number] | undefined,
  actorId: string | undefined,
  coords: Record<string, [number, number, number]> | undefined,
): Vec3 | undefined {
  if (pos && pos.length === 3) {
    return [pos[0], pos[1], pos[2]];
  }
  if (actorId && coords?.[actorId]) {
    const c = coords[actorId]!;
    return [c[0], c[1], c[2]];
  }
  return undefined;
}

function appendUniquePoint(pts: Vec3[], p: Vec3): void {
  const prev = pts[pts.length - 1];
  if (
    !prev ||
    Math.hypot(p[0] - prev[0], p[1] - prev[1], p[2] - prev[2]) > 0.03
  ) {
    pts.push([p[0], p[1], p[2]]);
  }
}

export type TraceGraphInput = V1GraphDoc | { graph: () => V1GraphDoc } | string;

function resolveTraceGraphDoc(presetOrGraph: TraceGraphInput): V1GraphDoc {
  if (typeof presetOrGraph === 'string') {
    const entry = CATALOGUE_BY_ID.get(presetOrGraph);
    if (!entry) {
      throw new RangeError(`recordTrace: unknown preset id '${presetOrGraph}'`);
    }
    return entry.graph();
  }
  if (
    presetOrGraph &&
    typeof presetOrGraph === 'object' &&
    'graph' in presetOrGraph &&
    typeof presetOrGraph.graph === 'function'
  ) {
    return presetOrGraph.graph();
  }
  return presetOrGraph as V1GraphDoc;
}

/* ========================================================================= */
/* 3. Deterministic Trace Execution (`recordTrace`)                          */
/* ========================================================================= */

export function recordTrace(
  ctx: Context,
  registryOrLex: CompiledLexiconRegistry | CompiledLexicon,
  worldName: string,
  presetOrGraph: TraceGraphInput,
  opts: RecordTraceOptions = {},
): TraceResult {
  const graphDoc = resolveTraceGraphDoc(presetOrGraph);
  const dt = opts.dt ?? 1 / 30;
  if (!Number.isFinite(dt) || dt <= 0) {
    throw new RangeError('recordTrace: dt must be a finite positive number');
  }
  const maxSeconds = opts.maxSeconds ?? 4.5;
  if (!Number.isFinite(maxSeconds) || maxSeconds < 0) {
    throw new RangeError('recordTrace: maxSeconds must be a finite non-negative number');
  }
  const settle = opts.settle ?? 0.6;
  if (!Number.isFinite(settle) || settle < 0) {
    throw new RangeError('recordTrace: settle must be a finite non-negative number');
  }
  const every = Math.max(1, Math.round(opts.every ?? 2));
  const budget = Math.max(1, Number.isFinite(opts.budget) ? opts.budget! : 300);
  const maxSteps = Math.min(20_000, Math.ceil((maxSeconds + settle) / dt) + 64);

  const scene = createScene(worldName, ctx, registryOrLex, {
    stage: true,
    ...(opts.seed !== undefined ? { seed: opts.seed } : {}),
    ...(opts.spatialAdapter ? { spatialAdapter: opts.spatialAdapter } : {}),
    ...(opts.socialAdapter ? { socialAdapter: opts.socialAdapter } : {}),
    ...(opts.occultAdapter ? { occultAdapter: opts.occultAdapter } : {}),
  });

  try {
    for (const actId of opts.actions ?? []) {
      scene.act(actId);
    }

    const worldLex: CompiledLexicon = scene.session.lexicon;
    const declaredLex = typeof graphDoc.lexicon === 'string' && graphDoc.lexicon.trim().length > 0
      ? graphDoc.lexicon.trim()
      : null;
    const unknownDeclaredLex = declaredLex !== null && !isLexiconId(declaredLex) ? declaredLex : null;
    const validationLex: CompiledLexicon = isCompiledLexiconRegistry(registryOrLex)
      ? declaredLex && isLexiconId(declaredLex)
        ? registryOrLex.byId[declaredLex]
        : worldLex
      : registryOrLex;
    let compatible =
      unknownDeclaredLex === null && isLexiconCompatibleWithWorld(validationLex.id, scene.name);

    const look = lookOf(scene);
    const metricsBefore = scene.metrics();
    const initialCoords = look.nodeCoords?.();

    const locusOverride: LocusOverride = {};
    if (opts.preset) locusOverride.preset = opts.preset;
    if (opts.yaw !== undefined && Number.isFinite(opts.yaw)) locusOverride.yaw = opts.yaw;
    if (opts.pitch !== undefined && Number.isFinite(opts.pitch)) locusOverride.pitch = opts.pitch;
    if (opts.actorId) {
      locusOverride.actorId = opts.actorId;
      locusOverride.entityId = opts.actorId;
    }

    const locus = scene.defaultLocus(
      Object.keys(locusOverride).length > 0 ? locusOverride : undefined,
    );

    const castInfo: TraceCastInfo = { budget };
    if (isSpatialLocus(locus)) {
      castInfo.origin = [locus.pos[0], locus.pos[1], locus.pos[2]];
      castInfo.forward = [locus.forward[0], locus.forward[1], locus.forward[2]];
    } else if (locus.kind === 'social') {
      castInfo.actorId = locus.actorId;
      const pt = initialCoords?.[locus.actorId];
      if (pt) castInfo.origin = [pt[0], pt[1], pt[2]];
    } else if (locus.kind === 'occult') {
      castInfo.actorId = locus.entityId;
      const pt = initialCoords?.[locus.entityId];
      if (pt) castInfo.origin = [pt[0], pt[1], pt[2]];
    }

    const signs = extractMeasureSigns(graphDoc, validationLex);
    const first = look.draw();
    const frames: TraceFrame[] = [];
    const carrierPaths = new Map<number, TracePath>();
    const areas = new Map<string, TraceArea>();
    const summaryEvents: TraceSummaryEvent[] = [];
    const seenRipples = new Set<string>();

    let error: string | null = null;
    let validationError: FormattedValidationError | null = null;
    let adapterErrors = 0;
    let maxImbalance = 0;
    let t = 0;
    let cancelled = false;
    let done = false;

    const recordViewSnapshot = (
      view: LiveWorldView,
      coords: Record<string, [number, number, number]> | undefined,
    ): void => {
      for (const c of view.carriers) {
        let entry = carrierPaths.get(c.id);
        if (!entry) {
          entry = { payload: c.measure ?? c.concept ?? null, pts: [] };
          carrierPaths.set(c.id, entry);
        }
        if (c.trail && c.trail.length > 0) {
          for (const tp of c.trail) {
            appendUniquePoint(entry.pts, [tp[0], tp[1], tp[2]]);
          }
        }
        const pt = resolveCoord(c.pos, c.actorId, coords);
        if (pt) appendUniquePoint(entry.pts, pt);
      }

      for (const bm of view.beams ?? []) {
        const beamKey = -100_000 - bm.id;
        let entry = carrierPaths.get(beamKey);
        if (!entry) {
          entry = { payload: bm.measure ?? null, pts: [] };
          carrierPaths.set(beamKey, entry);
        }
        appendUniquePoint(entry.pts, [bm.from[0], bm.from[1], bm.from[2]]);
        appendUniquePoint(entry.pts, [bm.to[0], bm.to[1], bm.to[2]]);
      }

      for (const em of view.emitters) {
        const pt = resolveCoord(em.pos, em.actorId, coords);
        if (!pt) continue;
        const key = `e:${em.id}`;
        const existing = areas.get(key);
        const firstPart = em.parts[0];
        if (!existing) {
          areas.set(key, {
            kind: 'emitter',
            pos: pt,
            ...(em.forward ? { forward: [em.forward[0], em.forward[1], em.forward[2]] } : {}),
            radius: em.radius,
            coneCos: em.coneCos,
            ...(em.shape ? { shape: em.shape } : {}),
            ...(firstPart?.concept ? { concept: firstPart.concept } : {}),
            sign: 1,
            path: [pt],
          });
        } else {
          existing.pos = pt;
          existing.radius = Math.max(existing.radius, em.radius);
          if (em.shape && !existing.shape) existing.shape = em.shape;
          if (existing.path) appendUniquePoint(existing.path, pt);
        }
      }

      for (const m of view.modifiers) {
        const pt = resolveCoord(m.pos, m.actorId, coords);
        if (!pt) continue;
        const key = `m:${m.id}`;
        if (!areas.has(key)) {
          areas.set(key, {
            kind: 'modifier',
            pos: pt,
            ...(m.forward ? { forward: [m.forward[0], m.forward[1], m.forward[2]] } : {}),
            radius: m.radius,
            coneCos: m.coneCos,
            ...(m.shape ? { shape: m.shape } : {}),
            concept: m.measure ?? m.concept,
            strength: m.strength,
          });
        }
      }

      for (const g of view.gates) {
        const pt = resolveCoord(g.pos, g.actorId, coords);
        if (!pt) continue;
        const key = `g:${g.id}`;
        const gateShape = (g as typeof g & { shape?: SpatialShape }).shape;
        if (!areas.has(key)) {
          areas.set(key, {
            kind: 'gate',
            pos: pt,
            ...(g.forward ? { forward: [g.forward[0], g.forward[1], g.forward[2]] } : {}),
            radius: g.radius,
            coneCos: g.coneCos,
            ...(gateShape ? { shape: gateShape } : {}),
            trigger: g.trigger,
          });
        }
      }

      // Capture transient pulse bursts & impact markers emitted within a single tick
      for (const r of scene.getRipples()) {
        const rActorId = (r as WorldRipple & { actorId?: string }).actorId;
        const pt = resolveCoord(r.pos, rActorId, coords);
        if (!pt) continue;
        const rKey = `${r.kind}:${r.t.toFixed(4)}:${pt[0].toFixed(2)},${pt[1].toFixed(2)}:${r.concept ?? ''}`;
        if (seenRipples.has(rKey)) continue;
        seenRipples.add(rKey);

        if (r.kind === 'pulse' || r.kind === 'emit') {
          const areaKey = `rp:${seenRipples.size}`;
          areas.set(areaKey, {
            kind: 'emitter',
            pos: pt,
            radius: r.radius,
            coneCos: -1,
            ...(r.concept ? { concept: r.concept } : {}),
            sign: 1,
          });
        } else if (r.kind === 'contact' || r.kind === 'match') {
          summaryEvents.push({
            t: r.t,
            type: 'carrier-contact',
            detail: r.label ?? 'body',
            pos: pt,
            ...(rActorId ? { actorId: rActorId } : {}),
          });
        } else if (r.kind === 'rest' || r.kind === 'fire' || r.kind === 'lif') {
          summaryEvents.push({
            t: r.t,
            type: 'carrier-end',
            detail: r.label ?? r.kind,
            pos: pt,
            ...(rActorId ? { actorId: rActorId } : {}),
          });
        }
      }
    };

    const pushFrame = (time: number, drawables?: Drawable[]): void => {
      const ledger = scene.getLedger();
      const totalIn = sumValues(ledger.inflow);
      const totalAbs = sumValues(ledger.absorbed);
      const totalUnh = sumValues(ledger.unhandled);
      const totalCan = ledgerScalar((ledger as { cancelled?: unknown }).cancelled);
      const cancelledByMeasure = copyCancelledByMeasure(ledger);
      const rawHeld = (ledger as { held?: unknown }).held;
      const active = scene.activeRunCount();
      const held =
        active === 0
          ? 0
          : rawHeld !== undefined
            ? ledgerScalar(rawHeld)
            : Math.max(0, totalIn - totalAbs - totalUnh - totalCan);
      const delivered = { ...ledger.absorbed };
      frames.push({
        t: time,
        view: scene.getView(),
        draw: drawables ?? look.draw(),
        inflow: { ...ledger.inflow },
        absorbed: { ...ledger.absorbed },
        unhandled: { ...ledger.unhandled },
        held,
        cancelled: totalCan,
        cancelledByMeasure,
        delivered,
        net: buildNetMap(delivered, signs),
      });
    };

    pushFrame(0, first);

    if (!compatible) {
      error =
        unknownDeclaredLex !== null
          ? `Unknown graph lexicon '${unknownDeclaredLex}' for world '${scene.name}'`
          : (describeLexiconWorldIncompatibility(validationLex.id, scene.name) ??
            `Graph lexicon '${validationLex.id}' is incompatible with world '${scene.name}'`);
      done = false;
    } else {
      let graph: Graph | null = null;
      try {
        // 1. Strict layer validation against the graph's exact declared `doc.lexicon`
        if (validationLex.id !== worldLex.id) {
          const strictGraph = compileGraphDoc(validationLex.lexicon, graphDoc);
          strictGraph.release();
        }
        // 2. Compile execution Graph on the world's runtime lexicon for 1:1 Adapter ID parity
        graph = compileGraphDoc(worldLex.lexicon, graphDoc);

        const adapterErr = scene.validateGraph(graph);
        if (adapterErr !== null) {
          validationError = formatValidationError(worldLex, adapterErr, graphDoc);
          error = `Adapter rejected graph (${validationError?.name ?? adapterErr.code})`;
          if (graph.getEntryCount() >= 1) {
            compatible = false;
          }
          adapterErrors++;
          done = false;
        } else {
          const streamTicks = hasContinuousJet(graphDoc, validationLex) ? 24 : 1;
          const { execution } = scene.cast(graph, budget, { locus, streamTicks });

          let stepCount = 0;
          let quiet = 0;
          while (stepCount < maxSteps) {
            if (stepCount > 0) {
              const activeNow = scene.activeRunCount() > 0;
              if (activeNow) {
                if (t >= maxSeconds) break;
              } else {
                if (quiet >= settle || t >= maxSeconds + settle) break;
              }
            }

            scene.step(dt);
            stepCount++;
            t += dt;

            const coords = look.nodeCoords?.();
            const view = scene.getView();
            recordViewSnapshot(view, coords);

            const ledger = scene.getLedger();
            const totalIn = sumValues(ledger.inflow);
            const totalAbs = sumValues(ledger.absorbed);
            const totalUnh = sumValues(ledger.unhandled);
            const totalCan = ledgerScalar((ledger as { cancelled?: unknown }).cancelled);
            const sceneMaxImb =
              typeof (ledger as { maxImbalance?: unknown }).maxImbalance === 'number'
                ? (ledger as { maxImbalance: number }).maxImbalance
                : 0;
            const rawImb = Math.max(0, totalAbs + totalUnh + totalCan - totalIn, sceneMaxImb);
            if (rawImb > 1e-9 && rawImb > maxImbalance) {
              maxImbalance = rawImb;
            }

            if (scene.activeRunCount() === 0) {
              if (settle > 0) {
                quiet += dt;
              }
            } else {
              quiet = 0;
            }

            if (stepCount % every === 0) {
              pushFrame(t);
            }
          }

          const finalState = execution.getState();
          if (finalState === ExecutionState.ACTIVE || scene.activeRunCount() > 0) {
            cancelled = true;
            scene.cancelAll();
          }
          done = true;
        }
      } catch (err) {
        error = err instanceof OgmrError ? err.message : err instanceof Error ? err.message : String(err);
        adapterErrors++;
        done = false;
      } finally {
        graph?.release();
      }
    }

    const last = look.draw();
    pushFrame(t, last);

    const finalLedger = scene.getLedger();
    const totalInflow = sumValues(finalLedger.inflow);
    const totalAbsorbed = sumValues(finalLedger.absorbed);
    const totalUnhandled = sumValues(finalLedger.unhandled);
    const totalCancelled = ledgerScalar((finalLedger as { cancelled?: unknown }).cancelled);
    const finalCancelledByMeasure = copyCancelledByMeasure(finalLedger);
    const rawFinalHeld = (finalLedger as { held?: unknown }).held;
    const held =
      scene.activeRunCount() === 0
        ? 0
        : rawFinalHeld !== undefined
          ? ledgerScalar(rawFinalHeld)
          : 0;
    const finalSceneMaxImb =
      typeof (finalLedger as { maxImbalance?: unknown }).maxImbalance === 'number'
        ? (finalLedger as { maxImbalance: number }).maxImbalance
        : 0;
    const rawFinalImb = Math.max(
      0,
      totalAbsorbed + totalUnhandled + totalCancelled - totalInflow,
      finalSceneMaxImb,
    );
    if (rawFinalImb > 1e-9 && rawFinalImb > maxImbalance) {
      maxImbalance = rawFinalImb;
    }

    const rawDissipated = (finalLedger as { dissipated?: unknown }).dissipated;
    const conversionLoss =
      typeof rawDissipated === 'number' && Number.isFinite(rawDissipated)
        ? Math.max(0, rawDissipated)
        : Math.max(
            0,
            totalInflow - totalAbsorbed - totalUnhandled - held - totalCancelled,
          );
    const dissipated: Record<string, number> =
      conversionLoss > 0.05 ? { conversion: conversionLoss } : {};

    const delivered = { ...finalLedger.absorbed };
    const net = buildNetMap(delivered, signs);

    // Also include non-positional textual world events for the trace log
    const worldEvents = scene.getEvents();
    if (summaryEvents.length === 0 && worldEvents.length > 0) {
      for (const we of worldEvents.slice(-32)) {
        summaryEvents.push({
          t: we.t,
          type: we.type,
          detail: we.detail,
        });
      }
    }

    return {
      world: scene.name,
      domain: scene.domain,
      lexiconId: scene.lexiconId,
      graphLexicon: validationLex.id,
      compatible,
      panels: look.panels,
      key: look.key,
      cast: castInfo,
      graph: graphDoc,
      first,
      last,
      frames,
      paths: [...carrierPaths.values()].filter((p) => p.pts.length > 0),
      areas: [...areas.values()],
      events: summaryEvents,
      inflow: { ...finalLedger.inflow },
      absorbed: { ...finalLedger.absorbed },
      unhandled: { ...finalLedger.unhandled },
      held,
      cancelled: totalCancelled,
      cancelledByMeasure: finalCancelledByMeasure,
      dissipated,
      diagnostics: finalLedger.diagnostics,
      maxImbalance,
      delivered,
      net,
      metrics: {
        before: metricsBefore,
        after: scene.metrics(),
      },
      result: {
        done,
        cancelled,
        t,
        error,
        ...(validationError ? { validationError } : {}),
        adapterErrors,
        imbalance: maxImbalance,
        delivered: totalAbsorbed,
        inflow: totalInflow,
        unhandled: totalUnhandled,
        cancelledFlux: totalCancelled,
        held,
        diagnostics: finalLedger.diagnostics,
      },
    };
  } finally {
    scene.dispose();
  }
}

/**
 * Extracts the compact `/api/summary` payload consumed by `viz/public/overview.js`.
 */
export function toTraceSummary(trace: TraceResult): TraceSummary {
  return {
    world: trace.world,
    domain: trace.domain,
    lexiconId: trace.lexiconId,
    graphLexicon: trace.graphLexicon,
    compatible: trace.compatible,
    panels: trace.panels,
    cast: trace.cast,
    result: trace.result,
    first: trace.first,
    last: trace.last,
    paths: trace.paths,
    areas: trace.areas,
    events: trace.events,
    delivered: trace.delivered,
    net: trace.net,
    inflow: trace.inflow,
    absorbed: trace.absorbed,
    unhandled: trace.unhandled,
    held: trace.held,
    cancelled: trace.cancelled,
    cancelledByMeasure: { ...trace.cancelledByMeasure },
    dissipated: trace.dissipated,
    diagnostics: trace.diagnostics,
    maxImbalance: trace.maxImbalance,
  };
}
