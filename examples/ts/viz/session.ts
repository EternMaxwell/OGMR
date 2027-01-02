/**
 * Stateful 30 Hz Live Interactive Sandbox Session (`viz/session.ts`).
 *
 * Powers the live playable 8-world sandbox & SSE telemetry stream over `worlds/scenes.ts`
 * and the native OGMR runtime:
 * - Supports multiple overlapping concurrent `Execution` runs on the active world.
 * - Handles WASD movement, mouse aim, click-to-cast, Shift+Click spawn, 0D actor
 *   selection, world actions, pause/step/speed/reset/switch-world, and cancel-all.
 * - Maps live native `ChannelPulse` events onto Blueprint node pulses and wire pulses
 *   across direct root graphs, mixed glue+instance graphs, and nested subgraphs.
 * - Cleanly disposes all native and Rapier3D WASM resources on session removal or GC.
 */
import { randomBytes } from 'node:crypto';
import {
  Adapter,
  Context,
  Graph,
  GraphBuilder,
  OgmrError,
  ValidationErrorCode,
} from '@ogmr/node';
import {
  isLexiconId,
  LEXICON_IDS,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
} from '../presets/lexicon.ts';
import type { LexiconId, V1GraphDoc } from '../presets/types.ts';
import {
  isSpatialLocus,
  makeOccultLocusData,
  makeSocialLocusData,
  makeSpatialLocusData,
  type SandboxLocus,
} from '../kits/locus.ts';
import { clamp } from '../kits/util.ts';
import { len, norm, scale, type Vec3 } from '../kits/vec.ts';
import { createOccultAdapter, type OccultSession } from '../worlds/occult/adapter.ts';
import type { OccultWorld } from '../worlds/occult/world.ts';
import { TILE, type RpgWorld } from '../worlds/rpg/world.ts';
import {
  CELL as SAND_CELL,
  ICE as SAND_ICE,
  METAL as SAND_METAL,
  STONE as SAND_STONE,
  WOOD as SAND_WOOD,
  type SandWorld,
} from '../worlds/sand/world.ts';
import type { VoxelWorld } from '../worlds/voxel/world.ts';
import {
  createScene,
  WORLD_META,
  type ChannelPulse,
  type DomainKind,
  type InteractiveActionSpec,
  type LiveWorldView,
  type Scene,
  type ViewJoin,
  type WorldEvent,
  type WorldName,
  type WorldRipple,
} from '../worlds/scenes.ts';
import { createSocialAdapter, type SocialSession } from '../worlds/social/adapter.ts';
import type { SocialWorld } from '../worlds/social/world.ts';
import { createSpatialAdapter, SpatialWorldSession } from '../worlds/spatial-adapter.ts';
import { isValidWorldName } from './catalogue.ts';
import { lookOf, type Drawable, type Panel, type WorldLook } from './draw.ts';
import {
  describeLexiconWorldIncompatibility,
  flattenGraphDoc,
  formatJsonError,
  formatValidationError,
  isAutoInNode,
  isCompiledLexiconRegistry,
  isLexiconCompatibleWithWorld,
  type FormattedJsonError,
  type FormattedValidationError,
} from './lexicons-api.ts';
import { extractMeasureSigns, hasContinuousJet } from './trace.ts';

/* ========================================================================= */
/* 1. Public Session & SSE Frame Contracts                                   */
/* ========================================================================= */

export interface SharedSceneAdapters {
  readonly spatialAdapter?: Adapter<SpatialWorldSession>;
  readonly socialAdapter?: Adapter<SocialSession>;
  readonly occultAdapter?: Adapter<OccultSession>;
}

export interface SessionCastOptions {
  budget?: number;
  aimPos?: [number, number] | [number, number, number];
  panelIdx?: number;
  actorId?: string;
  preset?: string;
}

export interface CastResult {
  ok: boolean;
  runId?: number;
  error?: string;
  jsonError?: FormattedJsonError | null;
  validationError?: FormattedValidationError | null;
}

export interface ControlResult {
  ok: boolean;
}

export interface LiveRipplePacket {
  age: number;
  ttl: number;
  pos: Vec3;
  radius: number;
  kind: string;
  concept?: string;
  sign?: number;
  label?: string;
  actorId?: string;
}

export interface LiveNodePulse {
  key: string;
  defKey: string;
  ancestors?: string[];
  kind: string;
  intensity: number;
}

export interface LiveWirePulse {
  key: string;
  exit?: string;
  kind: string;
  intensity: number;
}

export interface SseSubscriberLike {
  readonly writableEnded?: boolean;
  readonly destroyed?: boolean;
  write(chunk: string): boolean;
  once(event: 'drain', listener: () => void): unknown;
  off?(event: 'drain', listener: () => void): unknown;
  removeListener?(event: 'drain', listener: () => void): unknown;
  end(): unknown;
  destroy?(error?: Error): unknown;
}

export interface LiveFrameLedger {
  inflow: Record<string, number>;
  absorbed: Record<string, number>;
  unhandled: Record<string, number>;
  held: number;
  cancelled: number;
  cancelledByMeasure: Record<string, number>;
  diagnostics: number;
}

export interface LiveFrameStats {
  activeRuns: number;
  totalCasts: number;
  inflow: Record<string, number>;
  absorbed: Record<string, number>;
  unhandled: Record<string, number>;
  held: number;
  cancelled: number;
  cancelledByMeasure: Record<string, number>;
  diagnostics: number;
  maxImbalance: number;
  delivered: Record<string, number>;
  net: Record<string, number>;
  dissipated: Record<string, number>;
}

export interface LiveFramePacket {
  sessionId: string;
  world: string;
  domain: DomainKind;
  lexiconId: LexiconId;
  t: number;
  paused: boolean;
  timeScale: number;
  panels: Panel[];
  key: Array<[string, string]>;
  actions: InteractiveActionSpec[];
  caster: {
    pos?: Vec3;
    forward?: Vec3;
    aimTarget?: Vec3;
    actorId?: string;
  };
  draw: Drawable[];
  view: LiveWorldView;
  ripples: LiveRipplePacket[];
  pulses: LiveNodePulse[];
  wirePulses: LiveWirePulse[];
  metrics: Record<string, number>;
  baselineMetrics: Record<string, number>;
  ledger: LiveFrameLedger;
  stats: LiveFrameStats;
  events: WorldEvent[];
}

/* ========================================================================= */
/* 2. Blueprint Pulse Topology Extraction                                    */
/* ========================================================================= */

interface NodePulseTarget {
  readonly flatIdx: number;
  readonly flatId: number;
  readonly defKey: string;
  readonly ancestors: readonly string[];
  readonly measure: string | null;
  readonly concept: string | null;
}

interface WirePulseTarget {
  readonly key: string;
  readonly exit: string;
}

interface RunGraphMeta {
  readonly nodesByFlatIdx: NodePulseTarget[];
  readonly autoInNodes: NodePulseTarget[];
  readonly nodesByConcept: Map<string, NodePulseTarget[]>;
  readonly outWiresByFlatIdx: Map<number, WirePulseTarget[]>;
  readonly inWiresByFlatIdx: Map<number, WirePulseTarget[]>;
  readonly inEdgesByFlatIdx: Map<number, Array<{ fromFlatIdx: number; wire: WirePulseTarget }>>;
  readonly outEdgesByFlatIdx: Map<number, Array<{ toFlatIdx: number; wire: WirePulseTarget }>>;
}

interface ExtraRipple {
  t: number;
  ttl: number;
  pos: Vec3;
  radius: number;
  kind: string;
  concept?: string;
  sign?: number;
  label?: string;
  actorId?: string;
}

export function buildRunGraphMeta(
  doc: V1GraphDoc,
  bundle?: CompiledLexicon | CompiledLexiconRegistry,
): RunGraphMeta {
  const lex = bundle
    ? isCompiledLexiconRegistry(bundle)
      ? bundle.forGraph(doc)
      : bundle
    : undefined;
  const flat = flattenGraphDoc(doc, lex);
  const inDegree = new Array<number>(flat.nodes.length).fill(0);
  const outWiresByFlatIdx = new Map<number, WirePulseTarget[]>();
  const inWiresByFlatIdx = new Map<number, WirePulseTarget[]>();
  const inEdgesByFlatIdx = new Map<number, Array<{ fromFlatIdx: number; wire: WirePulseTarget }>>();
  const outEdgesByFlatIdx = new Map<number, Array<{ toFlatIdx: number; wire: WirePulseTarget }>>();

  const pushWire = (
    map: Map<number, WirePulseTarget[]>,
    flatIdx: number,
    wire: WirePulseTarget,
  ): void => {
    let arr = map.get(flatIdx);
    if (!arr) {
      arr = [];
      map.set(flatIdx, arr);
    }
    arr.push(wire);
  };

  for (const edge of flat.edges) {
    inDegree[edge.toFlatIdx] = (inDegree[edge.toFlatIdx] ?? 0) + 1;
    const wire: WirePulseTarget = { key: edge.wireKey, exit: edge.exit };
    pushWire(outWiresByFlatIdx, edge.fromFlatIdx, wire);
    pushWire(inWiresByFlatIdx, edge.toFlatIdx, wire);
    let inArr = inEdgesByFlatIdx.get(edge.toFlatIdx);
    if (!inArr) {
      inArr = [];
      inEdgesByFlatIdx.set(edge.toFlatIdx, inArr);
    }
    inArr.push({ fromFlatIdx: edge.fromFlatIdx, wire });
    let outArr = outEdgesByFlatIdx.get(edge.fromFlatIdx);
    if (!outArr) {
      outArr = [];
      outEdgesByFlatIdx.set(edge.fromFlatIdx, outArr);
    }
    outArr.push({ toFlatIdx: edge.toFlatIdx, wire });
  }

  const nodesByFlatIdx: NodePulseTarget[] = [];
  const autoInNodes: NodePulseTarget[] = [];
  const nodesByConcept = new Map<string, NodePulseTarget[]>();

  for (let i = 0; i < flat.nodes.length; i++) {
    const fn = flat.nodes[i]!;
    const concept = typeof fn.node.concept === 'string' && fn.node.concept ? fn.node.concept : null;
    const measure =
      flat.inferredMeasures[i] ??
      (typeof fn.node.measure === 'string' && fn.node.measure ? fn.node.measure : null);
    const target: NodePulseTarget = {
      flatIdx: fn.flatIdx,
      flatId: fn.flatId,
      defKey: fn.defKey,
      ancestors: fn.ancestorInstKeys,
      measure,
      concept,
    };
    nodesByFlatIdx[fn.flatIdx] = target;
    if (isAutoInNode(fn.node, inDegree[i] ?? 0)) {
      autoInNodes.push(target);
    }
    if (concept) {
      let list = nodesByConcept.get(concept);
      if (!list) {
        list = [];
        nodesByConcept.set(concept, list);
      }
      list.push(target);
    }
  }

  return {
    nodesByFlatIdx,
    autoInNodes,
    nodesByConcept,
    outWiresByFlatIdx,
    inWiresByFlatIdx,
    inEdgesByFlatIdx,
    outEdgesByFlatIdx,
  };
}

function sumValues(rec: Readonly<Record<string, number>>): number {
  let s = 0;
  for (const v of Object.values(rec)) {
    if (Number.isFinite(v)) s += v;
  }
  return s;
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

/* ========================================================================= */
/* 3. Stateful 30 Hz `LiveSession`                                           */
/* ========================================================================= */

const PULSE_TTL = 0.65;
const MAX_SSE_STALL_MS = 5_000;

interface SubscriberState {
  readonly res: SseSubscriberLike;
  draining: boolean;
  pending: string | null;
  stalledSince: number | null;
  drainListener: (() => void) | null;
}

export class LiveSession {
  readonly id: string;
  private readonly ctx: Context;
  private readonly registry: CompiledLexiconRegistry;
  private readonly sharedAdapters: SharedSceneAdapters;
  private readonly onFatalDispose: (() => void) | undefined;

  worldId: WorldName;
  scene: Scene | null = null;
  look!: WorldLook;

  paused = false;
  timeScale = 1;
  t = 0;
  totalCasts = 0;
  lastTouched = Date.now();

  casterPos: Vec3 = [2 * TILE, 6 * TILE, 0];
  casterForward: Vec3 = [1, 0, 0];
  casterNormal: Vec3 = [0, 0, 1];
  casterDims: 2 | 3 = 2;
  casterActorId = 'tavern';

  private aimTarget: Vec3 | null = null;
  private moveInput: [number, number, number] = [0, 0, 0];
  private baselineMetrics: Record<string, number> = {};
  private maxImbalance = 0;
  private frameRevision = 1;
  private lastBroadcastRevision = 0;
  private readonly measureSigns = new Map<string, number>();
  private readonly runDocs = new Map<number, RunGraphMeta>();
  private readonly nodePulses = new Map<
    string,
    { defKey: string; ancestors: readonly string[]; kind: string; at: number }
  >();
  private readonly wirePulses = new Map<string, { exit?: string; kind: string; at: number }>();
  private readonly extraRipples: ExtraRipple[] = [];
  private readonly subscribers = new Map<SseSubscriberLike, SubscriberState>();
  private timer: ReturnType<typeof setInterval> | null = null;
  private transitioning = false;
  private disposed = false;

  get subscriberCount(): number {
    return this.subscribers.size;
  }

  get isDisposed(): boolean {
    return this.disposed;
  }

  constructor(
    id: string,
    ctx: Context,
    registry: CompiledLexiconRegistry,
    worldId = 'rpg',
    sharedAdapters: SharedSceneAdapters = {},
    onFatalDispose?: () => void,
  ) {
    this.id = id;
    this.ctx = ctx;
    this.registry = registry;
    this.sharedAdapters = sharedAdapters;
    this.onFatalDispose = onFatalDispose;
    this.worldId = isValidWorldName(worldId) ? worldId : 'rpg';
    this.initWorld(this.worldId);
  }

  private initWorld(requestedWorld: string): void {
    if (this.disposed) {
      throw new Error('Cannot transition a disposed session');
    }
    if (this.transitioning) {
      throw new Error('Reentrant session transition is not allowed');
    }

    this.transitioning = true;
    try {
      const oldScene = this.scene;
      this.scene = null;

      let hasDisposeErr = false;
      let disposeErr: unknown = undefined;
      if (oldScene) {
        try {
          oldScene.dispose();
        } catch (err) {
          hasDisposeErr = true;
          disposeErr = err;
        }
      }

      // Clear per-scene caches/state before deciding whether to install a replacement scene.
      this.t = 0;
      this.totalCasts = 0;
      this.maxImbalance = 0;
      this.aimTarget = null;
      this.moveInput = [0, 0, 0];
      this.measureSigns.clear();
      this.runDocs.clear();
      this.nodePulses.clear();
      this.wirePulses.clear();
      this.extraRipples.length = 0;

      // Never install a replacement scene if a teardown callback disposed/removed this session.
      if (this.disposed) {
        if (hasDisposeErr) throw disposeErr;
        return;
      }

      const targetWorld: WorldName = isValidWorldName(requestedWorld) ? requestedWorld : 'rpg';
      let sc: Scene;
      try {
        sc = createScene(targetWorld, this.ctx, this.registry, {
          stage: true,
          ...this.sharedAdapters,
        });
      } catch (createErr) {
        try {
          this.dispose();
        } catch {
          // Preserve the primary failure below.
        }
        this.onFatalDispose?.();
        if (hasDisposeErr) throw disposeErr;
        throw createErr;
      }

      if (this.disposed) {
        try {
          sc.dispose();
        } catch {
          // Preserve primary error below.
        }
        if (hasDisposeErr) throw disposeErr;
        return;
      }

      this.worldId = sc.name;
      this.scene = sc;
      this.look = lookOf(sc);
      this.frameRevision++;
      this.baselineMetrics = sc.metrics();

      const defLocus = sc.defaultLocus();
      if (isSpatialLocus(defLocus)) {
        this.casterPos = [defLocus.pos[0], defLocus.pos[1], defLocus.pos[2]];
        if (sc.name === 'rpg') {
          const caster = (sc.world as RpgWorld).entities.find((e) => e.name === 'caster');
          if (caster && caster.hp > 0) {
            this.casterPos = [caster.x * TILE, caster.y * TILE, 0];
          }
        }
        if (sc.session instanceof SpatialWorldSession) {
          sc.session.setCasterPos(this.casterPos);
        }
        this.casterForward = norm(defLocus.forward, [1, 0, 0]);
        this.casterNormal = norm(defLocus.normal, [0, 0, 1]);
        this.casterDims = sc.domain === 'spatial-3d' ? 3 : 2;
        this.casterActorId = '';
      } else if (defLocus.kind === 'social') {
        this.casterActorId = defLocus.actorId;
      } else if (defLocus.kind === 'occult') {
        this.casterActorId = defLocus.entityId;
      }

      if (hasDisposeErr) {
        this.broadcast();
        throw disposeErr;
      }
    } finally {
      this.transitioning = false;
    }
  }

  private ensureLoop(): void {
    if (this.timer || this.disposed) return;
    this.timer = setInterval(() => {
      if (this.subscribers.size === 0 || this.disposed) {
        this.stopLoop();
        return;
      }
      const now = Date.now();
      for (const sub of [...this.subscribers.values()]) {
        if (
          sub.draining &&
          sub.stalledSince !== null &&
          now - sub.stalledSince > MAX_SSE_STALL_MS
        ) {
          this.detachSubscriber(sub, true);
        }
      }
      if (this.subscribers.size === 0 || this.transitioning || !this.scene) return;

      if (!this.paused) {
        this.stepInternal((1 / 30) * this.timeScale);
      }
      if (this.paused && this.frameRevision === this.lastBroadcastRevision) {
        return;
      }
      this.broadcast();
    }, 33);
    this.timer.unref?.();
  }

  private stopLoop(): void {
    if (this.timer) {
      clearInterval(this.timer);
      this.timer = null;
    }
  }

  private clearDrainListener(sub: SubscriberState): void {
    if (!sub.drainListener) return;
    const listener = sub.drainListener;
    sub.drainListener = null;
    if (typeof sub.res.off === 'function') {
      sub.res.off('drain', listener);
    } else if (typeof sub.res.removeListener === 'function') {
      sub.res.removeListener('drain', listener);
    }
  }

  private detachSubscriber(sub: SubscriberState, terminate = false): void {
    this.subscribers.delete(sub.res);
    sub.pending = null;
    sub.draining = false;
    sub.stalledSince = null;
    try {
      this.clearDrainListener(sub);
    } catch {
      // ignore listener removal failures on torn-down streams
    }
    if (terminate) {
      try {
        if (!sub.res.writableEnded) sub.res.end();
      } catch {
        // ignore write-end failures
      }
      try {
        sub.res.destroy?.();
      } catch {
        // ignore destroy failures
      }
    }
    if (this.subscribers.size === 0) {
      this.stopLoop();
    }
  }

  addSubscriber(res: SseSubscriberLike): void {
    if (this.disposed) return;
    this.lastTouched = Date.now();
    let sub = this.subscribers.get(res);
    if (!sub) {
      sub = {
        res,
        draining: false,
        pending: null,
        stalledSince: null,
        drainListener: null,
      };
      this.subscribers.set(res, sub);
    }
    const payload = `data: ${JSON.stringify(this.buildFrame())}\n\n`;
    this.lastBroadcastRevision = this.frameRevision;
    this.writeToSubscriber(sub, payload);
    this.ensureLoop();
  }

  removeSubscriber(res: SseSubscriberLike): void {
    const sub = this.subscribers.get(res);
    if (!sub) return;
    this.detachSubscriber(sub, false);
  }

  private writeToSubscriber(sub: SubscriberState, payload: string, now = Date.now()): void {
    if (sub.res.writableEnded || sub.res.destroyed) {
      this.detachSubscriber(sub, false);
      return;
    }
    if (sub.draining) {
      if (sub.stalledSince !== null && now - sub.stalledSince > MAX_SSE_STALL_MS) {
        this.detachSubscriber(sub, true);
        return;
      }
      // Coalesce pending frames so memory stays strictly O(1) per subscriber.
      sub.pending = payload;
      return;
    }

    let ok: boolean;
    try {
      ok = sub.res.write(payload);
    } catch {
      this.detachSubscriber(sub, true);
      return;
    }

    if (!ok) {
      sub.draining = true;
      sub.stalledSince = now;
      if (sub.drainListener === null) {
        const onDrain = (): void => {
          sub.drainListener = null;
          sub.draining = false;
          sub.stalledSince = null;
          if (!this.subscribers.has(sub.res) || this.disposed) {
            sub.pending = null;
            return;
          }
          const next = sub.pending;
          sub.pending = null;
          if (next !== null) {
            this.writeToSubscriber(sub, next);
          }
        };
        sub.drainListener = onDrain;
        sub.res.once('drain', onDrain);
      }
    }
  }

  broadcast(): void {
    if (this.subscribers.size === 0 || this.disposed || !this.scene) return;
    const frame = this.buildFrame();
    const payload = `data: ${JSON.stringify(frame)}\n\n`;
    this.lastBroadcastRevision = this.frameRevision;
    const now = Date.now();
    for (const sub of [...this.subscribers.values()]) {
      this.writeToSubscriber(sub, payload, now);
    }
  }

  private recordPulseForNode(target: NodePulseTarget, kind: string): void {
    this.nodePulses.set(`flat:${target.flatId}`, {
      defKey: target.defKey,
      ancestors: target.ancestors,
      kind,
      at: this.t,
    });
  }

  private recordWirePulses(wires: readonly WirePulseTarget[] | undefined, kind: string, filterExit?: string): void {
    if (!wires) return;
    for (const w of wires) {
      if (filterExit && w.exit !== filterExit) continue;
      this.wirePulses.set(`${w.key}|${w.exit}`, {
        exit: w.exit,
        kind,
        at: this.t,
      });
    }
  }

  private pulseForwardConceptless(meta: RunGraphMeta, startFlatIdx: number, kind: string): void {
    const visited = new Set<number>([startFlatIdx]);
    const queue: number[] = [startFlatIdx];
    while (queue.length > 0) {
      const u = queue.shift()!;
      for (const edge of meta.outEdgesByFlatIdx.get(u) ?? []) {
        const dst = meta.nodesByFlatIdx[edge.toFlatIdx];
        if (!dst || dst.concept !== null) continue;
        this.recordWirePulses([edge.wire], kind);
        if (!visited.has(dst.flatIdx)) {
          visited.add(dst.flatIdx);
          this.recordPulseForNode(dst, kind);
          queue.push(dst.flatIdx);
        }
      }
    }
  }

  private pulseUpstreamConceptless(meta: RunGraphMeta, startFlatIdx: number, kind: string): void {
    const visited = new Set<number>([startFlatIdx]);
    const queue: number[] = [startFlatIdx];
    while (queue.length > 0) {
      const v = queue.shift()!;
      for (const edge of meta.inEdgesByFlatIdx.get(v) ?? []) {
        const src = meta.nodesByFlatIdx[edge.fromFlatIdx];
        if (!src || src.concept !== null) continue;
        this.recordWirePulses([edge.wire], kind);
        if (!visited.has(src.flatIdx)) {
          visited.add(src.flatIdx);
          this.recordPulseForNode(src, kind);
          queue.push(src.flatIdx);
        }
      }
    }
  }

  private ingestChannelPulses(pulses: readonly ChannelPulse[]): void {
    for (const cp of pulses) {
      const meta = this.runDocs.get(cp.runId);
      if (!meta) continue;

      if (cp.kind === 'in') {
        const matched = meta.autoInNodes.filter((n) => !n.measure || n.measure === cp.measure);
        const targets = matched.length > 0 ? matched : meta.autoInNodes;
        for (const t of targets) {
          this.recordPulseForNode(t, 'in');
          this.recordWirePulses(meta.outWiresByFlatIdx.get(t.flatIdx), 'in');
          this.pulseForwardConceptless(meta, t.flatIdx, 'in');
        }
        continue;
      }

      if (cp.concept) {
        const byConcept = meta.nodesByConcept.get(cp.concept);
        if (!byConcept || byConcept.length === 0) continue;
        const matched = byConcept.filter((n) => !n.measure || n.measure === cp.measure);
        const targets = matched.length > 0 ? matched : byConcept;
        for (const t of targets) {
          this.recordPulseForNode(t, cp.kind);
          if (cp.kind === 'out-open') {
            this.recordWirePulses(meta.inWiresByFlatIdx.get(t.flatIdx), cp.kind);
            this.pulseUpstreamConceptless(meta, t.flatIdx, cp.kind);
          } else if (cp.kind === 'stream') {
            this.recordWirePulses(meta.outWiresByFlatIdx.get(t.flatIdx), cp.kind, 'flow');
            this.pulseUpstreamConceptless(meta, t.flatIdx, cp.kind);
          } else if (cp.kind === 'close') {
            this.recordWirePulses(meta.outWiresByFlatIdx.get(t.flatIdx), cp.kind, 'rest');
          } else if (cp.kind === 'pulse') {
            this.recordWirePulses(meta.inWiresByFlatIdx.get(t.flatIdx), cp.kind);
            this.pulseUpstreamConceptless(meta, t.flatIdx, cp.kind);
            this.recordWirePulses(meta.outWiresByFlatIdx.get(t.flatIdx), cp.kind, 'match');
            this.recordWirePulses(meta.outWiresByFlatIdx.get(t.flatIdx), cp.kind, 'rest');
          }
        }
      }
    }
  }

  private stepInternal(dt: number): void {
    if (!(dt > 0) || this.disposed || this.transitioning || !this.scene) return;
    const sc = this.scene;

    // Apply smooth continuous held-key movement (`move-input`) across spatial worlds
    if (sc.domain !== 'graph-0d') {
      const ix = this.moveInput[0];
      const iy = this.moveInput[1];
      const iz = sc.domain === 'spatial-3d' ? this.moveInput[2] : 0;
      const mag = Math.hypot(ix, iy, iz);
      if (mag > 1e-4) {
        const spd = this.worldId === 'sand' ? 6.5 : this.worldId === 'rpg' ? 6.0 : 8.5;
        const dir: Vec3 = mag > 1 ? [ix / mag, iy / mag, iz / mag] : [ix, iy, iz];
        const delta = scale(dir, spd * dt);
        this.applyCasterDelta(delta, 0);
      }
    }

    const subSteps = dt > 1 / 25 ? 2 : 1;
    const h = dt / subSteps;
    for (let s = 0; s < subSteps; s++) {
      try {
        sc.step(h);
        this.t += h;
        this.ingestChannelPulses(sc.getPulses());
      } catch {
        // Keep the live simulation loop resilient across arbitrary custom graphs.
      }
    }

    // Sync playable caster position across ALL spatial worlds (RPG entity + virtual caster in non-RPG worlds)
    if (this.worldId === 'rpg') {
      const w = sc.world as RpgWorld;
      const caster = w.entities.find((e) => e.name === 'caster');
      if (caster && caster.hp > 0) {
        this.casterPos = [caster.x * TILE, caster.y * TILE, 0];
        if (sc.session instanceof SpatialWorldSession) {
          sc.session.setCasterPos(this.casterPos);
        }
      }
    } else if (sc.domain !== 'graph-0d' && sc.session instanceof SpatialWorldSession && sc.session.casterPos) {
      const sp = sc.session.casterPos;
      if (
        Math.abs(sp[0] - this.casterPos[0]) > 1e-6 ||
        Math.abs(sp[1] - this.casterPos[1]) > 1e-6 ||
        Math.abs(sp[2] - this.casterPos[2]) > 1e-6
      ) {
        this.casterPos = this.clampSpatialPos(sp, 0, 0.5);
        sc.session.setCasterPos(this.casterPos);
      }
    }

    // Record positive measure hints from observed ripples
    for (const r of sc.getRipples()) {
      if (r.concept) {
        this.measureSigns.set(r.concept, 1);
      }
    }

    // Update conservation ledger stats
    const ledger = sc.getLedger();
    const totalIn = sumValues(ledger.inflow);
    const totalAbs = sumValues(ledger.absorbed);
    const totalUnh = sumValues(ledger.unhandled);
    const totalCan = ledgerScalar((ledger as { cancelled?: unknown }).cancelled);
    const sceneMaxImb =
      typeof (ledger as { maxImbalance?: unknown }).maxImbalance === 'number'
        ? (ledger as { maxImbalance: number }).maxImbalance
        : 0;
    const rawImb = Math.max(0, totalAbs + totalUnh + totalCan - totalIn, sceneMaxImb);
    if (rawImb > 1e-9 && rawImb > this.maxImbalance) {
      this.maxImbalance = rawImb;
    }
    if (sc.activeRunCount() === 0 && this.runDocs.size > 24) {
      this.runDocs.clear();
    }
    this.frameRevision++;

    // Expire local pulses and spawn ripples
    for (const [k, p] of [...this.nodePulses.entries()]) {
      if (this.t - p.at > PULSE_TTL) this.nodePulses.delete(k);
    }
    for (const [k, wp] of [...this.wirePulses.entries()]) {
      if (this.t - wp.at > PULSE_TTL) this.wirePulses.delete(k);
    }
    for (let i = this.extraRipples.length - 1; i >= 0; i--) {
      const r = this.extraRipples[i]!;
      if (this.t - r.t >= r.ttl) this.extraRipples.splice(i, 1);
    }
  }

  cast(rawGraph: unknown, opts: SessionCastOptions = {}): CastResult {
    if (this.disposed) return { ok: false, error: 'session disposed' };
    if (this.transitioning || !this.scene) {
      return { ok: false, error: 'Reentrant session transition is not allowed' };
    }
    const sc = this.scene;
    this.lastTouched = Date.now();

    if (rawGraph === null || rawGraph === undefined) {
      return { ok: false, error: 'missing graph document' };
    }

    let jsonText: string;
    let parsedDoc: V1GraphDoc | null = null;
    if (typeof rawGraph === 'string') {
      jsonText = rawGraph;
      try {
        const parsed: unknown = JSON.parse(rawGraph);
        if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) {
          parsedDoc = parsed as V1GraphDoc;
        }
      } catch {
        // Let the native OGMR runtime produce structured JsonError below
      }
    } else {
      jsonText = JSON.stringify(rawGraph);
      if (typeof rawGraph === 'object' && !Array.isArray(rawGraph)) {
        parsedDoc = rawGraph as V1GraphDoc;
      }
    }

    const worldLex: CompiledLexicon = sc.session.lexicon;
    let validationLex: CompiledLexicon = worldLex;
    if (parsedDoc) {
      const declared =
        typeof parsedDoc.lexicon === 'string' && parsedDoc.lexicon.trim().length > 0
          ? parsedDoc.lexicon.trim()
          : null;
      if (declared !== null) {
        if (!isLexiconId(declared)) {
          return {
            ok: false,
            error: `Unknown graph lexicon '${declared}'; expected one of ${LEXICON_IDS.join(', ')}`,
          };
        }
        validationLex = this.registry.forGraph(parsedDoc);
      } else {
        validationLex = worldLex;
      }

      if (!isLexiconCompatibleWithWorld(validationLex.id, this.worldId)) {
        return {
          ok: false,
          error:
            describeLexiconWorldIncompatibility(validationLex.id, this.worldId) ??
            `Graph lexicon '${validationLex.id}' is incompatible with world '${this.worldId}'`,
        };
      }
    }

    const compileWithErrorFormat = (
      lex: CompiledLexicon,
    ): { ok: true; graph: Graph } | { ok: false; result: CastResult } => {
      const gb = new GraphBuilder(lex.lexicon);
      try {
        gb.loadJson(jsonText);
        return { ok: true, graph: gb.build() };
      } catch (err) {
        if (err instanceof OgmrError) {
          const jsonError = formatJsonError(err.jsonError);
          let lastErr = undefined;
          try {
            lastErr = gb.getLastError();
          } catch {
            // ignore
          }
          const rawVal =
            err.validationError && err.validationError.code !== ValidationErrorCode.NONE
              ? err.validationError
              : lastErr && lastErr.code !== ValidationErrorCode.NONE
                ? lastErr
                : undefined;
          const validationError = formatValidationError(
            lex,
            rawVal,
            parsedDoc,
            jsonText,
            err.jsonError,
          );
          return {
            ok: false,
            result: {
              ok: false,
              error: err.message,
              jsonError,
              validationError,
            },
          };
        }
        return {
          ok: false,
          result: {
            ok: false,
            error: err instanceof Error ? err.message : String(err),
          },
        };
      } finally {
        gb.release();
      }
    };

    // 1. Strict layer validation against the graph's exact declared `doc.lexicon`
    if (validationLex.id !== worldLex.id) {
      const strictCheck = compileWithErrorFormat(validationLex);
      if (!strictCheck.ok) {
        return strictCheck.result;
      }
      strictCheck.graph.release();
    }

    // 2. Build execution Graph on the world's runtime lexicon for 1:1 Adapter ID parity
    const compiled = compileWithErrorFormat(worldLex);
    if (!compiled.ok) {
      return compiled.result;
    }

    const graph = compiled.graph;
    try {
      const budget = clamp(Number(opts.budget ?? 300), 10, 5000);
      let locus: SandboxLocus;

      if (sc.domain === 'graph-0d') {
        const isLiveTarget = (id: string | undefined): id is string => {
          if (!id) return false;
          return this.worldId === 'social'
            ? Boolean((sc.world as SocialWorld).actor(id))
            : Boolean((sc.world as OccultWorld).entity(id));
        };
        const validOptActor = isLiveTarget(opts.actorId) ? opts.actorId : '';
        let presetActorId = '';
        if (!validOptActor && typeof opts.preset === 'string' && isLiveTarget(opts.preset)) {
          presetActorId = opts.preset;
        }
        const validCurrentActor = isLiveTarget(this.casterActorId) ? this.casterActorId : '';
        const targetId =
          validOptActor ||
          presetActorId ||
          validCurrentActor ||
          (this.worldId === 'social' ? 'tavern' : 'chalice');
        this.casterActorId = targetId;
        locus =
          this.worldId === 'social'
            ? makeSocialLocusData(targetId, {
                scope: 'actor',
                fromActor: targetId,
                topic: 'live-cast',
              })
            : makeOccultLocusData(targetId, {
                scope: 'entity',
                fromEntity: targetId,
                rite: 'live-rite',
              });
      } else {
        if (opts.aimPos && Array.isArray(opts.aimPos)) {
          if (opts.aimPos.length === 3) {
            this.aimAt3D(
              Number(opts.aimPos[0]),
              Number(opts.aimPos[1]),
              Number(opts.aimPos[2]),
            );
          } else if (opts.aimPos.length === 2) {
            this.aimAtPanel(
              Number(opts.aimPos[0]),
              Number(opts.aimPos[1]),
              opts.panelIdx ?? 0,
            );
          }
        } else if (opts.preset && typeof opts.preset === 'string') {
          this.applyAimPreset(opts.preset);
        }
        let sourceId: string | undefined;
        if (this.worldId === 'rpg') {
          const caster = (sc.world as RpgWorld).entities.find((e) => e.name === 'caster');
          if (caster) sourceId = String(caster.id);
        }
        if (sc.session instanceof SpatialWorldSession) {
          sc.session.setCasterPos(this.casterPos);
        }
        locus = makeSpatialLocusData(
          [this.casterPos[0], this.casterPos[1], this.casterPos[2]],
          [this.casterForward[0], this.casterForward[1], this.casterForward[2]],
          [this.casterNormal[0], this.casterNormal[1], this.casterNormal[2]],
          ...(sourceId !== undefined ? [{ sourceId }] : []),
        );
      }

      const adapterErr = sc.validateGraph(graph);
      if (adapterErr !== null) {
        const validationError = formatValidationError(
          worldLex,
          adapterErr,
          parsedDoc,
          jsonText,
        );
        return {
          ok: false,
          error: `Adapter rejected graph (${validationError?.name ?? adapterErr.code})`,
          validationError,
        };
      }

      const streamTicks = parsedDoc && hasContinuousJet(parsedDoc, validationLex) ? 24 : 1;
      const { runId } = sc.cast(graph, budget, { locus, streamTicks });
      this.totalCasts++;

      if (parsedDoc) {
        for (const [m, s] of extractMeasureSigns(parsedDoc, validationLex)) {
          this.measureSigns.set(m, s);
        }
        const meta = buildRunGraphMeta(parsedDoc, validationLex);
        this.runDocs.set(runId, meta);
        if (this.runDocs.size > 64) {
          const oldestKey = this.runDocs.keys().next().value;
          if (oldestKey !== undefined) this.runDocs.delete(oldestKey);
        }
        for (const entryNode of meta.autoInNodes) {
          this.recordPulseForNode(entryNode, 'in');
          this.recordWirePulses(
            meta.outWiresByFlatIdx.get(entryNode.flatIdx),
            'in',
          );
          this.pulseForwardConceptless(meta, entryNode.flatIdx, 'in');
        }
      }

      this.frameRevision++;
      this.broadcast();
      return { ok: true, runId };
    } catch (err) {
      return {
        ok: false,
        error: err instanceof Error ? err.message : String(err),
      };
    } finally {
      graph.release();
    }
  }

  private clampSpatialPos(pos: Vec3, panelIdx = 0, margin = 0.5): Vec3 {
    const panel = this.look.panels[panelIdx] ?? this.look.panels[0];
    if (!panel || panel.isGraph) {
      return [pos[0], pos[1], pos[2]];
    }
    if (this.scene?.domain === 'spatial-3d' && panel.bounds3d) {
      const [x0, x1, y0, y1, z0, z1] = panel.bounds3d;
      const mx = Math.min(margin, Math.max(0, (x1 - x0) * 0.25));
      const my = Math.min(margin, Math.max(0, (y1 - y0) * 0.25));
      const mz = Math.min(margin, Math.max(0, (z1 - z0) * 0.25));
      return [
        clamp(pos[0], x0 + mx, x1 - mx),
        clamp(pos[1], y0 + my, y1 - my),
        clamp(pos[2], z0 + mz, z1 - mz),
      ];
    }
    const [u0, u1, v0, v1] = panel.bounds;
    const mu = Math.min(margin, Math.max(0, (u1 - u0) * 0.25));
    const mv = Math.min(margin, Math.max(0, (v1 - v0) * 0.25));
    const out: [number, number, number] = [pos[0], pos[1], pos[2]];
    out[panel.u] = clamp(pos[panel.u], u0 + mu, u1 - mu);
    out[panel.v] = clamp(pos[panel.v], v0 + mv, v1 - mv);
    return out;
  }

  private applyCasterDelta(delta: Vec3, panelIdx = 0): void {
    if (!this.scene || this.scene.domain === 'graph-0d') return;
    if (this.worldId === 'rpg') {
      const w = this.scene.world as RpgWorld;
      const caster = w.entities.find((e) => e.name === 'caster');
      if (!caster || caster.hp <= 0) {
        return;
      }
      const curX = caster.x;
      const curY = caster.y;
      const nextX = clamp(curX + delta[0] / TILE, 0.8, w.w - 0.8);
      const nextY = clamp(curY + delta[1] / TILE, 0.8, w.h - 0.8);
      if (!w.isWall(nextX, curY)) {
        caster.x = nextX;
      }
      if (!w.isWall(caster.x, nextY)) {
        caster.y = nextY;
      }
      this.casterPos = [caster.x * TILE, caster.y * TILE, 0];
      if (this.scene.session instanceof SpatialWorldSession) {
        this.scene.session.setCasterPos(this.casterPos);
      }
      return;
    }

    if (this.worldId === 'sand') {
      const w = this.scene.world as SandWorld;
      const clamped = this.clampSpatialPos(
        [this.casterPos[0] + delta[0], this.casterPos[1] + delta[1], 0],
        panelIdx,
        0.5,
      );
      const candX = clamped[0];
      const candY = Math.max(1.25, clamped[1]);
      const isSandSolid = (mx: number, my: number): boolean => {
        const cx = Math.floor(mx / SAND_CELL);
        const cy = Math.floor(my / SAND_CELL);
        if (!w.inside(cx, cy)) return true;
        const m = w.get(cx, cy);
        return m === SAND_STONE || m === SAND_WOOD || m === SAND_METAL || m === SAND_ICE;
      };
      let nx = this.casterPos[0];
      let ny = Math.max(1.25, this.casterPos[1]);
      if (!isSandSolid(candX, ny)) nx = candX;
      if (!isSandSolid(nx, candY) || (isSandSolid(nx, ny) && candY > ny)) ny = candY;
      this.casterPos = [nx, ny, 0];
      if (this.scene.session instanceof SpatialWorldSession) {
        this.scene.session.setCasterPos(this.casterPos);
      }
      return;
    }

    if (this.worldId === 'voxel3d') {
      const w = this.scene.world as VoxelWorld;
      const clamped = this.clampSpatialPos(
        [
          this.casterPos[0] + delta[0],
          this.casterPos[1] + delta[1],
          this.casterPos[2] + delta[2],
        ],
        panelIdx,
        0.5,
      );
      const isClear = (x: number, y: number, z: number): boolean =>
        !w.solidAt([x, y, z]) && !w.solidAt([x, y, Math.max(0, z - 0.2)]);
      let nx = this.casterPos[0];
      let ny = this.casterPos[1];
      let nz = this.casterPos[2];
      if (isClear(clamped[0], ny, nz)) nx = clamped[0];
      if (isClear(nx, clamped[1], nz)) ny = clamped[1];
      if (isClear(nx, ny, clamped[2]) || (w.solidAt([nx, ny, nz]) && clamped[2] > nz)) {
        nz = clamped[2];
      }
      this.casterPos = [nx, ny, nz];
      if (this.scene.session instanceof SpatialWorldSession) {
        this.scene.session.setCasterPos(this.casterPos);
      }
      return;
    }

    const next: Vec3 = [
      this.casterPos[0] + delta[0],
      this.casterPos[1] + delta[1],
      this.casterPos[2] + delta[2],
    ];
    this.casterPos = this.clampSpatialPos(next, panelIdx, 0.5);
    if (this.scene.session instanceof SpatialWorldSession) {
      this.scene.session.setCasterPos(this.casterPos);
    }
  }

  aimAt3D(x: number, y: number, z: number): void {
    if (this.disposed || !this.scene || this.scene.domain === 'graph-0d') return;
    if (!Number.isFinite(x) || !Number.isFinite(y) || !Number.isFinite(z)) return;
    this.lastTouched = Date.now();
    const is3d = this.scene.domain === 'spatial-3d';
    const targetZ = is3d ? z : this.casterPos[2];
    this.aimTarget = [x, y, targetZ];
    const diff: Vec3 = [
      x - this.casterPos[0],
      y - this.casterPos[1],
      targetZ - this.casterPos[2],
    ];
    if (len(diff) > 1e-4) {
      const fwd = norm(diff, this.casterForward);
      this.casterForward = fwd;
      this.casterNormal = is3d
        ? Math.abs(fwd[2]) > 0.98
          ? [1, 0, 0]
          : [0, 0, 1]
        : [0, 0, 1];
    }
  }

  aimAtPanel(u: number, v: number, panelIdx = 0): void {
    if (this.disposed || !this.scene) return;
    if (!Number.isFinite(u) || !Number.isFinite(v)) return;
    const panel = this.look.panels[panelIdx] ?? this.look.panels[0];
    if (!panel || panel.isGraph) return;
    const target: [number, number, number] = [
      this.casterPos[0],
      this.casterPos[1],
      this.casterPos[2],
    ];
    target[panel.u] = u;
    target[panel.v] = v;
    this.aimTarget = target;
    const diff: Vec3 = [
      target[0] - this.casterPos[0],
      target[1] - this.casterPos[1],
      target[2] - this.casterPos[2],
    ];
    if (len(diff) > 1e-4) {
      const fwd = norm(diff, this.casterForward);
      this.casterForward = fwd;
      this.casterNormal =
        this.scene.domain === 'spatial-3d'
          ? Math.abs(fwd[2]) > 0.98
            ? [1, 0, 0]
            : [0, 0, 1]
          : [0, 0, 1];
    }
  }

  applyAimPreset(preset: string): void {
    if (this.disposed || !this.scene) return;
    if (typeof preset !== 'string' || !preset.trim()) return;
    this.lastTouched = Date.now();
    const locus = this.scene.defaultLocus(preset.trim());
    if (isSpatialLocus(locus)) {
      const fwd = norm(locus.forward, this.casterForward);
      this.casterForward = fwd;
      this.casterNormal =
        this.scene.domain === 'spatial-3d'
          ? Math.abs(fwd[2]) > 0.98
            ? [1, 0, 0]
            : [0, 0, 1]
          : norm(locus.normal, [0, 0, 1]);
      const aimDist = 8;
      this.aimTarget = [
        this.casterPos[0] + fwd[0] * aimDist,
        this.casterPos[1] + fwd[1] * aimDist,
        this.casterPos[2] + fwd[2] * aimDist,
      ];
    } else if (locus.kind === 'social') {
      this.casterActorId = locus.actorId;
    } else if (locus.kind === 'occult') {
      this.casterActorId = locus.entityId;
    }
  }

  moveCaster(du: number, dv: number, panelIdx = 0, dz = 0): void {
    if (this.disposed || !this.scene || this.scene.domain === 'graph-0d') return;
    this.lastTouched = Date.now();
    const panel = this.look.panels[panelIdx] ?? this.look.panels[0];
    if (!panel || panel.isGraph) return;
    const delta: [number, number, number] = [0, 0, 0];
    const safeDu = Number.isFinite(du) ? du : 0;
    const safeDv = Number.isFinite(dv) ? dv : 0;
    const safeDz = Number.isFinite(dz) ? dz : 0;
    delta[panel.u] += safeDu;
    delta[panel.v] += safeDv;
    if (this.scene.domain === 'spatial-3d' && safeDz !== 0) {
      const thirdAxis = (3 - panel.u - panel.v) as 0 | 1 | 2;
      delta[thirdAxis] += safeDz;
    }
    this.applyCasterDelta(delta, panelIdx);
    this.frameRevision++;
    this.broadcast();
  }

  moveCaster3D(dx: number, dy: number, dz: number): void {
    if (this.disposed || !this.scene || this.scene.domain === 'graph-0d') return;
    this.lastTouched = Date.now();
    const delta: Vec3 = [
      Number.isFinite(dx) ? dx : 0,
      Number.isFinite(dy) ? dy : 0,
      this.scene.domain === 'spatial-3d' && Number.isFinite(dz) ? dz : 0,
    ];
    this.applyCasterDelta(delta, 0);
    this.frameRevision++;
    this.broadcast();
  }

  spawnAt3D(x: number, y: number, z: number): void {
    if (this.disposed || !this.scene) return;
    if (!Number.isFinite(x) || !Number.isFinite(y) || !Number.isFinite(z)) return;
    this.lastTouched = Date.now();
    if (this.scene.domain === 'graph-0d') {
      this.spawnAt(0, 0, 0);
      return;
    }
    const clamped = this.clampSpatialPos([x, y, z], 0, 0.35);
    this.scene.spawnAt(clamped);
    const labelMap: Record<string, string> = {
      rpg: '+Goblin',
      rigid2d: '+Crate',
      sand: '+Sand',
      kinematic3d: '+Mass',
      rapier3d: '+Crate',
      voxel3d: '+Mob',
    };
    this.extraRipples.push({
      t: this.t,
      ttl: 0.45,
      pos: [clamped[0], clamped[1], clamped[2]],
      radius: 0.9,
      kind: 'spawn',
      label: labelMap[this.worldId] ?? '+Spawn',
    });
    this.frameRevision++;
    this.broadcast();
  }

  spawnAt(u: number, v: number, panelIdx = 0): void {
    if (this.disposed || !this.scene) return;
    this.lastTouched = Date.now();
    const panel = this.look.panels[panelIdx] ?? this.look.panels[0];
    if (!panel) return;

    if (this.scene.domain === 'graph-0d') {
      this.scene.spawnAt([0, 0, 0]);
      if (this.worldId === 'social') {
        const actors = (this.scene.world as SocialWorld).actorList();
        const newest = actors[actors.length - 1];
        if (newest) {
          this.extraRipples.push({
            t: this.t,
            ttl: 0.55,
            pos: [newest.hint[0], 1 - newest.hint[1], 0],
            radius: 0.08,
            kind: 'spawn',
            label: `+${newest.name}`,
            actorId: newest.id,
          });
        }
      } else if (this.worldId === 'occult') {
        const entities = (this.scene.world as OccultWorld).entityList();
        const newest = entities[entities.length - 1];
        if (newest) {
          this.extraRipples.push({
            t: this.t,
            ttl: 0.55,
            pos: [newest.hint[0], 1 - newest.hint[1], 0],
            radius: 0.08,
            kind: 'spawn',
            label: `+${newest.name}`,
            actorId: newest.id,
          });
        }
      }
      this.frameRevision++;
      this.broadcast();
      return;
    }

    const pos: [number, number, number] =
      this.worldId === 'voxel3d'
        ? [8, 6, 4.5]
        : this.scene.domain === 'spatial-3d'
          ? [10, 0, 1.5]
          : [u, v, 0];
    pos[panel.u] = u;
    pos[panel.v] = v;

    this.scene.spawnAt(pos);
    const labelMap: Record<string, string> = {
      rpg: '+Goblin',
      rigid2d: '+Crate',
      sand: '+Sand',
      kinematic3d: '+Mass',
      rapier3d: '+Crate',
      voxel3d: '+Mob',
    };
    this.extraRipples.push({
      t: this.t,
      ttl: 0.45,
      pos: [pos[0], pos[1], pos[2]],
      radius: 0.9,
      kind: 'spawn',
      label: labelMap[this.worldId] ?? '+Spawn',
    });
    this.frameRevision++;
    this.broadcast();
  }

  control(cmd: Record<string, unknown>): ControlResult {
    if (this.disposed) return { ok: false };
    if (this.transitioning) {
      throw new Error('Reentrant session transition is not allowed');
    }
    if (!this.scene) return { ok: false };
    this.lastTouched = Date.now();
    const action = String(cmd.action ?? '');

    if (action === 'pause') {
      this.paused = Boolean(cmd.value);
    } else if (action === 'step') {
      this.paused = true;
      this.stepInternal((1 / 30) * this.timeScale);
    } else if (action === 'speed') {
      const next = Number(cmd.value ?? 1);
      if (Number.isFinite(next)) this.timeScale = clamp(next, 0.1, 3);
    } else if (action === 'reset') {
      this.initWorld(this.worldId);
      if (this.disposed || !this.scene) return { ok: false };
    } else if (action === 'switch-world' && typeof cmd.world === 'string') {
      this.initWorld(cmd.world);
      if (this.disposed || !this.scene) return { ok: false };
    } else if (action === 'world-action' && typeof cmd.id === 'string') {
      this.scene.act(cmd.id, cmd);
    } else if (action === 'move-input') {
      const rx = Number(cmd.dx ?? 0);
      const ry = Number(cmd.dy ?? 0);
      const rz = Number(cmd.dz ?? 0);
      this.moveInput = [
        Number.isFinite(rx) ? clamp(rx, -1, 1) : 0,
        Number.isFinite(ry) ? clamp(ry, -1, 1) : 0,
        Number.isFinite(rz) ? clamp(rz, -1, 1) : 0,
      ];
      return { ok: true };
    } else if (action === 'move') {
      if (
        cmd.dx !== undefined ||
        cmd.dy !== undefined ||
        (cmd.dz !== undefined && cmd.du === undefined && cmd.dv === undefined)
      ) {
        this.moveCaster3D(Number(cmd.dx ?? 0), Number(cmd.dy ?? 0), Number(cmd.dz ?? 0));
      } else {
        this.moveCaster(
          Number(cmd.du ?? 0),
          Number(cmd.dv ?? 0),
          Number(cmd.panel ?? 0),
          Number(cmd.dz ?? 0),
        );
      }
      return { ok: true };
    } else if (action === 'aim') {
      if (Array.isArray(cmd.pos) && cmd.pos.length === 3) {
        this.aimAt3D(Number(cmd.pos[0]), Number(cmd.pos[1]), Number(cmd.pos[2]));
      } else {
        this.aimAtPanel(Number(cmd.u ?? 0), Number(cmd.v ?? 0), Number(cmd.panel ?? 0));
      }
      this.frameRevision++;
      if (this.paused) this.broadcast();
      return { ok: true };
    } else if (action === 'aim-preset' && typeof cmd.preset === 'string') {
      this.applyAimPreset(cmd.preset);
    } else if (action === 'select-actor' && typeof cmd.actorId === 'string') {
      const id = cmd.actorId;
      const valid =
        this.scene.domain !== 'graph-0d' ||
        (this.worldId === 'social'
          ? Boolean((this.scene.world as SocialWorld).actor(id))
          : Boolean((this.scene.world as OccultWorld).entity(id)));
      if (valid) {
        this.casterActorId = id;
      }
    } else if (action === 'spawn') {
      if (Array.isArray(cmd.pos) && cmd.pos.length === 3) {
        this.spawnAt3D(Number(cmd.pos[0]), Number(cmd.pos[1]), Number(cmd.pos[2]));
      } else {
        this.spawnAt(Number(cmd.u ?? 0), Number(cmd.v ?? 0), Number(cmd.panel ?? 0));
      }
      return { ok: true };
    } else if (action === 'cancel-all') {
      this.scene.cancelAll();
    }

    this.frameRevision++;
    this.broadcast();
    return { ok: true };
  }

  buildFrame(): LiveFramePacket {
    if (this.disposed || !this.scene) {
      throw new Error('LiveSession has been disposed');
    }
    const sc = this.scene;
    const coords = this.look.nodeCoords?.();
    const rawView = sc.getView();

    // Enrich 0D world view items with normalized `[x, y, 0]` coordinates for canvas overlays
    const view: LiveWorldView = {
      carriers: rawView.carriers.map((c) => {
        const pt = resolveCoord(c.pos, c.actorId, coords);
        return pt ? { ...c, pos: pt } : { ...c };
      }),
      emitters: rawView.emitters.map((em) => {
        const pt = resolveCoord(em.pos, em.actorId, coords);
        return pt ? { ...em, pos: pt } : { ...em };
      }),
      modifiers: rawView.modifiers.map((m) => {
        const pt = resolveCoord(m.pos, m.actorId, coords);
        return pt ? { ...m, pos: pt } : { ...m };
      }),
      gates: rawView.gates.map((g) => {
        const pt = resolveCoord(g.pos, g.actorId, coords);
        return pt ? { ...g, pos: pt } : { ...g };
      }),
      joins: (rawView.joins ?? []).map((j) => {
        const jActorId = (j as ViewJoin & { actorId?: string }).actorId;
        const pt = resolveCoord(j.pos, jActorId, coords);
        return pt ? { ...j, pos: pt } : { ...j };
      }),
      ...(rawView.beams ? { beams: rawView.beams.map((b) => ({ ...b })) } : {}),
      ...(rawView.tethers ? { tethers: rawView.tethers.map((t) => ({ ...t })) } : {}),
      ...(rawView.waves ? { waves: rawView.waves.map((w) => ({ ...w })) } : {}),
    };

    const ripples: LiveRipplePacket[] = [];
    for (const r of sc.getRipples()) {
      const rActorId = (r as WorldRipple & { actorId?: string }).actorId;
      const pt = resolveCoord(r.pos, rActorId, coords);
      if (!pt) continue;
      const age = Math.max(0, this.t - r.t);
      if (age > r.ttl) continue;
      ripples.push({
        age,
        ttl: r.ttl,
        pos: pt,
        radius: r.radius,
        kind: r.kind,
        ...(r.concept !== undefined ? { concept: r.concept } : {}),
        ...(r.sign !== undefined ? { sign: r.sign } : {}),
        ...(r.label !== undefined ? { label: r.label } : {}),
        ...(rActorId !== undefined ? { actorId: rActorId } : {}),
      });
    }
    for (const r of this.extraRipples) {
      const age = Math.max(0, this.t - r.t);
      if (age > r.ttl) continue;
      ripples.push({
        age,
        ttl: r.ttl,
        pos: r.pos,
        radius: r.radius,
        kind: r.kind,
        ...(r.concept !== undefined ? { concept: r.concept } : {}),
        ...(r.sign !== undefined ? { sign: r.sign } : {}),
        ...(r.label !== undefined ? { label: r.label } : {}),
        ...(r.actorId !== undefined ? { actorId: r.actorId } : {}),
      });
    }

    const pulses: LiveNodePulse[] = [];
    for (const [key, p] of this.nodePulses.entries()) {
      const intensity = clamp(1 - (this.t - p.at) / PULSE_TTL, 0, 1);
      if (intensity > 0.02) {
        pulses.push({
          key,
          defKey: p.defKey,
          ...(p.ancestors.length > 0 ? { ancestors: [...p.ancestors] } : {}),
          kind: p.kind,
          intensity,
        });
      }
    }

    const wirePulses: LiveWirePulse[] = [];
    for (const [fullKey, wp] of this.wirePulses.entries()) {
      const intensity = clamp(1 - (this.t - wp.at) / PULSE_TTL, 0, 1);
      if (intensity > 0.02) {
        const pipeIdx = fullKey.lastIndexOf('|');
        const key = pipeIdx >= 0 ? fullKey.slice(0, pipeIdx) : fullKey;
        wirePulses.push({
          key,
          ...(wp.exit ? { exit: wp.exit } : {}),
          kind: wp.kind,
          intensity,
        });
      }
    }

    const ledger = sc.getLedger();
    const activeRuns = sc.activeRunCount();
    const totalIn = sumValues(ledger.inflow);
    const totalAbs = sumValues(ledger.absorbed);
    const totalUnh = sumValues(ledger.unhandled);
    const cancelled = ledgerScalar((ledger as { cancelled?: unknown }).cancelled);
    const cancelledByMeasure = copyCancelledByMeasure(ledger);
    const rawHeld = (ledger as { held?: unknown }).held;
    const held =
      rawHeld !== undefined
        ? ledgerScalar(rawHeld)
        : activeRuns > 0
          ? Math.max(0, totalIn - totalAbs - totalUnh - cancelled)
          : 0;
    const loss = Math.max(0, totalIn - totalAbs - totalUnh - held - cancelled);
    const dissipated: Record<string, number> = loss > 0.05 ? { conversion: loss } : {};

    const sceneMaxImb =
      typeof (ledger as { maxImbalance?: unknown }).maxImbalance === 'number'
        ? (ledger as { maxImbalance: number }).maxImbalance
        : 0;
    const maxImbalance = Math.max(this.maxImbalance, sceneMaxImb > 1e-9 ? sceneMaxImb : 0);

    const delivered = { ...ledger.absorbed };
    const net: Record<string, number> = {};
    for (const [m, v] of Object.entries(delivered)) {
      net[m] = v * (this.measureSigns.get(m) ?? 1);
    }

    const frameLedger: LiveFrameLedger = {
      inflow: { ...ledger.inflow },
      absorbed: { ...ledger.absorbed },
      unhandled: { ...ledger.unhandled },
      held,
      cancelled,
      cancelledByMeasure,
      diagnostics: ledger.diagnostics,
    };

    const meta = WORLD_META.find((w) => w.id === this.worldId);
    return {
      sessionId: this.id,
      world: this.worldId,
      domain: sc.domain,
      lexiconId: sc.lexiconId,
      t: this.t,
      paused: this.paused,
      timeScale: this.timeScale,
      panels: this.look.panels,
      key: this.look.key,
      actions: [...(meta?.actions ?? [])],
      caster:
        sc.domain === 'graph-0d'
          ? { actorId: this.casterActorId }
          : {
              pos: this.casterPos,
              forward: this.casterForward,
              ...(this.aimTarget ? { aimTarget: this.aimTarget } : {}),
            },
      draw: this.look.draw(),
      view,
      ripples,
      pulses,
      wirePulses,
      metrics: sc.metrics(),
      baselineMetrics: this.baselineMetrics,
      ledger: frameLedger,
      stats: {
        activeRuns,
        totalCasts: this.totalCasts,
        inflow: { ...ledger.inflow },
        absorbed: { ...ledger.absorbed },
        unhandled: { ...ledger.unhandled },
        held,
        cancelled,
        cancelledByMeasure: { ...cancelledByMeasure },
        diagnostics: ledger.diagnostics,
        maxImbalance,
        delivered,
        net,
        dissipated,
      },
      events: sc.getEvents().slice(-32),
    };
  }

  dispose(): void {
    if (this.disposed) return;
    this.disposed = true;
    const sc = this.scene;
    this.scene = null;

    let hasErr = false;
    let firstErr: unknown = undefined;
    const capture = (fn: () => void): void => {
      try {
        fn();
      } catch (err) {
        if (!hasErr) {
          hasErr = true;
          firstErr = err;
        }
      }
    };

    capture(() => this.stopLoop());

    const subs = [...this.subscribers.values()];
    this.subscribers.clear();
    for (const sub of subs) {
      capture(() => {
        sub.pending = null;
        sub.draining = false;
        sub.stalledSince = null;
        this.clearDrainListener(sub);
        if (!sub.res.writableEnded) sub.res.end();
      });
    }

    capture(() => {
      this.aimTarget = null;
      this.moveInput = [0, 0, 0];
      this.runDocs.clear();
      this.nodePulses.clear();
      this.wirePulses.clear();
      this.extraRipples.length = 0;
    });

    if (sc) {
      capture(() => sc.dispose());
    }

    if (hasErr) {
      throw firstErr;
    }
  }
}

/* ========================================================================= */
/* 4. Session Lifecycle Manager (`SessionManager`)                           */
/* ========================================================================= */

export class SessionManager {
  private readonly ctx: Context;
  private readonly registry: CompiledLexiconRegistry;
  private readonly sharedAdapters: SharedSceneAdapters;
  private readonly ownedAdapters: Array<Adapter<unknown>> = [];
  private readonly sessions = new Map<string, LiveSession>();
  private readonly gcTimer: ReturnType<typeof setInterval>;
  private readonly maxSessions = 32;

  constructor(
    ctx: Context,
    registry: CompiledLexiconRegistry,
    sharedAdapters: SharedSceneAdapters = {},
  ) {
    this.ctx = ctx;
    this.registry = registry;
    try {
      const spatialAdapter =
        sharedAdapters.spatialAdapter ?? createSpatialAdapter(ctx, registry.alchemy);
      if (!sharedAdapters.spatialAdapter) {
        this.ownedAdapters.push(spatialAdapter as Adapter<unknown>);
      }
      const socialAdapter =
        sharedAdapters.socialAdapter ?? createSocialAdapter(ctx, registry.social);
      if (!sharedAdapters.socialAdapter) {
        this.ownedAdapters.push(socialAdapter as Adapter<unknown>);
      }
      const occultAdapter =
        sharedAdapters.occultAdapter ?? createOccultAdapter(ctx, registry.occult);
      if (!sharedAdapters.occultAdapter) {
        this.ownedAdapters.push(occultAdapter as Adapter<unknown>);
      }
      this.sharedAdapters = {
        spatialAdapter,
        socialAdapter,
        occultAdapter,
      };
    } catch (err) {
      for (let i = this.ownedAdapters.length - 1; i >= 0; i--) {
        try {
          this.ownedAdapters[i]!.release();
        } catch {
          // Preserve construction failure
        }
      }
      this.ownedAdapters.length = 0;
      throw err;
    }

    this.gcTimer = setInterval(() => {
      const now = Date.now();
      for (const [id, s] of [...this.sessions.entries()]) {
        if (s.subscriberCount > 0) continue;
        if (now - s.lastTouched > 90_000) {
          this.sessions.delete(id);
          try {
            s.dispose();
          } catch {
            // Never crash background idle-session GC on teardown callback errors.
          }
        }
      }
    }, 30_000);
    this.gcTimer.unref?.();
  }

  create(worldId = 'rpg'): LiveSession {
    if (this.sessions.size >= this.maxSessions) {
      let oldest: [string, LiveSession] | null = null;
      for (const entry of this.sessions.entries()) {
        if (
          entry[1].subscriberCount === 0 &&
          (!oldest || entry[1].lastTouched < oldest[1].lastTouched)
        ) {
          oldest = entry;
        }
      }
      const victim = oldest ?? this.sessions.entries().next().value;
      if (victim) {
        this.sessions.delete(victim[0]);
        try {
          victim[1].dispose();
        } catch {
          // Evicted session is already removed; proceed with creating the new session.
        }
      }
    }
    const id = randomBytes(6).toString('hex');
    const session = new LiveSession(
      id,
      this.ctx,
      this.registry,
      worldId,
      this.sharedAdapters,
      () => {
        this.sessions.delete(id);
      },
    );
    this.sessions.set(id, session);
    return session;
  }

  get(id: string): LiveSession | undefined {
    return this.sessions.get(id);
  }

  remove(id: string): boolean {
    const s = this.sessions.get(id);
    if (!s) return false;
    this.sessions.delete(id);
    s.dispose();
    return true;
  }

  get size(): number {
    return this.sessions.size;
  }

  disposeAll(): void {
    clearInterval(this.gcTimer);
    const all = [...this.sessions.values()];
    this.sessions.clear();
    let hasErr = false;
    let firstErr: unknown = undefined;
    for (const s of all) {
      try {
        s.dispose();
      } catch (err) {
        if (!hasErr) {
          hasErr = true;
          firstErr = err;
        }
      }
    }
    for (let i = this.ownedAdapters.length - 1; i >= 0; i--) {
      try {
        this.ownedAdapters[i]!.release();
      } catch (err) {
        if (!hasErr) {
          hasErr = true;
          firstErr = err;
        }
      }
    }
    this.ownedAdapters.length = 0;
    if (hasErr) {
      throw firstErr;
    }
  }
}
