/**
 * Records a magic run in ANY `DomainScenario` (2D spatial, 3D spatial, OR 0D graph world)
 * as a clean serializable `Trace` for the interactive `viz/` frontend (`ogmr/0.8`).
 */
import type { DomainKind } from '../harness/types.ts';
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import type { FlowNode, Magic, ScopeUse, SpellDef } from '../src/format/types.ts';
import { Performer, type PerformerEvent, type RunView } from '../src/performer/performer.ts';
import type { Vec3 } from '../src/util/vec.ts';
import type { SpatialLocus } from '../kits/spatial.ts';
import type { Scene } from '../worlds/scenes.ts';
import { lookOf, type Drawable, type Panel } from './draw.ts';

export interface NodeInfo {
  role: FlowNode['role'];
  radius?: number;
  coneCos?: number;
  duration?: number;
  scope?: ScopeUse;
  concepts?: Array<[string, number]>;
  trigger?: string;
  payload?: string;
}

/** Top signal/modulation concept delivered downstream from node `idx` inside a Flow DAG Spell. */
function topPayload(def: SpellDef, startIdx: number): string | undefined {
  const acc = new Map<string, number>();
  const walk = (i: number, w: number, visited: Set<number>): void => {
    if (visited.has(i)) return;
    visited.add(i);
    const n = def.nodes[i];
    if (!n) return;
    if (n.role === 'emit' || n.role === 'modulate') {
      for (const c of n.channels) acc.set(c.concept, (acc.get(c.concept) ?? 0) + w * c.weight);
    }
    for (const e of def.edges) {
      if (e.from === i) walk(e.to, w * e.weight, new Set(visited));
    }
  };
  walk(startIdx, 1, new Set());
  return [...acc].sort((a, b) => b[1] - a[1])[0]?.[0];
}

export function nodeInfo(def: SpellDef, idx: number): NodeInfo {
  const n = def.nodes[idx]!;
  const args = 'scope' in n && n.scope ? n.scope.args : {};
  const radius = typeof args.radius === 'number' ? args.radius : typeof args.bodyRadius === 'number' ? args.bodyRadius : undefined;
  const coneCos = typeof args.coneCos === 'number' ? args.coneCos : -1;
  switch (n.role) {
    case 'emit':
      return {
        role: n.role,
        ...(radius !== undefined ? { radius } : {}),
        coneCos,
        duration: n.duration,
        ...(n.scope ? { scope: n.scope } : {}),
        concepts: n.channels.map((c) => [c.concept, c.value * c.weight]),
      };
    case 'modulate':
      return {
        role: n.role,
        ...(radius !== undefined ? { radius } : {}),
        coneCos,
        duration: n.duration,
        ...(n.scope ? { scope: n.scope } : {}),
        concepts: n.channels.map((c) => [c.concept, c.value * c.weight]),
      };
    case 'gate':
      return {
        role: n.role,
        ...(radius !== undefined ? { radius } : {}),
        coneCos,
        duration: n.duration,
        trigger: n.trigger,
        ...(n.scope ? { scope: n.scope } : {}),
        concepts: n.sensor ? [[n.sensor, 1]] : [],
        payload: topPayload(def, idx),
      };
    case 'propagate':
      return {
        role: n.role,
        radius: radius ?? 0.12,
        duration: n.duration,
        ...(n.scope ? { scope: n.scope } : {}),
        concepts: n.modifiers.map((c) => [c.concept, c.value]),
        payload: topPayload(def, idx),
      };
    case 'port':
      return { role: n.role };
  }
}

function allNodes(m: Magic): Record<string, NodeInfo> {
  const out: Record<string, NodeInfo> = {};
  m.instances.forEach((inst, instIdx) => {
    const def = m.defs[inst.spell];
    if (!def) return;
    def.nodes.forEach((_, nodeIdx) => {
      out[`${instIdx}:${nodeIdx}`] = nodeInfo(def, nodeIdx);
    });
  });
  return out;
}

/** Project any opaque Locus (SpatialLocus OR 0D graph locus) into a canvas-space point for overlays. */
function locusToPoint(locus: unknown, coords?: Record<string, [number, number, number]>): { pos?: Vec3; forward?: Vec3; actorId?: string } {
  if (!locus || typeof locus !== 'object') return {};
  const sp = locus as Partial<SpatialLocus>;
  if (Array.isArray(sp.pos) && sp.pos.length === 3) {
    return { pos: sp.pos, ...(Array.isArray(sp.forward) && sp.forward.length === 3 ? { forward: sp.forward } : {}) };
  }
  const g = locus as { actorId?: string; entityId?: string };
  const id = g.actorId ?? g.entityId;
  if (id && coords && coords[id]) {
    return { pos: coords[id], actorId: id };
  }
  return id ? { actorId: id } : {};
}

export interface VizViewItem {
  id: number;
  instance: number;
  node: number;
  pos?: Vec3;
  forward?: Vec3;
  actorId?: string;
  radius?: number;
  coneCos?: number;
  [k: string]: unknown;
}

export interface VizRunView {
  t: number;
  carriers: VizViewItem[];
  emitters: VizViewItem[];
  modifiers: VizViewItem[];
  gates: VizViewItem[];
  joins: Array<{ instance: number; pos?: Vec3; actorId?: string; arrivals: number; held: number }>;
}

function projectView(view: RunView<unknown>, magic: Magic, coords?: Record<string, [number, number, number]>): VizRunView {
  const scopeMetrics = (scope?: ScopeUse) => ({
    radius: typeof scope?.args?.radius === 'number' ? scope.args.radius : typeof scope?.args?.bodyRadius === 'number' ? scope.args.bodyRadius : 0.15,
    coneCos: typeof scope?.args?.coneCos === 'number' ? scope.args.coneCos : -1,
  });
  return {
    t: view.t,
    carriers: view.carriers.map((c) => {
      const def = magic.defs[magic.instances[c.instance]!.spell];
      const n = def?.nodes[c.node];
      const sc = n && 'scope' in n ? n.scope : undefined;
      return {
        id: c.id,
        instance: c.instance,
        node: c.node,
        held: c.held,
        radius: typeof sc?.args?.bodyRadius === 'number' ? sc.args.bodyRadius : 0.15,
        ...locusToPoint(c.locus, coords),
      };
    }),
    emitters: view.emitters.map((em) => ({
      id: em.id,
      instance: em.instance,
      node: em.node,
      parts: em.parts,
      progress: em.progress,
      rate: em.rate,
      remaining: em.remaining,
      ...scopeMetrics(em.scope),
      ...locusToPoint(em.locus, coords),
    })),
    modifiers: view.modifiers.map((m) => ({
      id: m.id,
      instance: m.instance,
      node: m.node,
      concept: m.concept,
      strength: m.strength,
      remaining: m.remaining,
      ...scopeMetrics(m.scope),
      ...locusToPoint(m.locus, coords),
    })),
    gates: view.gates.map((g) => ({
      id: g.id,
      instance: g.instance,
      node: g.node,
      trigger: g.trigger,
      ready: g.ready,
      remaining: g.remaining,
      ...scopeMetrics(g.scope),
      ...locusToPoint(g.locus, coords),
    })),
    joins: view.joins.map((j) => ({
      instance: j.instance,
      arrivals: j.arrivals,
      held: j.held,
      ...locusToPoint(j.locus, coords),
    })),
  };
}

export interface TraceEvent {
  t: number;
  type: PerformerEvent['type'];
  instance?: number;
  nodeIdx?: number;
  role?: string;
  id?: number;
  flux?: number;
  detail?: string;
  from?: { instance: number; port: number };
  pos?: Vec3;
  forward?: Vec3;
  actorId?: string;
  node?: NodeInfo;
}

export interface TraceFrame {
  t: number;
  view: VizRunView;
  draw: Drawable[];
  delivered: Record<string, number>;
  net: Record<string, number>;
  dissipated: Record<string, number>;
  held: number;
}

export interface Trace {
  world: string;
  domain: DomainKind;
  panels: Panel[];
  key: Array<[string, string]>;
  cast: { origin?: Vec3; forward?: Vec3; actorId?: string; budget: number };
  groundings: Array<{ concept: string; fidelity: string }>;
  aspects: string[];
  carriers: boolean;
  magic: Magic;
  nodes: Record<string, NodeInfo>;
  frames: TraceFrame[];
  events: TraceEvent[];
  metrics: { before: Record<string, number>; after: Record<string, number> };
  result: {
    done: boolean;
    cancelled: boolean;
    t: number;
    imbalance: number;
    delivered: number;
    dissipated: Record<string, number>;
    adapterErrors: number;
    limitHits: number;
    error: string | null;
  };
}

export interface RecordOptions {
  budget?: number;
  dt?: number;
  every?: number;
  maxSeconds?: number;
  settle?: number;
  preset?: string;
  castOverride?: Record<string, unknown>;
}

export function record(scene: Scene<any, any>, reg: LexiconRegistry, magicInput: unknown, opts: RecordOptions = {}): Trace {
  const dt = opts.dt ?? 1 / 30;
  const every = opts.every ?? 2;
  const maxSeconds = opts.maxSeconds ?? 12;
  const settle = opts.settle ?? 1.5;
  const look = lookOf(scene);
  const caps = scene.adapter.capabilities();
  const metricsBefore = scene.metrics();
  const cast = scene.cast(opts.budget ?? 300, opts.preset, opts.castOverride);
  const rawEvents: PerformerEvent<unknown>[] = [];
  const frames: TraceFrame[] = [];
  let error: string | null = null;
  const performer = new Performer<unknown>({
    registry: reg,
    adapter: scene.adapter,
    limits: { maxDuration: maxSeconds },
    onEvent: (e) => rawEvents.push(e),
  });
  const run = performer.perform(magicInput, cast);
  const m = run.magic;

  const snap = (t: number): void => {
    const coords = look.nodeCoords?.();
    frames.push({
      t,
      view: projectView(run.view(), m, coords),
      draw: look.draw(),
      delivered: Object.fromEntries(run.ledger.delivered),
      net: Object.fromEntries(run.ledger.net),
      dissipated: Object.fromEntries(run.ledger.dissipated),
      held: run.held(),
    });
  };
  let t = 0;
  snap(0);
  let after = 0;
  try {
    for (let k = 1; t < maxSeconds + settle && after < settle; k++) {
      performer.tick(dt);
      scene.step(dt);
      t += dt;
      if (run.done) after += dt;
      if (k % every === 0) snap(t);
    }
  } catch (e) {
    error = String(e);
  }

  const finalCoords = look.nodeCoords?.();
  const nodesMap = allNodes(m);
  const events: TraceEvent[] = rawEvents.map((e) => {
    const pt = locusToPoint(e.locus, finalCoords);
    const info = e.instance !== undefined && e.node !== undefined ? nodesMap[`${e.instance}:${e.node}`] : undefined;
    return {
      t: e.t,
      type: e.type,
      ...(e.instance !== undefined ? { instance: e.instance } : {}),
      ...(e.node !== undefined ? { nodeIdx: e.node } : {}),
      ...(e.role !== undefined ? { role: e.role } : {}),
      ...(e.id !== undefined ? { id: e.id } : {}),
      ...(e.flux !== undefined ? { flux: e.flux } : {}),
      ...(e.detail !== undefined ? { detail: e.detail } : {}),
      ...(e.from !== undefined ? { from: e.from } : {}),
      ...pt,
      ...(info ? { node: info } : {}),
    };
  });

  const castPt = locusToPoint(cast.locus, finalCoords);
  return {
    world: scene.name,
    domain: scene.domain,
    panels: look.panels,
    key: look.key,
    cast: {
      ...(castPt.pos ? { origin: castPt.pos } : {}),
      ...(castPt.forward ? { forward: castPt.forward } : {}),
      ...(castPt.actorId ? { actorId: castPt.actorId } : {}),
      budget: cast.budget,
    },
    groundings: caps.groundings.map((g) => ({ concept: g.concept, fidelity: g.fidelity })),
    aspects: caps.aspects ?? [],
    carriers: typeof scene.adapter.launchCarrier === 'function',
    magic: m,
    nodes: nodesMap,
    frames,
    events,
    metrics: { before: metricsBefore, after: scene.metrics() },
    result: {
      done: run.done,
      cancelled: run.cancelled,
      t: run.t,
      imbalance: run.maxImbalance,
      delivered: run.ledger.totalDelivered,
      dissipated: Object.fromEntries(run.ledger.dissipated),
      adapterErrors: run.stats.adapterErrors,
      limitHits: run.stats.limitHits,
      error,
    },
  };
}
