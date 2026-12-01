/**
 * Records a magic run in a scene as a trace for the viewer: every frame holds what the Performer
 * has in flight (`run.view()`, the same call a game would use to draw magic), what the world looks
 * like, and the ledger so far. Events are annotated with the node they concern.
 */
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import { nodeAt } from '../src/format/magic.ts';
import { childSlot } from '../src/format/spec.ts';
import type { Magic, SpellNode } from '../src/format/types.ts';
import { Performer, type PerformerEvent, type RunView } from '../src/performer/performer.ts';
import type { Vec3 } from '../src/util/vec.ts';
import type { Aim, Scene } from '../worlds/scenes.ts';
import { lookOf, type Drawable, type Panel } from './draw.ts';

export interface NodeInfo {
  role: SpellNode['role'];
  when: string;
  radius?: number;
  coneCos?: number;
  duration?: number;
  /** Channel concepts with signed weights (emit, modify), the sensor (react), or the carrier modifiers with their strengths. */
  concepts?: Array<[string, number]>;
  trigger?: string;
  /** Carriers and reacts: the concept their descendants deliver most of (for colouring a trail). */
  payload?: string;
}

/** The concept a subtree delivers most of, by summed channel weight x share. */
function payloadOf(n: SpellNode, w = 1, acc = new Map<string, number>()): Map<string, number> {
  if (n.role === 'emit' || n.role === 'modify') for (const c of n.channels) acc.set(c.concept, (acc.get(c.concept) ?? 0) + w * c.weight);
  if (n.role === 'carrier' || n.role === 'react') for (const c of n.children) payloadOf(c, w * c.share, acc);
  return acc;
}
const top = (n: SpellNode): string | undefined => [...payloadOf(n)].sort((a, b) => b[1] - a[1])[0]?.[0];

export interface TraceEvent extends PerformerEvent {
  node?: NodeInfo;
}

export interface TraceFrame {
  t: number;
  view: RunView;
  draw: Drawable[];
  delivered: Record<string, number>;
  /** Signed: negative where the amounts were negative (cooling is negative heat). */
  net: Record<string, number>;
  dissipated: Record<string, number>;
  held: number;
}

export interface Trace {
  world: string;
  dims: 2 | 3;
  panels: Panel[];
  key: Array<[string, string]>;
  cast: { origin: Vec3; forward: Vec3; budget: number };
  groundings: Array<{ concept: string; fidelity: string }>;
  carrierModifiers: string[];
  /** Does the world move carriers? Without, carriers dissipate. */
  carriers: boolean;
  magic: Magic;
  /** Per-node presentation info for every spell slot that holds a node, keyed `spell:slot`. */
  nodes: Record<string, NodeInfo>;
  frames: TraceFrame[];
  events: TraceEvent[];
  result: { done: boolean; cancelled: boolean; t: number; imbalance: number; delivered: number; dissipated: Record<string, number>; adapterErrors: number; limitHits: number; error: string | null };
}

export function nodeInfo(n: SpellNode): NodeInfo {
  const base = { role: n.role, when: n.when };
  switch (n.role) {
    case 'emit':
      return { ...base, radius: n.radius, coneCos: n.coneCos, duration: n.duration, concepts: n.channels.map((c) => [c.concept, c.value * c.weight]) };
    case 'modify':
      return { ...base, radius: n.radius, coneCos: n.coneCos, duration: n.duration, concepts: n.channels.map((c) => [c.concept, c.value * c.weight]) };
    case 'react':
      return { ...base, radius: n.radius, coneCos: n.coneCos, duration: n.duration, trigger: n.trigger, concepts: n.sensor ? [[n.sensor, 1]] : [], payload: top(n) };
    case 'carrier':
      return { ...base, radius: n.bodyRadius, duration: n.duration, concepts: n.modifiers.map((c) => [c.concept, c.value]), payload: top(n) };
    default:
      return base;
  }
}

function allNodes(m: Magic): Record<string, NodeInfo> {
  const out: Record<string, NodeInfo> = {};
  const walk = (spell: number, n: SpellNode, slot: number): void => {
    out[`${spell}:${slot}`] = nodeInfo(n);
    if (n.role === 'carrier' || n.role === 'react') n.children.forEach((c, k) => walk(spell, c, childSlot(slot, k)));
  };
  m.spells.forEach((s, i) => s.root && walk(i, s.root, 0));
  return out;
}

export interface RecordOptions {
  budget?: number;
  dt?: number;
  /** Record every n-th tick. */
  every?: number;
  /** Hard stop, seconds. */
  maxSeconds?: number;
  /** World time kept after the magic finishes, so its consequences (falling debris) show. */
  settle?: number;
  aim?: Aim;
}

export function record(scene: Scene, reg: LexiconRegistry, magic: unknown, opts: RecordOptions = {}): Trace {
  const dt = opts.dt ?? 1 / 30;
  const every = opts.every ?? 2;
  const maxSeconds = opts.maxSeconds ?? 12;
  const settle = opts.settle ?? 1.5;
  const look = lookOf(scene);
  const caps = scene.adapter.capabilities();
  const cast = scene.cast(opts.budget ?? 300, opts.aim);
  const events: TraceEvent[] = [];
  const frames: TraceFrame[] = [];
  let error: string | null = null;
  const performer = new Performer({ registry: reg, adapter: scene.adapter, limits: { maxDuration: maxSeconds }, onEvent: (e) => events.push(e) });
  const run = performer.perform(magic, cast);
  const snap = (t: number): void => {
    frames.push({
      t, view: run.view(), draw: look.draw(),
      delivered: Object.fromEntries(run.ledger.delivered), net: Object.fromEntries(run.ledger.net), dissipated: Object.fromEntries(run.ledger.dissipated), held: run.held(),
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
  const m = run.magic;
  for (const e of events) {
    if (e.spell === undefined || e.slot === undefined) continue;
    const n = nodeAt(m, e.spell, e.slot);
    if (n) e.node = nodeInfo(n);
  }
  return {
    world: scene.name, dims: caps.dims, panels: look.panels, key: look.key,
    cast: { origin: cast.origin, forward: cast.forward, budget: cast.budget },
    groundings: caps.groundings.map((g) => ({ concept: g.concept, fidelity: g.fidelity })),
    carrierModifiers: caps.carrierModifiers ?? [], carriers: typeof scene.adapter.launchCarrier === 'function',
    magic: m, nodes: allNodes(m), frames, events,
    result: {
      done: run.done, cancelled: run.cancelled, t: run.t, imbalance: run.maxImbalance, delivered: run.ledger.totalDelivered,
      dissipated: Object.fromEntries(run.ledger.dissipated), adapterErrors: run.stats.adapterErrors, limitHits: run.stats.limitHits, error,
    },
  };
}
