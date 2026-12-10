/**
 * Small authoring helpers for `ogmr/0.8` (0013 — bounded Flow DAG Spells and defs/instances Magics).
 * Output still goes through projection.
 */
import { FORMAT, type FlowEvent } from './spec.ts';
import type {
  Binding, Channel, ConceptRef, EmitNode, FlowEdge, FlowNode, GateNode, Link, MacroCall, Magic,
  MagicInstance, ModulateNode, PortNode, PropagateNode, ScopeUse, Spell, SpellDef,
} from './types.ts';

type Opt<T, K extends keyof T> = Partial<Omit<T, 'role'>> & Pick<T, K>;

export const ch = (concept: ConceptRef, weight: number, value = 1): Channel => ({ concept, weight, value });
export const scope = (concept: ConceptRef, args: Record<string, number> = {}): ScopeUse => ({ concept, args });

export const emit = (o: Opt<EmitNode, 'channels'>): EmitNode => ({
  role: 'emit',
  onset: 0,
  duration: 0,
  aspects: [],
  ...o,
});

export const modulate = (o: Opt<ModulateNode, 'channels'>): ModulateNode => ({
  role: 'modulate',
  onset: 0,
  duration: 1,
  ...o,
});

export const propagate = (o: Partial<Omit<PropagateNode, 'role'>> = {}): PropagateNode => ({
  role: 'propagate',
  onset: 0,
  duration: 1,
  count: 1,
  perContact: 1,
  modifiers: [],
  ...o,
});

export const gate = (o: Partial<Omit<GateNode, 'role'>> = {}): GateNode => ({
  role: 'gate',
  onset: 0,
  duration: 1,
  trigger: 'periodic',
  sensor: null,
  polarity: 1,
  threshold: 1,
  cooldown: 1,
  perFire: 1,
  aspects: [],
  ...o,
});

export const port = (portIndex = 0, onset = 0): PortNode => ({ role: 'port', onset, port: portIndex });

export const edge = (from: number, event: FlowEvent, to: number, weight = 1): FlowEdge => ({ from, event, to, weight });

/** Build a bounded Spell from nodes, edges, and optional entry weights (defaults to `[1, 0, ...]`). */
export const spell = (nodes: FlowNode[], edges: FlowEdge[] = [], entry?: number[]): Spell => ({
  nodes,
  entry: entry ?? nodes.map((_, i) => (i === 0 ? 1 : 0)),
  edges,
});

/** Convenience: build a single-node Spell. */
export const leafSpell = (node: FlowNode): Spell => ({ nodes: [node], entry: [1], edges: [] });

export const inst = (spellIdx: number, join: 'each' | 'all' = 'each', window = 1): MagicInstance => ({ spell: spellIdx, join, window });
export const link = (instance: number, portIdx: number, to: number, weight = 1): Link => ({ from: { instance, port: portIdx }, to, weight });

/** Build a Magic from shared `defs`, `instances` (default 1:1 with `defs`), `entry` (default `[1, 0, ...]`), and `links`. */
export const magic = (
  lexicon: string,
  defs: SpellDef[],
  opts: { instances?: MagicInstance[]; entry?: number[]; links?: Link[] } = {},
): Magic => {
  const instances = opts.instances ?? defs.map((_, i) => inst(i));
  const entry = opts.entry ?? instances.map((_, i) => (i === 0 ? 1 : 0));
  return { format: FORMAT, lexicon, defs, instances, entry, links: opts.links ?? [] };
};

export const call = (macroRef: string, args: MacroCall['args'] = {}, onset?: number | Binding): MacroCall => ({
  role: 'macro',
  macro: macroRef,
  args,
  ...(onset !== undefined ? { onset } : {}),
});

export const param = (name: string, scale = 1, offset = 0): Binding =>
  scale === 1 && offset === 0 ? { param: name } : { param: name, scale, offset };
