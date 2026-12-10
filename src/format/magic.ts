/**
 * Total projection (`ogmr/0.8` / 0013) of arbitrary input onto a valid Spell (bounded N-node Flow DAG)
 * or Magic (unbounded defs + instances orchestration graph), plus strict authoring validation.
 */
import { canonicalJson } from '../util/hash.ts';
import { clamp, finiteOr } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { expandCall, isMacroCall, MAX_NESTING, type CallEnv } from './macro.ts';
import {
  ASPECTS, CHANNELS, DEFAULT_RANGES, EVENTS, FORMAT, SPELL_DRIVERS, SPELL_LEAVES, SPELL_NODES,
  clampParam, clampRange, isDriverRole, isLeafRole,
  type FlowEvent, type LexiconRangeKey, type Range,
} from './spec.ts';
import type { Channel, FlowEdge, FlowNode, Kind, Link, Magic, MagicInstance, PortNode, ScopeUse, Spell, SpellDef } from './types.ts';

type Obj = Record<string, unknown>;
const isObj = (x: unknown): x is Obj => !!x && typeof x === 'object' && !Array.isArray(x);
const arr = (x: unknown): unknown[] => (Array.isArray(x) ? x : []);

export function capWeights(ws: number[]): number[] {
  const s = ws.reduce((a, b) => a + b, 0);
  return s > 1 + 1e-9 ? ws.map((w) => w / s) : ws;
}

interface Ctx {
  reg: LexiconRegistry | undefined;
  lexicon: string;
  ranges: Record<LexiconRangeKey, Range>;
  visible: ReadonlySet<string> | null;
  macros: ReadonlySet<string> | null;
  nesting: number;
}

function ctxFor(reg: LexiconRegistry | undefined, lexicon: string): Ctx {
  const known = !!reg && reg.has(lexicon);
  const ranges = known ? reg!.rangesOf(lexicon) : DEFAULT_RANGES;
  const visible = known ? new Set(reg!.visible(lexicon)) : reg ? new Set<string>() : null;
  const macros = known ? new Set(reg!.visibleMacros(lexicon)) : null;
  return { reg, lexicon, ranges, visible, macros, nesting: 0 };
}

function conceptOk(ctx: Ctx, ref: unknown, kinds: readonly Kind[]): ref is string {
  if (typeof ref !== 'string' || !ref.includes(':')) return false;
  if (!ctx.reg) return true;
  if (ctx.visible && !ctx.visible.has(ref)) return false;
  const k = ctx.reg.kindOf(ref);
  return k !== undefined && kinds.includes(k);
}

/** Continuously keep at most `k` channels, subtracting the (k+1)-th largest weight. */
export function softCap(channels: Channel[], k: number): Channel[] {
  let kept = channels;
  if (channels.length > k) {
    const cut = channels.map((c) => c.weight).sort((a, b) => b - a)[k]!;
    kept = channels.map((c) => ({ ...c, weight: c.weight - cut })).filter((c) => c.weight > 0);
  }
  const ws = capWeights(kept.map((c) => c.weight));
  return kept.map((c, i) => ({ ...c, weight: ws[i]! }));
}

function projectChannels(ctx: Ctx, input: unknown, kind: 'signal' | 'modulation', cap: number): Channel[] {
  const out: Channel[] = [];
  for (const c of arr(input)) {
    if (!isObj(c) || !conceptOk(ctx, c.concept, [kind])) continue;
    const weight = Math.max(0, finiteOr(c.weight, 0));
    let value: number;
    if (kind === 'signal') {
      const decl = ctx.reg?.flux(c.concept);
      const signed = !ctx.reg || (decl?.kind === 'signal' && decl.signed === true);
      value = finiteOr(c.value, 1) < 0 && signed ? -1 : 1;
    } else {
      value = clampParam('strength', c.value);
    }
    const same = out.find((x) => x.concept === c.concept && (kind === 'modulation' || x.value === value));
    if (same) same.weight += weight;
    else out.push({ concept: c.concept, weight, value });
  }
  return softCap(out, cap);
}

function projectScope(ctx: Ctx, x: unknown): ScopeUse | undefined {
  if (!isObj(x) || !conceptOk(ctx, x.concept, ['scope'])) return undefined;
  const given = isObj(x.args) ? x.args : {};
  const args: Record<string, number> = {};
  if (ctx.reg) {
    for (const [k, r] of ctx.reg.scopeParams(x.concept)) args[k] = clampRange(r, given[k]);
  } else {
    for (const [k, v] of Object.entries(given)) if (typeof v === 'number' && Number.isFinite(v)) args[k] = v;
  }
  return { concept: x.concept, args };
}

function projectSingleNode(ctx: Ctx, x: unknown): FlowNode | null {
  if (!isObj(x)) return null;
  const onset = clampRange(ctx.ranges.onset, x.onset);
  const scope = projectScope(ctx, x.scope);
  switch (x.role) {
    case 'emit':
      return {
        role: 'emit',
        onset,
        duration: clampRange(ctx.ranges.duration, x.duration),
        ...(scope ? { scope } : {}),
        channels: projectChannels(ctx, x.channels, 'signal', CHANNELS),
        aspects: projectChannels(ctx, x.aspects, 'modulation', ASPECTS),
      };
    case 'modulate':
      return {
        role: 'modulate',
        onset,
        duration: clampRange(ctx.ranges.duration, x.duration),
        ...(scope ? { scope } : {}),
        channels: projectChannels(ctx, x.channels, 'modulation', CHANNELS),
      };
    case 'propagate':
      return {
        role: 'propagate',
        onset,
        duration: clampRange(ctx.ranges.duration, x.duration),
        count: clampRange(ctx.ranges.count, x.count),
        perContact: clampParam('perContact', x.perContact),
        ...(scope ? { scope } : {}),
        modifiers: projectChannels(ctx, x.modifiers, 'modulation', ASPECTS),
      };
    case 'gate': {
      const trigger = x.trigger === 'sense' ? 'sense' : 'periodic';
      const sensor = trigger === 'sense' && conceptOk(ctx, x.sensor, ['signal']) ? x.sensor : null;
      const thRange = ctx.reg ? ctx.reg.thresholdRange(ctx.lexicon, sensor) : ctx.ranges.threshold;
      return {
        role: 'gate',
        onset,
        duration: clampRange(ctx.ranges.duration, x.duration),
        trigger,
        sensor,
        polarity: finiteOr(x.polarity, 1) < 0 ? -1 : 1,
        threshold: clampRange(thRange, x.threshold),
        cooldown: clampRange(ctx.ranges.cooldown, x.cooldown),
        perFire: clampParam('perFire', x.perFire),
        ...(scope ? { scope } : {}),
        aspects: projectChannels(ctx, x.aspects, 'modulation', ASPECTS),
      };
    }
    case 'port': {
      const port = finiteOr(x.port, -1);
      return { role: 'port', onset, port: Number.isInteger(port) && port >= 0 ? port : -1 };
    }
    default:
      return null;
  }
}

/** Merge duplicate Spell internal edges, enforce per-`from` total weight <= 1, and sort deterministically. */
export function mergeFlowEdges(edges: readonly FlowEdge[]): FlowEdge[] {
  const byFrom = new Map<number, Map<string, number>>();
  for (const e of edges) {
    if (e.weight <= 0 || !Number.isInteger(e.from) || !Number.isInteger(e.to) || e.from < 0 || e.to <= e.from) continue;
    const m = byFrom.get(e.from) ?? new Map<string, number>();
    const k = `${e.event}:${e.to}`;
    m.set(k, (m.get(k) ?? 0) + e.weight);
    byFrom.set(e.from, m);
  }
  const out: FlowEdge[] = [];
  for (const [from, m] of [...byFrom.entries()].sort((a, b) => a[0] - b[0])) {
    const entries = [...m.entries()]
      .map(([k, w]) => {
        const [ev, toStr] = k.split(':') as [FlowEvent, string];
        return { event: ev, to: Number(toStr), w };
      })
      .sort((a, b) => EVENTS.indexOf(a.event) - EVENTS.indexOf(b.event) || a.to - b.to);
    const ws = capWeights(entries.map((e) => e.w));
    entries.forEach((e, i) => out.push({ from, event: e.event, to: e.to, weight: ws[i]! }));
  }
  return out;
}

/**
 * Expand macro calls inside a raw spell fragment (nodes/entry/edges) up to MAX_NESTING.
 * Each macro call node at index `i` splices its expanded fragment in place, preserving topological order.
 */
function expandSpellMacros(
  ctx: Ctx,
  rawNodes: unknown[],
  rawEntry: unknown[],
  rawEdges: unknown[],
  errors?: string[],
  pathPrefix = '',
): { nodes: unknown[]; entry: number[]; edges: Array<{ from: number; event: FlowEvent; to: number; weight: number }> } {
  let nodes = rawNodes.slice();
  let entry = rawNodes.map((_, i) => Math.max(0, finiteOr(rawEntry[i], 0)));
  let edges: Array<{ from: number; event: FlowEvent; to: number; weight: number }> = [];
  for (const e of rawEdges) {
    if (!isObj(e)) continue;
    const from = finiteOr(e.from, -1);
    const to = finiteOr(e.to, -1);
    const ev = (EVENTS as readonly unknown[]).includes(e.event) ? (e.event as FlowEvent) : 'start';
    const w = Math.max(0, finiteOr(e.weight, 0));
    if (Number.isInteger(from) && Number.isInteger(to) && from >= 0 && to < nodes.length && from < to) {
      edges.push({ from, event: ev, to, weight: w });
    }
  }

  for (let pass = 0; pass < MAX_NESTING; pass++) {
    const callIdx = nodes.findIndex((n) => isMacroCall(n));
    if (callIdx < 0) break;
    const callObj = nodes[callIdx] as Obj;
    const at = pathPrefix ? `${pathPrefix}.nodes[${callIdx}]` : `nodes[${callIdx}]`;
    const expanded =
      ctx.reg && ctx.macros
        ? expandCall(callObj, { reg: ctx.reg, concepts: ctx.visible ?? new Set(), macros: ctx.macros }, errors, at)
        : null;
    if (!expanded || !expanded.nodes.length) {
      // Drop the macro node and reindex remaining nodes
      const mapIdx = (k: number): number => (k < callIdx ? k : k - 1);
      nodes.splice(callIdx, 1);
      entry.splice(callIdx, 1);
      edges = edges
        .filter((e) => e.from !== callIdx && e.to !== callIdx)
        .map((e) => ({ ...e, from: mapIdx(e.from), to: mapIdx(e.to) }));
      continue;
    }
    const subLen = expanded.nodes.length;
    const shift = subLen - 1;
    const mapIdx = (k: number): number => (k < callIdx ? k : k + shift);
    const subEntry = capWeights(expanded.entry.map((w) => Math.max(0, finiteOr(w, 0))));
    const oldEntry = entry[callIdx]!;

    const newNodes = [...nodes.slice(0, callIdx), ...expanded.nodes, ...nodes.slice(callIdx + 1)];
    const newEntry = [...entry.slice(0, callIdx), ...subEntry.map((w) => oldEntry * w), ...entry.slice(callIdx + 1)];
    const newEdges: Array<{ from: number; event: FlowEvent; to: number; weight: number }> = [];
    for (const e of edges) {
      if (e.from === callIdx) continue; // macro calls have no declared outgoing edges
      if (e.to === callIdx) {
        subEntry.forEach((sw, k) => {
          if (sw > 0) newEdges.push({ from: mapIdx(e.from), event: e.event, to: callIdx + k, weight: e.weight * sw });
        });
      } else {
        newEdges.push({ from: mapIdx(e.from), event: e.event, to: mapIdx(e.to), weight: e.weight });
      }
    }
    for (const se of expanded.edges) {
      if (!isObj(se)) continue;
      const sf = finiteOr(se.from, -1);
      const st = finiteOr(se.to, -1);
      const sev = (EVENTS as readonly unknown[]).includes(se.event) ? (se.event as FlowEvent) : 'start';
      const sw = Math.max(0, finiteOr(se.weight, 0));
      if (Number.isInteger(sf) && Number.isInteger(st) && sf >= 0 && st < subLen && sf < st && sw > 0) {
        newEdges.push({ from: callIdx + sf, event: sev, to: callIdx + st, weight: sw });
      }
    }
    nodes = newNodes;
    entry = newEntry;
    edges = newEdges;
  }
  return { nodes, entry, edges };
}

/** Project one Spell (bounded <= SPELL_NODES Flow DAG). Ports receive distinct ids >= 0. */
export function projectSpell(input: unknown, reg: LexiconRegistry | undefined, lexicon: string): Spell {
  const ctx = ctxFor(reg, lexicon);
  const o = isObj(input) ? input : {};
  const rawNodes = arr(o.nodes);
  const rawEntry = arr(o.entry);
  const rawEdges = arr(o.edges);
  const expanded = expandSpellMacros(ctx, rawNodes, rawEntry, rawEdges);

  // Project nodes, enforce single-stage atomic Spell limits (<= SPELL_DRIVERS=1 driver, <= SPELL_LEAVES=4 leaves).
  const keptNodes: FlowNode[] = [];
  const keptEntry: number[] = [];
  const idxMap = new Map<number, number>();
  let driverCount = 0;
  let leafCount = 0;
  for (let i = 0; i < expanded.nodes.length && keptNodes.length < SPELL_NODES; i++) {
    const n = projectSingleNode(ctx, expanded.nodes[i]);
    if (!n) continue;
    if (isDriverRole(n.role)) {
      if (driverCount >= SPELL_DRIVERS) continue;
      driverCount++;
    } else {
      if (leafCount >= SPELL_LEAVES) continue;
      leafCount++;
    }
    idxMap.set(i, keptNodes.length);
    keptNodes.push(n);
    keptEntry.push(expanded.entry[i] ?? 0);
  }

  // Assign distinct port numbers >= 0 in node order.
  const ports = keptNodes.filter((n): n is PortNode => n.role === 'port');
  const used = new Set<number>();
  const fresh: PortNode[] = [];
  for (const p of ports) {
    if (p.port >= 0 && !used.has(p.port)) used.add(p.port);
    else fresh.push(p);
  }
  let nextPort = 0;
  for (const p of fresh) {
    while (used.has(nextPort)) nextPort++;
    p.port = nextPort;
    used.add(nextPort);
  }

  // Remap edges: single-stage invariant — edges ONLY go from the single driver (`propagate` or `gate`)
  // to a leaf (`emit` | `modulate` | `port`) with `from < to`. Multi-stage chaining lives in Magic.
  const remapped: FlowEdge[] = [];
  for (const e of expanded.edges) {
    const nf = idxMap.get(e.from);
    const nt = idxMap.get(e.to);
    if (nf === undefined || nt === undefined || nf >= nt) continue;
    const src = keptNodes[nf]!;
    const dst = keptNodes[nt]!;
    if (!isLeafRole(dst.role)) continue;
    if (src.role === 'propagate') remapped.push({ from: nf, event: e.event, to: nt, weight: e.weight });
    else if (src.role === 'gate') remapped.push({ from: nf, event: 'start', to: nt, weight: e.weight });
  }

  return {
    nodes: keptNodes,
    entry: capWeights(keptEntry),
    edges: mergeFlowEdges(remapped),
  };
}

/** Open port nodes of a Spell, in node order. */
export function portsOf(s: Spell): PortNode[] {
  return s.nodes.filter((n): n is PortNode => n.role === 'port');
}

export interface LexiconView {
  lexicon: string;
  defs: readonly object[];
}

export const defLexicon = (m: LexiconView, i: number): string => {
  const own = (m.defs[i] as { lexicon?: unknown } | undefined)?.lexicon;
  return typeof own === 'string' ? own : m.lexicon;
};

export function usedLexicons(m: LexiconView, reg: LexiconRegistry): string[] {
  const out = new Set<string>();
  const ids = new Set([m.lexicon, ...m.defs.map((_, i) => defLexicon(m, i))]);
  for (const id of ids) {
    const line = reg.lineage(id);
    for (const l of line.length ? line : [id]) out.add(l);
  }
  return [...out].sort();
}

const lexiconOfInput = (s: unknown, fallback: string): string => (isObj(s) && typeof s.lexicon === 'string' ? s.lexicon : fallback);

/** Merge Magic links sharing `(from.instance, from.port, to)`, cap each port's outgoing weights at 1, and sort. */
export function mergeLinks(links: readonly Link[]): Link[] {
  const byPort = new Map<string, Map<number, number>>();
  for (const l of links) {
    const k = `${l.from.instance}:${l.from.port}`;
    const m = byPort.get(k) ?? new Map<number, number>();
    m.set(l.to, (m.get(l.to) ?? 0) + l.weight);
    byPort.set(k, m);
  }
  const out: Link[] = [];
  for (const [k, m] of byPort) {
    const [instance, port] = k.split(':').map(Number) as [number, number];
    const tos = [...m.keys()].sort((a, b) => a - b);
    const ws = capWeights(tos.map((t) => m.get(t)!));
    tos.forEach((to, i) => out.push({ from: { instance, port }, to, weight: ws[i]! }));
  }
  return out.sort((a, b) => a.from.instance - b.from.instance || a.from.port - b.from.port || a.to - b.to);
}

/** Total projection of arbitrary input onto a structurally valid Magic (`defs` + `instances` + `links`). */
export function projectMagic(input: unknown, reg?: LexiconRegistry): Magic {
  const o = isObj(input) ? input : {};
  const lexicon = typeof o.lexicon === 'string' ? o.lexicon : '';
  const defs: SpellDef[] = arr(o.defs).map((d) => {
    const lex = lexiconOfInput(d, lexicon);
    const sp = projectSpell(d, reg, lex);
    return lex !== lexicon ? { lexicon: lex, ...sp } : sp;
  });
  const defCount = defs.length;
  const defRanges = defs.map((_, i) => ctxFor(reg, defLexicon({ lexicon, defs }, i)).ranges);
  const defPorts = defs.map((d) => new Set(portsOf(d).map((p) => p.port)));

  const rawInst = arr(o.instances);
  const instances: MagicInstance[] = [];
  const instMap = new Map<number, number>();
  const rawEntry = arr(o.entry);
  const entryRaw: number[] = [];

  for (let i = 0; i < rawInst.length; i++) {
    const item = rawInst[i];
    if (!isObj(item)) continue;
    const spIdx = finiteOr(item.spell, -1);
    if (!Number.isInteger(spIdx) || spIdx < 0 || spIdx >= defCount) continue;
    instMap.set(i, instances.length);
    instances.push({
      spell: spIdx,
      join: item.join === 'all' ? 'all' : 'each',
      window: clampRange(defRanges[spIdx]!.window, item.window),
    });
    entryRaw.push(Math.max(0, finiteOr(rawEntry[i], 0)));
  }

  const instCount = instances.length;
  const rawLinks: Link[] = [];
  for (const l of arr(o.links)) {
    if (!isObj(l) || !isObj(l.from)) continue;
    const fi = instMap.get(finiteOr(l.from.instance, -1));
    const ti = instMap.get(finiteOr(l.to, -1));
    const pk = finiteOr(l.from.port, -1);
    if (fi === undefined || ti === undefined || ti <= fi || ti >= instCount) continue;
    if (!Number.isInteger(pk) || !defPorts[instances[fi]!.spell]!.has(pk)) continue;
    rawLinks.push({ from: { instance: fi, port: pk }, to: ti, weight: Math.max(0, finiteOr(l.weight, 0)) });
  }

  const pins: Record<string, string> = {};
  if (isObj(o.pins)) for (const [k, v] of Object.entries(o.pins)) if (typeof v === 'string') pins[k] = v;
  return {
    format: FORMAT,
    lexicon,
    ...(Object.keys(pins).length ? { pins } : {}),
    defs,
    instances,
    entry: capWeights(entryRaw),
    links: mergeLinks(rawLinks),
  };
}

function firstDifference(a: unknown, b: unknown, path = '$'): string | null {
  if (canonicalJson(a) === canonicalJson(b)) return null;
  if (isObj(a) && isObj(b)) {
    for (const k of new Set([...Object.keys(a), ...Object.keys(b)])) {
      const d = firstDifference(a[k], b[k], `${path}.${k}`);
      if (d) return d;
    }
  } else if (Array.isArray(a) && Array.isArray(b) && a.length === b.length) {
    for (let i = 0; i < a.length; i++) {
      const d = firstDifference(a[i], b[i], `${path}[${i}]`);
      if (d) return d;
    }
  }
  return `${path} (${JSON.stringify(a) ?? 'missing'} would become ${JSON.stringify(b) ?? 'missing'})`;
}

/** Check macro defaults at lexicon registration time. */
export function checkMacroDefaults(reg: LexiconRegistry, lexId: string): string[] {
  const errs: string[] = [];
  const ctx = ctxFor(reg, lexId);
  for (const m of reg.get(lexId)?.macros ?? []) {
    const at = `macro '${m.name}'`;
    const ex = expandSpellMacros(ctx, [{ role: 'macro', macro: `${lexId}:${m.name}` }], [1], [], errs, at);
    if (ex.nodes.length > SPELL_NODES) errs.push(`${at}: expands to ${ex.nodes.length} nodes (max ${SPELL_NODES})`);
    const rawSpell = { nodes: ex.nodes, entry: ex.entry, edges: ex.edges };
    const proj = projectSpell(rawSpell, reg, lexId);
    const diff = firstDifference(rawSpell, proj);
    if (diff) errs.push(`${at}: with default arguments the body is not in projected form at ${diff}`);
  }
  return errs;
}

/** Strict authoring validation for a Magic. Anything `projectMagic` would silently change is reported. */
export function validateMagic(m: unknown, reg: LexiconRegistry): string[] {
  const errs: string[] = [];
  if (!isObj(m)) return ['magic must be an object'];
  if (m.format !== FORMAT) errs.push(`format must be '${FORMAT}'`);
  if (typeof m.lexicon !== 'string' || !reg.has(m.lexicon)) errs.push(`lexicon '${String(m.lexicon)}' is not registered`);
  if (m.pins !== undefined && !isObj(m.pins)) errs.push('pins must be an object');
  const pinned = isObj(m.pins) ? m.pins : {};
  for (const [id, h] of Object.entries(pinned)) if (reg.hash(id) !== h) errs.push(`pin mismatch for lexicon '${id}'`);

  const magicLex = typeof m.lexicon === 'string' ? m.lexicon : '';
  const defs = arr(m.defs);
  if (!Array.isArray(m.defs)) errs.push('defs must be an array');
  if (!Array.isArray(m.instances)) errs.push('instances must be an array');
  if (!Array.isArray(m.links)) errs.push('links must be an array');

  if (Array.isArray(m.defs)) {
    const used = usedLexicons(
      { lexicon: magicLex, defs: defs.map((d) => (isObj(d) && typeof d.lexicon === 'string' ? { lexicon: d.lexicon } : {})) },
      reg,
    );
    for (const id of used) if (reg.has(id) && !(id in pinned)) errs.push(`lexicon '${id}' is used but not pinned`);
    for (const id of Object.keys(pinned)) if (!used.includes(id)) errs.push(`pin for lexicon '${id}', which the magic does not use`);
  }

  const instances = arr(m.instances);
  if (arr(m.entry).length !== instances.length) errs.push('entry must have one weight per instance');

  arr(m.links).forEach((l, k) => {
    if (!isObj(l) || !isObj(l.from)) return errs.push(`links[${k}]: must be {from: {instance, port}, to, weight}`);
    if (!(finiteOr(l.to, -1) > finiteOr(l.from.instance, Infinity))) errs.push(`links[${k}]: must point to a later instance`);
  });

  // Expand macros & check concepts/bounds inside every def.
  const expandedDefs = defs.map((d, i) => {
    if (!isObj(d)) {
      errs.push(`defs[${i}]: must be an object`);
      return d;
    }
    const lex = lexiconOfInput(d, magicLex);
    if (d.lexicon !== undefined && (typeof d.lexicon !== 'string' || !reg.has(d.lexicon))) {
      errs.push(`defs[${i}]: lexicon '${String(d.lexicon)}' is not registered`);
    }
    const ctx = ctxFor(reg, lex);
    const rawNodes = arr(d.nodes);
    const ex = expandSpellMacros(ctx, rawNodes, arr(d.entry), arr(d.edges), errs, `defs[${i}]`);
    if (ex.nodes.length > SPELL_NODES) errs.push(`defs[${i}]: ${ex.nodes.length} nodes exceed limit ${SPELL_NODES}`);
    const drivers = ex.nodes.filter((n) => isObj(n) && isDriverRole(n.role)).length;
    const leaves = ex.nodes.filter((n) => isObj(n) && isLeafRole(n.role)).length;
    if (drivers > SPELL_DRIVERS) {
      errs.push(`defs[${i}]: ${drivers} control driver nodes (propagate/gate) exceed single-stage Spell limit ${SPELL_DRIVERS}; chain stages in Magic`);
    }
    if (leaves > SPELL_LEAVES) {
      errs.push(`defs[${i}]: ${leaves} leaf nodes (emit/modulate/port) exceed limit ${SPELL_LEAVES}`);
    }
    for (const [ei, e] of ex.edges.entries()) {
      const src = ex.nodes[e.from];
      const dst = ex.nodes[e.to];
      if (isObj(src) && isObj(dst) && (!isDriverRole(src.role) || !isLeafRole(dst.role))) {
        errs.push(`defs[${i}].edges[${ei}]: single-stage Spell edges must go from the driver (propagate/gate) to a leaf (emit/modulate/port)`);
      }
    }
    const visible = ctx.visible ?? new Set<string>();
    ex.nodes.forEach((n, ni) => {
      if (!isObj(n)) return errs.push(`defs[${i}].nodes[${ni}]: must be an object`);
      const where = `defs[${i}].nodes[${ni}]`;
      if (isObj(n.scope) && typeof n.scope.concept === 'string' && !visible.has(n.scope.concept))
        errs.push(`${where}: scope '${n.scope.concept}' is not visible from '${lex}'`);
      for (const c of [...arr(n.channels), ...arr(n.aspects), ...arr(n.modifiers)]) {
        if (isObj(c) && typeof c.concept === 'string' && !visible.has(c.concept))
          errs.push(`${where}: concept '${c.concept}' is not visible from '${lex}'`);
      }
      if (n.role === 'gate' && n.sensor !== null && n.sensor !== undefined && (typeof n.sensor !== 'string' || !visible.has(n.sensor)))
        errs.push(`${where}: sensor '${String(n.sensor)}' is not visible from '${lex}'`);
    });
    const projDef = projectSpell({ nodes: ex.nodes, entry: ex.entry, edges: ex.edges }, reg, lex);
    // Keep original non-macro shape when no macros were present so clamping errors still surface!
    const hadMacros = rawNodes.some((n) => isMacroCall(n));
    return hadMacros ? (lex !== magicLex ? { lexicon: lex, ...projDef } : projDef) : d;
  });

  const x: Obj = { ...m, defs: expandedDefs };
  const diff = errs.length ? null : firstDifference(x, projectMagic(x, reg));
  if (diff) errs.push(`magic is not in projected form at ${diff}`);
  return errs;
}
