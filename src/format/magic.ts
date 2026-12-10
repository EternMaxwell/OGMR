/**
 * Total projection (`ogmr/0.8` / 0013) of arbitrary input onto a valid Spell (bounded N-node Flow DAG)
 * or Magic (unbounded defs + instances orchestration graph), plus strict authoring validation.
 */
import { clamp, finiteOr, r12 } from '../util/math.ts';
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

export function capWeights(ws: readonly number[]): number[] {
  let s = 0;
  for (let i = 0; i < ws.length; i++) s += ws[i]!;
  return s > 1 + 1e-9 ? ws.map((w) => w / s) : ws.slice();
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
    if (same) {
      const total = same.weight + weight;
      if (kind === 'modulation') {
        same.value = total > 0 ? (same.value * same.weight + value * weight) / total : (same.value + value) / 2;
      }
      same.weight = total;
    } else {
      out.push({ concept: c.concept, weight, value });
    }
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
    if (!nodes.some((n) => isMacroCall(n))) break;
    const newNodes: unknown[] = [];
    const newEntry: number[] = [];
    const spans: Array<{ start: number; len: number; entry: number[] } | null> = [];
    const addedEdges: Array<{ from: number; event: FlowEvent; to: number; weight: number }> = [];

    for (let idx = 0; idx < nodes.length; idx++) {
      const node = nodes[idx];
      if (!isMacroCall(node)) {
        const start = newNodes.length;
        newNodes.push(node);
        newEntry.push(entry[idx]!);
        spans.push({ start, len: 1, entry: [1] });
        continue;
      }
      const at = pathPrefix ? `${pathPrefix}.nodes[${idx}]` : `nodes[${idx}]`;
      const expanded =
        ctx.reg && ctx.macros
          ? expandCall(node as unknown as Obj, { reg: ctx.reg, concepts: ctx.visible ?? new Set(), macros: ctx.macros }, errors, at)
          : null;
      if (!expanded || !expanded.nodes.length) {
        spans.push(null);
        continue;
      }
      const start = newNodes.length;
      const subLen = expanded.nodes.length;
      const subEntry = capWeights(expanded.entry.map((w) => Math.max(0, finiteOr(w, 0))));
      const oldEntry = entry[idx]!;
      for (let k = 0; k < subLen; k++) {
        newNodes.push(expanded.nodes[k]);
        newEntry.push(oldEntry * subEntry[k]!);
      }
      spans.push({ start, len: subLen, entry: subEntry });
      for (const se of expanded.edges) {
        if (!isObj(se)) continue;
        const sf = finiteOr(se.from, -1);
        const st = finiteOr(se.to, -1);
        const sev = (EVENTS as readonly unknown[]).includes(se.event) ? (se.event as FlowEvent) : 'start';
        const sw = Math.max(0, finiteOr(se.weight, 0));
        if (Number.isInteger(sf) && Number.isInteger(st) && sf >= 0 && st < subLen && sf < st && sw > 0) {
          addedEdges.push({ from: start + sf, event: sev, to: start + st, weight: sw });
        }
      }
    }

    const remappedEdges: Array<{ from: number; event: FlowEvent; to: number; weight: number }> = [];
    for (const e of edges) {
      const fs = spans[e.from];
      const ts = spans[e.to];
      if (!fs || !ts) continue;
      let srcIdx: number | null = null;
      if (!isMacroCall(nodes[e.from])) {
        srcIdx = fs.start;
      } else if (fs.len === 1) {
        const expandedSrc = newNodes[fs.start];
        if (isObj(expandedSrc) && (isDriverRole(expandedSrc.role) || isMacroCall(expandedSrc))) srcIdx = fs.start;
      }
      if (srcIdx === null) continue;
      if (!isMacroCall(nodes[e.to])) {
        remappedEdges.push({ from: srcIdx, event: e.event, to: ts.start, weight: e.weight });
      } else {
        ts.entry.forEach((sw, k) => {
          if (sw > 0) remappedEdges.push({ from: srcIdx!, event: e.event, to: ts.start + k, weight: e.weight * sw });
        });
      }
    }

    nodes = newNodes;
    entry = newEntry;
    edges = [...remappedEdges, ...addedEdges];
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
    if (l.weight <= 0) continue;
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
  const defRanges = defs.map((_, i) => {
    const l = defLexicon({ lexicon, defs }, i);
    return reg && reg.has(l) ? reg.rangesOf(l) : DEFAULT_RANGES;
  });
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
  if (Object.is(a, b)) return null;
  if (typeof a === 'number' && typeof b === 'number') {
    return r12(a) === r12(b) ? null : `${path} (${JSON.stringify(a)} would become ${JSON.stringify(b)})`;
  }
  if (Array.isArray(a) && Array.isArray(b)) {
    if (a.length !== b.length) return `${path} (${JSON.stringify(a)} would become ${JSON.stringify(b)})`;
    for (let i = 0; i < a.length; i++) {
      const d = firstDifference(a[i], b[i], `${path}[${i}]`);
      if (d) return d;
    }
    return null;
  }
  if (isObj(a) && isObj(b)) {
    const keys = [...new Set([...Object.keys(a), ...Object.keys(b)])].sort();
    for (const k of keys) {
      const hasA = Object.hasOwn(a, k) && a[k] !== undefined;
      const hasB = Object.hasOwn(b, k) && b[k] !== undefined;
      if (!hasA && !hasB) continue;
      if (!hasA || !hasB) {
        return `${path}.${k} (${hasA ? JSON.stringify(a[k]) : 'missing'} would become ${hasB ? JSON.stringify(b[k]) : 'missing'})`;
      }
      const d = firstDifference(a[k], b[k], `${path}.${k}`);
      if (d) return d;
    }
    return null;
  }
  return `${path} (${JSON.stringify(a) ?? 'missing'} would become ${JSON.stringify(b) ?? 'missing'})`;
}

/** Check macro defaults at lexicon registration time (including Route 2 single-stage limits). */
export function checkMacroDefaults(reg: LexiconRegistry, lexId: string): string[] {
  const errs: string[] = [];
  const ctx = ctxFor(reg, lexId);
  for (const m of reg.get(lexId)?.macros ?? []) {
    const at = `macro '${m.name}'`;
    const ex = expandSpellMacros(ctx, [{ role: 'macro', macro: `${lexId}:${m.name}` }], [1], [], errs, at);
    if (ex.nodes.some((n) => isMacroCall(n))) errs.push(`${at}: exceeds maximum macro nesting depth ${MAX_NESTING}`);
    if (ex.nodes.length > SPELL_NODES) errs.push(`${at}: expands to ${ex.nodes.length} nodes (max ${SPELL_NODES})`);
    const drivers = ex.nodes.filter((n) => isObj(n) && isDriverRole(n.role)).length;
    const leaves = ex.nodes.filter((n) => isObj(n) && isLeafRole(n.role)).length;
    if (drivers > SPELL_DRIVERS) errs.push(`${at}: expands to ${drivers} drivers (max ${SPELL_DRIVERS})`);
    if (leaves > SPELL_LEAVES) errs.push(`${at}: expands to ${leaves} leaves (max ${SPELL_LEAVES})`);
    for (const [ei, e] of ex.edges.entries()) {
      const src = ex.nodes[e.from];
      const dst = ex.nodes[e.to];
      if (isObj(src) && isObj(dst) && (!isDriverRole(src.role) || !isLeafRole(dst.role))) {
        errs.push(`${at}.edges[${ei}]: single-stage Spell edges must go from a driver to a leaf`);
      }
    }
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
    const rawEntry = arr(d.entry);
    const rawEdges = arr(d.edges);
    const hadMacros = rawNodes.some((n) => isMacroCall(n));
    if (hadMacros) {
      if (!Array.isArray(d.entry) || rawEntry.length !== rawNodes.length) {
        errs.push(`defs[${i}].entry: must have one weight per node`);
      }
      if (!Array.isArray(d.edges)) {
        errs.push(`defs[${i}].edges: must be an array`);
      } else {
        rawEdges.forEach((e, ei) => {
          const w = `defs[${i}].edges[${ei}]`;
          if (!isObj(e)) return errs.push(`${w}: must be {from, event, to, weight}`);
          const ef = finiteOr(e.from, -1);
          const et = finiteOr(e.to, -1);
          if (!Number.isInteger(ef) || !Number.isInteger(et) || ef < 0 || et >= rawNodes.length || ef >= et) {
            errs.push(`${w}: edges must satisfy 0 <= from < to < ${rawNodes.length}`);
          }
          if (!(EVENTS as readonly unknown[]).includes(e.event)) errs.push(`${w}.event: must be one of ${EVENTS.join(', ')}`);
          const ew = finiteOr(e.weight, -1);
          if (!(ew > 0)) errs.push(`${w}.weight: must be > 0`);
        });
      }
    }
    const ex = expandSpellMacros(ctx, rawNodes, rawEntry, rawEdges, errs, `defs[${i}]`);
    if (ex.nodes.some((n) => isMacroCall(n))) errs.push(`defs[${i}]: exceeds maximum macro nesting depth ${MAX_NESTING}`);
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
    // Return expanded UNPROJECTED def when macros were present so sibling clamping/onset/edge errors still surface!
    if (!hadMacros) return d;
    const sortedEdges = [...ex.edges].sort((a, b) => a.from - b.from || EVENTS.indexOf(a.event) - EVENTS.indexOf(b.event) || a.to - b.to);
    const expandedDef = { nodes: ex.nodes, entry: ex.entry, edges: sortedEdges };
    return lex !== magicLex ? { lexicon: lex, ...expandedDef } : expandedDef;
  });

  const x: Obj = { ...m, defs: expandedDefs };
  const diff = errs.length ? null : firstDifference(x, projectMagic(x, reg));
  if (diff) errs.push(`magic is not in projected form at ${diff}`);
  return errs;
}
