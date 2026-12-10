/**
 * Canonicaliser (`ogmr/0.8` / 0013):
 * - For a Spell (bounded <= SPELL_NODES Flow DAG): prune dead/unreachable nodes, sort channels,
 *   compute depth-aware structural colours, order nodes topologically (BFS-depth aligned for tensor
 *   codecs, invariant under internal renumbering), number ports 0, 1, ... in node order.
 * - For a Magic (unbounded defs + instances graph): two-pass linear pruning across instances and
 *   internal spell graphs, near-linear WL colour refinement over instances & wired ports,
 *   topological ordering by colour, tie-breaking identical ports by external wiring, and automatic
 *   deduplication of `Magic.defs`.
 */
import { canonicalJson, contentHash } from '../util/hash.ts';
import { MinHeap } from '../util/heap.ts';
import { r12 } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { capWeights, defLexicon, mergeFlowEdges, mergeLinks, portsOf, projectMagic, projectSpell, usedLexicons } from './magic.ts';
import { EVENTS, INSTANT, PRUNE_EPS, ROLES, isDriverRole } from './spec.ts';
import type { Channel, FlowEdge, FlowNode, Link, Magic, MagicInstance, Spell, SpellDef } from './types.ts';

const byConcept = (cs: readonly Channel[]): Channel[] =>
  [...cs].sort((a, b) => (a.concept < b.concept ? -1 : a.concept > b.concept ? 1 : a.value - b.value));

function roundDeep<T>(x: T): T {
  if (typeof x === 'number') return r12(x) as T;
  if (Array.isArray(x)) return x.map(roundDeep) as T;
  if (x && typeof x === 'object') {
    const o: Record<string, unknown> = {};
    for (const [k, v] of Object.entries(x)) o[k] = roundDeep(v);
    return o as T;
  }
  return x;
}

/** Strip `port` numbers so port labels never influence structural identity. */
function stripPorts(v: unknown): unknown {
  if (Array.isArray(v)) return v.map(stripPorts);
  if (v && typeof v === 'object') {
    const o: Record<string, unknown> = {};
    for (const [k, x] of Object.entries(v)) if (k !== 'port') o[k] = stripPorts(x);
    return o;
  }
  return v;
}
const portlessJson = (v: unknown): string => canonicalJson(stripPorts(v));

function cmpSeq(a: readonly number[], b: readonly number[]): number {
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) if (a[i] !== b[i]) return a[i]! - b[i]!;
  return a.length - b.length;
}

function denseRanks<K>(keys: readonly K[], cmp: (a: K, b: K) => number): number[] {
  const idx = keys.map((_, i) => i).sort((i, j) => cmp(keys[i]!, keys[j]!));
  const rank = new Array<number>(keys.length);
  let r = -1;
  idx.forEach((i, k) => {
    if (k === 0 || cmp(keys[idx[k - 1]!]!, keys[i]!) !== 0) r++;
    rank[i] = r;
  });
  return rank;
}

function classCount(rank: readonly number[]): number {
  let m = -1;
  for (const r of rank) if (r > m) m = r;
  return m + 1;
}

function edgeSeq(tuples: number[][]): number[] {
  tuples.sort(cmpSeq);
  const out = [tuples.length];
  for (const t of tuples) {
    out.push(t.length);
    for (const x of t) out.push(x);
  }
  return out;
}

function layeredRanks(level: readonly number[], sig: (i: number, rank: readonly number[]) => number[]): number[] {
  const rank = new Array<number>(level.length).fill(-1);
  const byLevel = new Map<number, number[]>();
  level.forEach((h, i) => {
    const ids = byLevel.get(h);
    if (ids) ids.push(i);
    else byLevel.set(h, [i]);
  });
  let base = 0;
  for (const h of [...byLevel.keys()].sort((a, b) => a - b)) {
    const ids = byLevel.get(h)!;
    const sigs = ids.map((i) => sig(i, rank));
    const r = denseRanks(sigs, cmpSeq);
    ids.forEach((i, k) => (rank[i] = base + r[k]!));
    base += classCount(r);
  }
  return rank;
}

// ---- Spell canonicalisation (bounded <= SPELL_NODES Flow DAG) ------------------------------

function cleanNode(n: FlowNode, hasOut: boolean, livePort: (port: number) => boolean): FlowNode | null {
  switch (n.role) {
    case 'emit': {
      const channels = byConcept(n.channels.filter((c) => c.weight >= PRUNE_EPS));
      const aspects = byConcept(n.aspects.filter((c) => c.weight >= PRUNE_EPS && Math.abs(c.value) >= PRUNE_EPS));
      return channels.length ? { ...n, channels, aspects } : null;
    }
    case 'modulate': {
      const channels = byConcept(n.channels.filter((c) => c.weight >= PRUNE_EPS && Math.abs(c.value) >= PRUNE_EPS));
      return channels.length && n.duration >= INSTANT ? { ...n, channels } : null;
    }
    case 'propagate': {
      const modifiers = byConcept(n.modifiers.filter((c) => c.weight >= PRUNE_EPS && Math.abs(c.value) >= PRUNE_EPS));
      return hasOut ? { ...n, modifiers } : null;
    }
    case 'gate': {
      if (n.trigger === 'sense' && n.sensor === null) return null;
      const aspects = byConcept(n.aspects.filter((c) => c.weight >= PRUNE_EPS && Math.abs(c.value) >= PRUNE_EPS));
      return hasOut ? { ...n, aspects } : null;
    }
    case 'port':
      return livePort(n.port) ? { ...n } : null;
  }
}

interface SpellCanonResult {
  spell: Spell;
  /** old port -> new port (after canonical node ordering). */
  portMap: Map<number, number>;
  /** For each original port number that survived: its structural place (colour class) inside the spell. */
  portPlace: Map<number, number>;
}

/**
 * Canonicalise a projected Spell DAG, optionally filtering ports with `livePort` and breaking ties
 * among interchangeable port nodes using `externalPortSig` (their Magic-level outgoing wiring).
 */
function canonicalizeSpellCore(
  s: Spell,
  livePort: (port: number) => boolean,
  externalPortSig?: (port: number) => number[],
): SpellCanonResult {
  const n0 = s.nodes.length;
  const out0: FlowEdge[][] = s.nodes.map(() => []);
  for (const e of s.edges) if (e.weight >= PRUNE_EPS && e.from < e.to) out0[e.from]!.push(e);

  // Backward pass (edges satisfy from < to): which nodes can still act?
  const pruned = new Array<FlowNode | null>(n0).fill(null);
  for (let i = n0 - 1; i >= 0; i--) {
    const hasOut = out0[i]!.some((e) => pruned[e.to] !== null);
    pruned[i] = cleanNode(s.nodes[i]!, hasOut, livePort);
  }

  // Forward pass: which surviving nodes are fed by entry or a live upstream edge?
  const kept = new Array<boolean>(n0).fill(false);
  const fed = new Array<boolean>(n0).fill(false);
  const liveEdges0: FlowEdge[] = [];
  for (let i = 0; i < n0; i++) {
    kept[i] = pruned[i] !== null && ((s.entry[i] ?? 0) >= PRUNE_EPS || fed[i]!);
    if (!kept[i]) continue;
    for (const e of out0[i]!) {
      if (pruned[e.to] !== null) {
        fed[e.to] = true;
        liveEdges0.push(e);
      }
    }
  }

  const keepIdx = kept.flatMap((k, i) => (k ? [i] : []));
  const n = keepIdx.length;
  if (n === 0) return { spell: { nodes: [], entry: [], edges: [] }, portMap: new Map(), portPlace: new Map() };

  const remap0 = new Map(keepIdx.map((old, k) => [old, k]));
  const nodes = keepIdx.map((i) => pruned[i]!);
  const entry = keepIdx.map((i) => {
    const w = s.entry[i] ?? 0;
    return w >= PRUNE_EPS ? r12(w) : 0;
  });
  const edges: FlowEdge[] = liveEdges0.map((e) => ({
    from: remap0.get(e.from)!,
    event: e.event,
    to: remap0.get(e.to)!,
    weight: r12(e.weight),
  }));

  // Structural colours on the <= SPELL_NODES internal DAG (depth-aware so slot 0 = root, depth-1 = 1..k).
  const outE: FlowEdge[][] = nodes.map(() => []);
  const inE: FlowEdge[][] = nodes.map(() => []);
  for (const e of edges) {
    outE[e.from]!.push(e);
    inE[e.to]!.push(e);
  }
  const depth = new Array<number>(n).fill(0);
  for (let i = 0; i < n; i++) for (const e of inE[i]!) depth[i] = Math.max(depth[i]!, depth[e.from]! + 1);
  const height = new Array<number>(n).fill(0);
  for (let i = n - 1; i >= 0; i--) for (const e of outE[i]!) height[i] = Math.max(height[i]!, height[e.to]! + 1);

  const refine = (init: number[]): number[] => {
    let cur = init;
    let classes = classCount(cur);
    for (;;) {
      const c = cur;
      const sigs = c.map((ci, i) => [
        ci,
        ...edgeSeq(outE[i]!.map((e) => [EVENTS.indexOf(e.event), e.weight, c[e.to]!])),
        ...edgeSeq(inE[i]!.map((e) => [c[e.from]!, EVENTS.indexOf(e.event), e.weight])),
      ]);
      cur = denseRanks(sigs, cmpSeq);
      const k = classCount(cur);
      if (k === classes) return cur;
      classes = k;
    }
  };

  const baseKeys = nodes.map((nd, i) => [ROLES.indexOf(nd.role), portlessJson(nd), entry[i]!] as const);
  const c0 = denseRanks(baseKeys, (a, b) => a[0] - b[0] || (a[1] < b[1] ? -1 : a[1] > b[1] ? 1 : a[2] - b[2]));
  const down = layeredRanks(height, (i, r) => [c0[i]!, ...edgeSeq(outE[i]!.map((e) => [EVENTS.indexOf(e.event), e.weight, r[e.to]!]))]);
  const up = layeredRanks(depth, (i, r) => [c0[i]!, ...edgeSeq(inE[i]!.map((e) => [r[e.from]!, EVENTS.indexOf(e.event), e.weight]))]);
  let colour = refine(
    denseRanks(
      nodes.map((_, i) => [depth[i]!, down[i]!, up[i]!]),
      cmpSeq,
    ),
  );

  // Record structural port place BEFORE external wiring refinement (so places depend only on spell structure).
  const portPlace = new Map<number, number>();
  nodes.forEach((nd, i) => {
    if (nd.role === 'port') portPlace.set(nd.port, colour[i]!);
  });

  // If external wiring signatures are given, fold them into port colours and propagate back through
  // ancestors via WL so identical branches feeding differently-wired ports order canonically too!
  if (externalPortSig) {
    colour = refine(
      denseRanks(
        nodes.map((nd, i) => [colour[i]!, ...(nd.role === 'port' ? externalPortSig(nd.port) : [])]),
        cmpSeq,
      ),
    );
  }

  // Topological sort: pin the single driver (if present) at index 0, then order leaves by (depth, colour, original index).
  const indeg = new Array<number>(n).fill(0);
  for (const e of edges) indeg[e.to]!++;
  const cmpReady = (a: number, b: number): boolean => {
    const drv = (isDriverRole(nodes[a]!.role) ? 0 : 1) - (isDriverRole(nodes[b]!.role) ? 0 : 1);
    const d = drv || depth[a]! - depth[b]! || colour[a]! - colour[b]!;
    return d !== 0 ? d < 0 : a < b;
  };
  const ready = new MinHeap<number>(cmpReady);
  for (let i = 0; i < n; i++) if (indeg[i] === 0) ready.push(i);
  const order: number[] = [];
  while (ready.size) {
    const i = ready.pop()!;
    order.push(i);
    for (const e of outE[i]!) if (--indeg[e.to]! === 0) ready.push(e.to);
  }

  const pos = new Map(order.map((old, neu) => [old, neu]));
  const portMap = new Map<number, number>();
  let nextPort = 0;
  const finalNodes = order.map((old) => {
    const nd = nodes[old]!;
    if (nd.role === 'port') {
      const p = nextPort++;
      portMap.set(nd.port, p);
      return { ...nd, port: p };
    }
    return nd;
  });
  const finalEntry = capWeights(order.map((old) => entry[old]!));
  const finalEdges = mergeFlowEdges(edges.map((e) => ({ from: pos.get(e.from)!, event: e.event, to: pos.get(e.to)!, weight: e.weight })));
  return { spell: roundDeep({ nodes: finalNodes, entry: finalEntry, edges: finalEdges }), portMap, portPlace };
}

/** Canonical form of one Spell on its own (open ports stay live). */
export function canonicalizeSpell(input: unknown, reg: LexiconRegistry | undefined, lexicon: string): Spell {
  return canonicalizeSpellCore(projectSpell(input, reg, lexicon), () => true).spell;
}

// ---- Magic canonicalisation (unbounded defs + instances + links) ---------------------------

interface WiredPort {
  instance: number;
  place: number;
  out: Array<{ w: number; to: number }>;
}

function instanceColours(
  keys: readonly string[],
  entry: readonly number[],
  ports: readonly WiredPort[],
  instPorts: readonly number[][],
  inn: ReadonlyArray<ReadonlyArray<{ port: number; w: number }>>,
): number[] {
  const n = keys.length;
  const c0 = denseRanks(
    keys.map((k, i) => [k, entry[i]!] as const),
    (a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : a[1] - b[1]),
  );
  const height = new Array<number>(n).fill(0);
  for (let i = n - 1; i >= 0; i--) for (const p of instPorts[i]!) for (const o of ports[p]!.out) height[i] = Math.max(height[i]!, height[o.to]! + 1);
  const depth = new Array<number>(n).fill(0);
  for (let i = 0; i < n; i++) for (const x of inn[i]!) depth[i] = Math.max(depth[i]!, depth[ports[x.port]!.instance]! + 1);
  const down = layeredRanks(height, (i, r) => [c0[i]!, ...edgeSeq(instPorts[i]!.map((p) => [ports[p]!.place, ...edgeSeq(ports[p]!.out.map((o) => [o.w, r[o.to]!]))]))]);
  const up = layeredRanks(depth, (i, r) => [c0[i]!, ...edgeSeq(inn[i]!.map((x) => [r[ports[x.port]!.instance]!, ports[x.port]!.place, x.w]))]);
  let colour = denseRanks(
    down.map((d, i) => [d, up[i]!]),
    cmpSeq,
  );
  let classes = classCount(colour);
  let portClasses = -1;
  for (;;) {
    const c = colour;
    const pc = denseRanks(
      ports.map((p) => [c[p.instance]!, p.place, ...edgeSeq(p.out.map((o) => [o.w, c[o.to]!]))]),
      cmpSeq,
    );
    const sigs = c.map((ci, i) => [ci, ...edgeSeq(instPorts[i]!.map((p) => [pc[p]!])), ...edgeSeq(inn[i]!.map((x) => [pc[x.port]!, x.w]))]);
    colour = denseRanks(sigs, cmpSeq);
    const k = classCount(colour);
    const kp = classCount(pc);
    if (k === classes && kp === portClasses) break;
    classes = k;
    portClasses = kp;
  }
  return colour;
}

function computePins(
  reg: LexiconRegistry | undefined,
  existing: Record<string, string> | undefined,
  lexicon: string,
  defs: readonly SpellDef[],
): Record<string, string> | undefined {
  if (!reg) return existing;
  const out: Record<string, string> = {};
  for (const id of usedLexicons({ lexicon, defs }, reg)) {
    const h = existing?.[id] ?? reg.hash(id);
    if (h !== undefined) out[id] = h;
  }
  return Object.keys(out).length ? out : undefined;
}

export function canonicalizeMagic(input: unknown, reg?: LexiconRegistry): Magic {
  const p = projectMagic(input, reg);
  const n0 = p.instances.length;
  const outOf: Link[][] = p.instances.map(() => []);
  for (const l of p.links) if (l.weight >= PRUNE_EPS) outOf[l.from.instance]!.push(l);

  // Two-pass linear pruning across instances (links only point forward), memoised by (defIdx, livePortMask).
  const prunedSpells = new Array<SpellCanonResult | null>(n0).fill(null);
  const spellMemo = new Map<string, SpellCanonResult>();
  for (let i = n0 - 1; i >= 0; i--) {
    const defIdx = p.instances[i]!.spell;
    const def = p.defs[defIdx]!;
    if (!def.nodes.length) continue;
    const live = new Set<number>();
    for (const l of outOf[i]!) if (prunedSpells[l.to] !== null) live.add(l.from.port);
    const memoKey = `${defIdx}:${[...live].sort((a, b) => a - b).join(',')}`;
    let res = spellMemo.get(memoKey);
    if (!res) {
      res = canonicalizeSpellCore(def, (port) => live.has(port));
      spellMemo.set(memoKey, res);
    }
    if (res.spell.nodes.length > 0) prunedSpells[i] = res;
  }

  const kept = new Array<boolean>(n0).fill(false);
  const fed = new Array<boolean>(n0).fill(false);
  const liveOut: Link[][] = p.instances.map(() => []);
  for (let i = 0; i < n0; i++) {
    kept[i] = prunedSpells[i] !== null && ((p.entry[i] ?? 0) >= PRUNE_EPS || fed[i]!);
    if (!kept[i]) continue;
    const livePorts = prunedSpells[i]!.portMap;
    for (const l of outOf[i]!) {
      if (livePorts.has(l.from.port) && prunedSpells[l.to] !== null) {
        fed[l.to] = true;
        liveOut[i]!.push(l);
      }
    }
  }

  const keep = kept.flatMap((k, i) => (k ? [i] : []));
  const idx = new Map(keep.map((old, neu) => [old, neu]));
  const n = keep.length;
  if (n === 0) {
    const pins = computePins(reg, p.pins, p.lexicon, []);
    return roundDeep({ format: p.format, lexicon: p.lexicon, ...(pins ? { pins } : {}), defs: [], instances: [], entry: [], links: [] });
  }

  // Per kept instance: its effective lexicon, its pruned canonical spell (with portMap from original def ports),
  // its instance metadata (join, window), and its remapped outgoing links (using original def port ids for now).
  const instLex = keep.map((i) => defLexicon(p, p.instances[i]!.spell));
  const instMeta = keep.map((i) => ({ join: p.instances[i]!.join, window: r12(p.instances[i]!.window) }));
  const instRes = keep.map((i) => prunedSpells[i]!);
  const entry = keep.map((i) => {
    const w = p.entry[i] ?? 0;
    return w >= PRUNE_EPS ? r12(w) : 0;
  });
  const links: Link[] = keep.flatMap((i) =>
    liveOut[i]!.map((l) => ({ from: { instance: idx.get(i)!, port: l.from.port }, to: idx.get(l.to)!, weight: r12(l.weight) })),
  );

  // Build wired ports & run WL colour refinement over instances + ports.
  const wiredPorts: WiredPort[] = [];
  const portIndex = new Map<string, number>();
  const instPorts: number[][] = keep.map(() => []);
  const inn: Array<Array<{ port: number; w: number }>> = keep.map(() => []);
  const succ: number[][] = keep.map(() => []);
  for (const l of links) {
    const key = `${l.from.instance}:${l.from.port}`;
    let k = portIndex.get(key);
    if (k === undefined) {
      k = wiredPorts.push({ instance: l.from.instance, place: instRes[l.from.instance]!.portPlace.get(l.from.port)!, out: [] }) - 1;
      portIndex.set(key, k);
      instPorts[l.from.instance]!.push(k);
    }
    wiredPorts[k]!.out.push({ w: l.weight, to: l.to });
    inn[l.to]!.push({ port: k, w: l.weight });
    succ[l.from.instance]!.push(l.to);
  }

  const keys = keep.map((_, i) => portlessJson({ lexicon: instLex[i]!, meta: instMeta[i]!, spell: instRes[i]!.spell }));
  const colour = instanceColours(keys, entry, wiredPorts, instPorts, inn);

  // Order instances topologically by lowest colour.
  const indeg = new Array<number>(n).fill(0);
  for (const l of links) indeg[l.to]!++;
  const ready = new MinHeap<number>((a, b) => colour[a]! < colour[b]! || (colour[a] === colour[b] && a < b));
  for (let i = 0; i < n; i++) if (indeg[i] === 0) ready.push(i);
  const order: number[] = [];
  while (ready.size) {
    const i = ready.pop()!;
    order.push(i);
    for (const j of succ[i]!) if (--indeg[j]! === 0) ready.push(j);
  }
  const pos = new Map(order.map((old, neu) => [old, neu]));

  // Refine interchangeable ports within each instance by their external wiring target positions.
  const byPort = keep.map(() => new Map<number, number[][]>());
  for (const l of links) {
    const m = byPort[l.from.instance]!;
    const t = [l.weight, pos.get(l.to)!];
    const ts = m.get(l.from.port);
    if (ts) ts.push(t);
    else m.set(l.from.port, [t]);
  }
  const finalSpellPerInst: Spell[] = new Array(n);
  const finalPortMaps: Array<Map<number, number>> = new Array(n);
  for (let i = 0; i < n; i++) {
    // Only need external-wiring tie-breaking when an instance has >= 2 live wired ports!
    if (byPort[i]!.size <= 1) {
      finalSpellPerInst[i] = instRes[i]!.spell;
      finalPortMaps[i] = instRes[i]!.portMap;
      continue;
    }
    const origIdx = keep[i]!;
    const origDef = p.defs[p.instances[origIdx]!.spell]!;
    const live = new Set(byPort[i]!.keys());
    const sigs = new Map([...byPort[i]!].map(([port, ts]) => [port, edgeSeq(ts)]));
    const refined = canonicalizeSpellCore(origDef, (port) => live.has(port), (port) => sigs.get(port) ?? [0]);
    finalSpellPerInst[i] = refined.spell;
    finalPortMaps[i] = refined.portMap;
  }

  // Deduplicate canonical SpellDefs in canonical instance appearance order!
  const lexicon = instLex.reduce((a, b) => (b < a ? b : a));
  const defKeyToIdx = new Map<string, number>();
  const defs: SpellDef[] = [];
  const instances: MagicInstance[] = [];
  for (const old of order) {
    const lex = instLex[old]!;
    const sp = finalSpellPerInst[old]!;
    const defObj: SpellDef = lex !== lexicon ? { lexicon: lex, ...sp } : { ...sp };
    const k = canonicalJson({ lexicon: lex, ...sp });
    let defIdx = defKeyToIdx.get(k);
    if (defIdx === undefined) {
      defIdx = defs.length;
      defKeyToIdx.set(k, defIdx);
      defs.push(defObj);
    }
    instances.push({ spell: defIdx, join: instMeta[old]!.join, window: instMeta[old]!.window });
  }

  const pins = computePins(reg, p.pins, lexicon, defs);

  return roundDeep({
    format: p.format,
    lexicon,
    ...(pins ? { pins } : {}),
    defs,
    instances,
    entry: capWeights(order.map((old) => entry[old]!)),
    links: mergeLinks(
      links.map((l) => ({
        from: { instance: pos.get(l.from.instance)!, port: finalPortMaps[l.from.instance]!.get(l.from.port)! },
        to: pos.get(l.to)!,
        weight: l.weight,
      })),
    ),
  });
}

export const magicHash = (m: Magic): string => contentHash(m);
export const spellHash = (s: Spell): string => contentHash(s);
export const portCount = (s: Spell): number => portsOf(s).length;
