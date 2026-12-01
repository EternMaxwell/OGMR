/**
 * Canonicaliser. For a spell: project -> prune -> sort siblings -> number relay ports in slot order.
 * For a magic: canonicalise each spell, prune what can no longer act (unfed spells, ports with no live
 * link), colour every spell by its structure (its content and entry, refined by what it is wired to
 * and from), order spells topologically by colour, and remap the links. Idempotent, and independent
 * of how the input happened to number its spells and ports. Every step is near-linear in the size of
 * the magic, which has no structural limit.
 */
import { canonicalJson, contentHash } from '../util/hash.ts';
import { MinHeap } from '../util/heap.ts';
import { r12 } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { capWeights, mergeLinks, projectMagic, projectSpell, relaysOf, spellLexicon, usedLexicons } from './magic.ts';
import { INSTANT, PRUNE_EPS, ROLES, WHENS, childSlot } from './spec.ts';
import type { Channel, Link, Magic, RelayNode, Spell, SpellNode } from './types.ts';

/** Prune a node. `livePort` says whether a relay port still leads anywhere (always true for a lone spell). */
function pruneNode(n: SpellNode, livePort: (port: number) => boolean): SpellNode | null {
  if (n.share < PRUNE_EPS) return null;
  switch (n.role) {
    case 'emit': {
      const channels = n.channels.filter((c) => c.weight >= PRUNE_EPS);
      return channels.length ? { ...n, channels } : null;
    }
    case 'modify': {
      const channels = n.channels.filter((c) => c.weight >= PRUNE_EPS && Math.abs(c.value) >= PRUNE_EPS);
      return channels.length && n.duration >= INSTANT ? { ...n, channels } : null;
    }
    case 'carrier': {
      // A carrier lives on through its children. Its carrier modifiers ask for how it travels, which
      // matters only for what it carries.
      const children = n.children.map((c) => pruneNode(c, livePort)).filter((c): c is SpellNode => c !== null);
      const modifiers = n.modifiers.filter((c) => c.weight >= PRUNE_EPS && Math.abs(c.value) >= PRUNE_EPS);
      return children.length ? { ...n, children, modifiers } : null;
    }
    case 'react': {
      if (n.trigger === 'sense' && n.sensor === null) return null;
      const children = n.children.map((c) => pruneNode(c, livePort)).filter((c): c is SpellNode => c !== null);
      return children.length ? { ...n, children } : null;
    }
    case 'relay':
      return livePort(n.port) ? { ...n } : null;
  }
}

const roleIndex = (n: SpellNode): number => ROLES.indexOf(n.role);

/** Canonical JSON with every `port` key left out: port labels are not part of a node's meaning. */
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

/** Sibling order. Port labels are not part of a node's meaning, so they never decide it. */
function compareNodes(a: SpellNode, b: SpellNode): number {
  const d = roleIndex(a) - roleIndex(b) || WHENS.indexOf(a.when) - WHENS.indexOf(b.when) || a.onset - b.onset || b.share - a.share;
  if (d) return d;
  const ja = portlessJson(a);
  const jb = portlessJson(b);
  return ja < jb ? -1 : ja > jb ? 1 : 0;
}

/** Channels are a set: order by concept identity (not weight) so slots align concept-to-concept
 * across spells and the order never flips on numeric noise. */
const byConcept = (cs: Channel[]): Channel[] => [...cs].sort((a, b) => (a.concept < b.concept ? -1 : a.concept > b.concept ? 1 : a.value - b.value));

function sortNode(n: SpellNode): SpellNode {
  if (n.role === 'carrier') return { ...n, modifiers: byConcept(n.modifiers), children: n.children.map(sortNode).sort(compareNodes) };
  if (n.role === 'react') return { ...n, children: n.children.map(sortNode).sort(compareNodes) };
  if (n.role === 'emit' || n.role === 'modify') return { ...n, channels: byConcept(n.channels) } as SpellNode;
  return n;
}

/** The relays of a canonical tree in slot order (breadth first, children in order). */
function relaysBySlot(root: SpellNode | null): RelayNode[] {
  const out: RelayNode[] = [];
  const queue: SpellNode[] = root ? [root] : [];
  for (let k = 0; k < queue.length; k++) {
    const n = queue[k]!;
    if (n.role === 'relay') out.push(n);
    if (n.role === 'carrier' || n.role === 'react') queue.push(...n.children);
  }
  return out;
}

/** Number a sorted tree's ports 0, 1, ... in slot order (in place). Returns old port -> new port. */
function numberPorts(root: SpellNode | null): Map<number, number> {
  const ports = new Map<number, number>();
  relaysBySlot(root).forEach((r, k) => {
    ports.set(r.port, k);
    r.port = k;
  });
  return ports;
}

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

/** The canonical form of one spell on its own (what the codecs encode). Its relays stay as open ports. */
export function canonicalizeSpell(input: unknown, reg: LexiconRegistry | undefined, lexicon: string): Spell {
  const s = projectSpell(input, reg, lexicon);
  const pruned = s.root ? pruneNode(s.root, () => true) : null;
  const root = pruned ? sortNode(pruned) : null;
  numberPorts(root);
  return roundDeep({ ...s, root });
}

// ---- structural colours -------------------------------------------------------------------

/** Lexicographic order of number sequences. */
function cmpSeq(a: readonly number[], b: readonly number[]): number {
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) if (a[i] !== b[i]) return a[i]! - b[i]!;
  return a.length - b.length;
}

/** Dense ranks 0, 1, ... of keys under `cmp`; equal keys share a rank. */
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

/** The largest rank plus one (the number of classes); no spread, so any size is fine. */
function classCount(rank: readonly number[]): number {
  let m = -1;
  for (const r of rank) if (r > m) m = r;
  return m + 1;
}

/** A multiset of tuples as one sequence: sorted lexicographically, each behind its length, all behind their count. */
function edgeSeq(tuples: number[][]): number[] {
  tuples.sort(cmpSeq);
  const out = [tuples.length];
  for (const t of tuples) {
    out.push(t.length);
    for (const x of t) out.push(x);
  }
  return out;
}

/**
 * Each relay's place in its (sorted) spell, keyed by port: its slot, computed with every node
 * standing in for the first of its identical siblings. Relays in identical sibling subtrees share a
 * place, so a place says where a relay sits without saying which of interchangeable copies it is.
 */
function relayPlaces(root: SpellNode | null): Map<number, number> {
  const out = new Map<number, number>();
  const walk = (n: SpellNode, slot: number): void => {
    if (n.role === 'relay') out.set(n.port, slot);
    if (n.role !== 'carrier' && n.role !== 'react') return;
    const keys = n.children.map(portlessJson);
    n.children.forEach((c, k) => walk(c, childSlot(slot, keys.indexOf(keys[k]!))));
  };
  if (root) walk(root, 0);
  return out;
}

/**
 * Ranks that respect a level first (height or depth, both invariant), then a signature built from the
 * ranks of lower levels. Levels are processed in ascending order, so a signature may read the ranks
 * of any spell on a lower level.
 */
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

/** A wired port of the pruned magic: its spell, its place there, and where its links go. */
interface Port {
  spell: number;
  place: number;
  out: Array<{ w: number; to: number }>;
}

/**
 * Structural colours of spells, invariant under any renumbering of spells and ports. Ports take part
 * as vertices of their own, so two identical relays wired differently tell their targets apart.
 * - colour 0 ranks each spell's portless content with its entry weight;
 * - a downstream rank (by height) and an upstream rank (by depth) fold in, exactly, everything
 *   reachable below and above each spell;
 * - colour refinement over spells and ports then runs until neither partition splits further.
 */
function colours(keys: readonly string[], entry: readonly number[], ports: readonly Port[], spellPorts: readonly number[][], inn: ReadonlyArray<ReadonlyArray<{ port: number; w: number }>>): number[] {
  const n = keys.length;
  const c0 = denseRanks(
    keys.map((k, i) => [k, entry[i]!] as const),
    (a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : a[1] - b[1]),
  );
  const height = new Array<number>(n).fill(0);
  for (let i = n - 1; i >= 0; i--) for (const p of spellPorts[i]!) for (const o of ports[p]!.out) height[i] = Math.max(height[i]!, height[o.to]! + 1);
  const depth = new Array<number>(n).fill(0);
  for (let i = 0; i < n; i++) for (const x of inn[i]!) depth[i] = Math.max(depth[i]!, depth[ports[x.port]!.spell]! + 1);
  const down = layeredRanks(height, (i, r) => [c0[i]!, ...edgeSeq(spellPorts[i]!.map((p) => [ports[p]!.place, ...edgeSeq(ports[p]!.out.map((o) => [o.w, r[o.to]!]))]))]);
  const up = layeredRanks(depth, (i, r) => [c0[i]!, ...edgeSeq(inn[i]!.map((x) => [r[ports[x.port]!.spell]!, ports[x.port]!.place, x.w]))]);
  let colour = denseRanks(down.map((d, i) => [d, up[i]!]), cmpSeq);
  let classes = classCount(colour);
  let portClasses = -1;
  for (;;) {
    const c = colour;
    const pc = denseRanks(ports.map((p) => [c[p.spell]!, p.place, ...edgeSeq(p.out.map((o) => [o.w, c[o.to]!]))]), cmpSeq);
    const sigs = c.map((ci, i) => [ci, ...edgeSeq(spellPorts[i]!.map((p) => [pc[p]!])), ...edgeSeq(inn[i]!.map((x) => [pc[x.port]!, x.w]))]);
    colour = denseRanks(sigs, cmpSeq);
    const k = classCount(colour);
    const kp = classCount(pc);
    if (k === classes && kp === portClasses) break;
    classes = k;
    portClasses = kp;
  }
  return colour;
}

/**
 * Order identical siblings by what their ports are wired to (bottom up), so port numbers never
 * depend on which of two identical relays the author wrote first.
 */
function orderByWiring(n: SpellNode, portSig: (port: number) => number[]): SpellNode {
  if (n.role !== 'carrier' && n.role !== 'react') return n;
  const children = n.children.map((c) => orderByWiring(c, portSig));
  const sig = (c: SpellNode): number[] => relaysOf(c).flatMap((r) => portSig(r.port));
  children.sort((a, b) => compareNodes(a, b) || cmpSeq(sig(a), sig(b)));
  return { ...n, children };
}

export function canonicalizeMagic(input: unknown, reg?: LexiconRegistry): Magic {
  const p = projectMagic(input, reg);
  const n0 = p.spells.length;
  const outOf: Link[][] = p.spells.map(() => []);
  for (const l of p.links) if (l.weight >= PRUNE_EPS) outOf[l.from.spell]!.push(l);

  // Prune in two linear passes (links only point forward). Backward: what each spell still does when
  // its ports lead only to spells that still do something. Forward: which of those are fed, by the
  // entry or by a live link from a kept spell. Unfed spells feed nothing, so this is the fixpoint.
  const pruned = new Array<SpellNode | null>(n0).fill(null);
  for (let i = n0 - 1; i >= 0; i--) {
    const root = p.spells[i]!.root;
    if (!root) continue;
    const live = new Set<number>();
    for (const l of outOf[i]!) if (pruned[l.to]) live.add(l.from.port);
    pruned[i] = pruneNode(root, (port) => live.has(port));
  }
  const kept = new Array<boolean>(n0).fill(false);
  const fed = new Array<boolean>(n0).fill(false);
  const liveOut: Link[][] = p.spells.map(() => []);
  for (let i = 0; i < n0; i++) {
    kept[i] = pruned[i] !== null && ((p.entry[i] ?? 0) >= PRUNE_EPS || fed[i]!);
    if (!kept[i]) continue;
    const ports = new Set(relaysOf(pruned[i]!).map((r) => r.port));
    for (const l of outOf[i]!)
      if (ports.has(l.from.port) && pruned[l.to]) {
        fed[l.to] = true;
        liveOut[i]!.push(l);
      }
  }
  const keep = kept.flatMap((k, i) => (k ? [i] : []));
  const idx = new Map(keep.map((old, neu) => [old, neu]));
  const n = keep.length;
  const roots = keep.map((i) => sortNode(pruned[i]!));
  // While colouring, every spell carries its effective lexicon: what a spell means includes the
  // lexicon its concepts and macros were read against. (With one lexicon throughout, this adds the
  // same field to every key and changes no rank.)
  const spells: Spell[] = keep.map((i, k) => ({ ...p.spells[i]!, lexicon: spellLexicon(p, i), root: roots[k]! }));
  const entry = keep.map((i) => r12(p.entry[i] ?? 0));
  const links: Link[] = keep.flatMap((i) => liveOut[i]!.map((l) => ({ from: { spell: idx.get(i)!, port: l.from.port }, to: idx.get(l.to)!, weight: r12(l.weight) })));

  // Colour spells by structure. A port is known by its relay's place (never its number) and its links.
  const places = roots.map(relayPlaces);
  const ports: Port[] = [];
  const portIndex = new Map<string, number>();
  const spellPorts: number[][] = spells.map(() => []);
  const inn: Array<Array<{ port: number; w: number }>> = spells.map(() => []);
  const succ: number[][] = spells.map(() => []);
  for (const l of links) {
    const key = `${l.from.spell}:${l.from.port}`;
    let k = portIndex.get(key);
    if (k === undefined) {
      k = ports.push({ spell: l.from.spell, place: places[l.from.spell]!.get(l.from.port)!, out: [] }) - 1;
      portIndex.set(key, k);
      spellPorts[l.from.spell]!.push(k);
    }
    ports[k]!.out.push({ w: l.weight, to: l.to });
    inn[l.to]!.push({ port: k, w: l.weight });
    succ[l.from.spell]!.push(l.to);
  }
  const colour = colours(spells.map((s) => portlessJson(s)), entry, ports, spellPorts, inn);

  // Order spells topologically: of the spells whose sources are all placed, the lowest colour first
  // (ties, between spells structure cannot tell apart, go to the earlier spell).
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

  // Identical siblings follow their wiring (link weights, then where their targets were placed), so
  // a tie broken in the spell order above is broken the same way here; then ports are numbered in
  // slot order.
  const byPort = spells.map(() => new Map<number, number[][]>());
  for (const l of links) {
    const m = byPort[l.from.spell]!;
    const t = [l.weight, pos.get(l.to)!];
    const ts = m.get(l.from.port);
    if (ts) ts.push(t);
    else m.set(l.from.port, [t]);
  }
  const portMaps = spells.map((s, i) => {
    const sigs = new Map([...byPort[i]!].map(([port, ts]) => [port, edgeSeq(ts)]));
    const root = orderByWiring(s.root!, (port) => sigs.get(port) ?? [0]);
    s.root = root;
    return numberPorts(root);
  });

  // The magic's lexicon is the least of its spells' (so it depends on the graph, not on which magic
  // came first in a composition), and a spell names its own only where it differs.
  const lexicon = spells.length ? spells.map((s) => s.lexicon!).reduce((a, b) => (b < a ? b : a)) : p.lexicon;
  for (const s of spells) if (s.lexicon === lexicon) delete s.lexicon;

  // Pins: exactly the lexicons the magic depends on. With a registry, a missing pin is filled with
  // the current hash, since that is the version the magic was just read against; a pin the input
  // gave is kept, so a stale one is still refused. Pins of lexicons nothing uses are dropped.
  let pins = p.pins;
  if (reg) {
    const out: Record<string, string> = {};
    for (const id of usedLexicons({ lexicon, spells }, reg)) {
      const h = p.pins?.[id] ?? reg.hash(id);
      if (h !== undefined) out[id] = h;
    }
    pins = Object.keys(out).length ? out : undefined;
  }

  return roundDeep({
    format: p.format,
    lexicon,
    ...(pins ? { pins } : {}),
    entry: capWeights(order.map((i) => entry[i]!)),
    spells: order.map((i) => spells[i]!),
    links: mergeLinks(links.map((l) => ({ from: { spell: pos.get(l.from.spell)!, port: portMaps[l.from.spell]!.get(l.from.port)! }, to: pos.get(l.to)!, weight: l.weight }))),
  });
}

export const magicHash = (m: Magic): string => contentHash(m);

/** For a lone spell's open ports: how many there are (they are numbered 0 .. count-1). */
export const portCount = (s: Spell): number => relaysBySlot(s.root).length;
