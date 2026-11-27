/**
 * Canonicaliser. For a spell: project -> prune -> sort siblings -> number relay ports in slot order.
 * For a magic: canonicalise each spell, prune what can no longer act (unfed spells, ports with no live
 * link), order spells topologically, and remap the links. Idempotent. Canonical order is what makes
 * fixed tensor slots align across different spells.
 */
import { canonicalJson, contentHash } from '../util/hash.ts';
import { r12 } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { capWeights, mergeLinks, projectMagic, projectSpell } from './magic.ts';
import { INSTANT, PRUNE_EPS, ROLES, WHENS } from './spec.ts';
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
      // A carrier lives on through its children or its carrier modifiers.
      const children = n.children.map((c) => pruneNode(c, livePort)).filter((c): c is SpellNode => c !== null);
      const modifiers = n.modifiers.filter((c) => c.weight >= PRUNE_EPS && Math.abs(c.value) >= PRUNE_EPS);
      return children.length || modifiers.length ? { ...n, children, modifiers } : null;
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

/** Sibling order. Port labels are not part of a node's meaning, so they never decide it. */
const portless = (n: SpellNode): unknown => JSON.parse(canonicalJson(n), (k, v) => (k === 'port' ? undefined : v));
function compareNodes(a: SpellNode, b: SpellNode): number {
  const ja = canonicalJson(portless(a));
  const jb = canonicalJson(portless(b));
  return (
    roleIndex(a) - roleIndex(b) ||
    WHENS.indexOf(a.when) - WHENS.indexOf(b.when) ||
    a.onset - b.onset ||
    b.share - a.share ||
    (ja < jb ? -1 : ja > jb ? 1 : 0)
  );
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
  while (queue.length) {
    const n = queue.shift()!;
    if (n.role === 'relay') out.push(n);
    if (n.role === 'carrier' || n.role === 'react') queue.push(...n.children);
  }
  return out;
}

/** Sort a pruned spell and number its ports 0, 1, ... in slot order. Returns old port -> new port. */
function finishSpell(s: Spell): { spell: Spell; ports: Map<number, number> } {
  const root = s.root ? sortNode(s.root) : null;
  const ports = new Map<number, number>();
  relaysBySlot(root).forEach((r, k) => {
    ports.set(r.port, k);
    r.port = k;
  });
  return { spell: { ...s, root }, ports };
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
  const root = s.root ? pruneNode(s.root, () => true) : null;
  return roundDeep(finishSpell({ ...s, root }).spell);
}

export function canonicalizeMagic(input: unknown, reg?: LexiconRegistry): Magic {
  const p = projectMagic(input, reg);
  let spells: Spell[] = p.spells.map((s) => ({ ...s }));
  let entry = [...p.entry];
  let links: Link[] = p.links.filter((l) => l.weight >= PRUNE_EPS);

  // Prune to a fixpoint. A spell acts only if it is fed (by entry, or by a live link from a spell
  // that acts); a port lives only while a link from it reaches a spell that acts. Removal is
  // monotone, so this ends; links only point forward, so one pass in spell order settles feeding.
  for (;;) {
    const n = spells.length;
    const alive = new Array<boolean>(n).fill(false);
    for (let i = 0; i < n; i++)
      alive[i] = !!spells[i]!.root && (entry[i]! >= PRUNE_EPS || links.some((l) => l.to === i && alive[l.from.spell]));
    links = links.filter((l) => alive[l.from.spell] && alive[l.to]);
    const live = new Set(links.map((l) => `${l.from.spell}:${l.from.port}`));
    const pruned = spells.map((s, i) => ({ ...s, root: alive[i] && s.root ? pruneNode(s.root, (port) => live.has(`${i}:${port}`)) : null }));
    const keep = pruned.map((s, i) => (s.root ? i : -1)).filter((i) => i >= 0);
    const remap = new Map(keep.map((old, neu) => [old, neu]));
    const nextLinks = links
      .filter((l) => remap.has(l.from.spell) && remap.has(l.to))
      .map((l) => ({ from: { spell: remap.get(l.from.spell)!, port: l.from.port }, to: remap.get(l.to)!, weight: l.weight }));
    const next = keep.map((i) => pruned[i]!);
    const stable = next.length === spells.length && nextLinks.length === links.length && canonicalJson(next) === canonicalJson(spells);
    spells = next;
    entry = keep.map((i) => entry[i]!);
    links = nextLinks;
    if (stable) break;
  }

  // Sort siblings and number ports in slot order, carrying the links along.
  const finished = spells.map(finishSpell);
  spells = finished.map((f) => f.spell);
  links = links.map((l) => ({ ...l, from: { spell: l.from.spell, port: finished[l.from.spell]!.ports.get(l.from.port)! } }));

  // Order spells topologically: among the spells whose sources are placed, the smallest structural key.
  const n = spells.length;
  const preds = spells.map(() => new Set<number>());
  for (const l of links) preds[l.to]!.add(l.from.spell);
  const keys = spells.map((s) => canonicalJson(s));
  const order: number[] = [];
  const placed = new Set<number>();
  while (order.length < n) {
    let best = -1;
    for (let i = 0; i < n; i++) {
      if (placed.has(i) || [...preds[i]!].some((q) => !placed.has(q))) continue;
      if (best < 0 || keys[i]! < keys[best]!) best = i;
    }
    if (best < 0) break; // unreachable: links only point forward
    order.push(best);
    placed.add(best);
  }
  const pos = new Map(order.map((old, neu) => [old, neu]));

  return roundDeep({
    format: p.format,
    lexicon: p.lexicon,
    ...(p.pins ? { pins: p.pins } : {}),
    entry: capWeights(order.map((i) => entry[i]!)),
    spells: order.map((i) => spells[i]!),
    links: mergeLinks(links.map((l) => ({ from: { spell: pos.get(l.from.spell)!, port: l.from.port }, to: pos.get(l.to)!, weight: l.weight }))),
  });
}

export const magicHash = (m: Magic): string => contentHash(m);

/** For a lone spell's open ports: how many there are (they are numbered 0 .. count-1). */
export const portCount = (s: Spell): number => relaysBySlot(s.root).length;
