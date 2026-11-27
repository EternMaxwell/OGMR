/**
 * Canonicaliser: project -> prune -> sort siblings -> topologically order spells -> remap relays.
 * Idempotent. Canonical order is what makes fixed tensor slots align across different spells.
 */
import { canonicalJson, contentHash } from '../util/hash.ts';
import { r12 } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { capWeights, projectMagic } from './magic.ts';
import { INSTANT, PRUNE_EPS, ROLES, WHENS } from './spec.ts';
import type { Channel, Magic, Spell, SpellNode } from './types.ts';

function pruneNode(n: SpellNode, alive: (j: number) => boolean): SpellNode | null {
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
      const children = n.children.map((c) => pruneNode(c, alive)).filter((c): c is SpellNode => c !== null);
      const modifiers = n.modifiers.filter((c) => c.weight >= PRUNE_EPS && Math.abs(c.value) >= PRUNE_EPS);
      return children.length || modifiers.length ? { ...n, children, modifiers } : null;
    }
    case 'react': {
      if (n.trigger === 'sense' && n.sensor === null) return null;
      const children = n.children.map((c) => pruneNode(c, alive)).filter((c): c is SpellNode => c !== null);
      return children.length ? { ...n, children } : null;
    }
    case 'relay': {
      const targets = n.targets.filter((t) => t.weight >= PRUNE_EPS && alive(t.spell));
      return targets.length ? { ...n, targets } : null;
    }
  }
}

const roleIndex = (n: SpellNode): number => ROLES.indexOf(n.role);

function compareNodes(a: SpellNode, b: SpellNode): number {
  return (
    roleIndex(a) - roleIndex(b) ||
    WHENS.indexOf(a.when) - WHENS.indexOf(b.when) ||
    a.onset - b.onset ||
    b.share - a.share ||
    (canonicalJson(a) < canonicalJson(b) ? -1 : canonicalJson(a) > canonicalJson(b) ? 1 : 0)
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

function relayTargets(n: SpellNode | null, out: Array<{ spell: number; weight: number }> = []): Array<{ spell: number; weight: number }> {
  if (!n) return out;
  if (n.role === 'relay') out.push(...n.targets);
  if (n.role === 'carrier' || n.role === 'react') for (const c of n.children) relayTargets(c, out);
  return out;
}

function mapRelays(n: SpellNode, f: (j: number) => number): SpellNode {
  if (n.role === 'relay') return { ...n, targets: n.targets.map((t) => ({ spell: f(t.spell), weight: t.weight })).sort((a, b) => a.spell - b.spell) };
  if (n.role === 'carrier' || n.role === 'react') return { ...n, children: n.children.map((c) => mapRelays(c, f)) } as SpellNode;
  return n;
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

/** Spell key ignoring relay target indices (they depend on the order we are computing). */
const spellKey = (s: Spell): string => canonicalJson({ ...s, root: s.root ? mapRelays(s.root, () => -1) : null });

export function canonicalizeMagic(input: unknown, reg?: LexiconRegistry): Magic {
  const p = projectMagic(input, reg);
  let spells = p.spells.map((s) => ({ ...s }));
  let entry = [...p.entry];

  // Prune to a fixpoint: removing a dead spell can empty a relay, which can kill a later spell.
  for (let iter = 0; iter < 16; iter++) {
    const n = spells.length;
    const alive = new Array<boolean>(n).fill(false);
    for (let i = 0; i < n; i++) {
      if (!spells[i]!.root) continue;
      const fed = entry[i]! >= PRUNE_EPS || spells.some((s, j) => j < i && alive[j] && relayTargets(s.root).some((t) => t.spell === i && t.weight >= PRUNE_EPS));
      alive[i] = fed;
    }
    const pruned = spells.map((s, i) => (alive[i] && s.root ? { ...s, root: pruneNode(s.root, (j) => alive[j] === true) } : { ...s, root: null }));
    const keep = pruned.map((s, i) => (s.root ? i : -1)).filter((i) => i >= 0);
    const remap = new Map(keep.map((old, neu) => [old, neu]));
    const next = keep.map((i) => {
      const s = pruned[i]!;
      return { ...s, root: s.root ? mapRelays(s.root, (j) => remap.get(j) ?? -1) : null };
    });
    const nextEntry = keep.map((i) => entry[i]!);
    const stable = next.length === spells.length && canonicalJson(next) === canonicalJson(spells);
    spells = next;
    entry = nextEntry;
    if (stable) break;
  }

  // Sort siblings, then order spells topologically (ties broken by structural key, then index).
  spells = spells.map((s) => ({ ...s, root: s.root ? sortNode(s.root) : null }));
  const n = spells.length;
  const preds = spells.map((_, i) => new Set<number>());
  spells.forEach((s, i) => relayTargets(s.root).forEach((t) => preds[t.spell]?.add(i)));
  const keys = spells.map(spellKey);
  const order: number[] = [];
  const placed = new Set<number>();
  while (order.length < n) {
    let best = -1;
    for (let i = 0; i < n; i++) {
      if (placed.has(i) || [...preds[i]!].some((p) => !placed.has(p))) continue;
      if (best < 0 || keys[i]! < keys[best]!) best = i;
    }
    if (best < 0) break; // unreachable: relays only point forward
    order.push(best);
    placed.add(best);
  }
  const pos = new Map(order.map((old, neu) => [old, neu]));
  const ordered: Spell[] = order.map((i) => {
    const s = spells[i]!;
    return { ...s, root: s.root ? mapRelays(s.root, (j) => pos.get(j)!) : null };
  });
  const orderedEntry = capWeights(order.map((i) => entry[i]!));

  return roundDeep({
    format: p.format,
    lexicon: p.lexicon,
    ...(p.pins ? { pins: p.pins } : {}),
    entry: orderedEntry,
    spells: ordered,
  });
}

export const magicHash = (m: Magic): string => contentHash(m);
