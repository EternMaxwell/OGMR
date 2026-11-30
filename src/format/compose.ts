/**
 * Composition: building performable magic out of spells. This is the magic layer, apart from the
 * codecs: codecs generate single bounded spells; these operators wire spells into graphs of any
 * size. Nothing here has a structural limit.
 *
 * Results are in projected form, which keeps open relay ports so they can be wired later; the
 * canonical form (which prunes ports nothing is wired to) is taken when the magic is performed.
 * Every operator keeps the indices of its first argument's spells, so an author can go on referring
 * to them; the canonical form, not the order of composition, decides the final numbering.
 */
import type { LexiconRegistry } from './lexicon.ts';
import { projectMagic, relaysOf, spellLexicon, usedLexicons, type LexiconView } from './magic.ts';
import { FORMAT } from './spec.ts';
import type { Link, Magic, Spell } from './types.ts';

/**
 * Pin a magic to the lexicons it depends on (its own, its spells', and their ancestors) at their
 * versions in `reg`, as strict validity requires. Pins it already has for those are kept, so a
 * stale one is still refused; pins for lexicons it does not use are dropped.
 */
export function pin<M extends LexiconView & { pins?: Record<string, string> }>(m: M, reg: LexiconRegistry): M {
  const pins: Record<string, string> = {};
  for (const id of usedLexicons(m, reg)) {
    const h = m.pins?.[id] ?? reg.hash(id);
    if (h !== undefined) pins[id] = h;
  }
  const { pins: _old, ...rest } = m;
  return (Object.keys(pins).length ? { ...rest, pins } : rest) as M;
}

/** A magic of one spell that receives the whole cast; pinned when a registry is given. */
export function single(lexicon: string, s: Spell, reg?: LexiconRegistry): Magic {
  const m: Magic = { format: FORMAT, lexicon, entry: [1], spells: [s], links: [] };
  return reg ? pin(m, reg) : m;
}

/** Both inputs' pins together (the first's win), for the result to keep. */
const pinsOf = (a: Magic, b: Magic): Record<string, string> => ({ ...b.pins, ...a.pins });

/**
 * Offset a magic's spells by `shift` (for placing it after other spells). Each spell names its own
 * lexicon, so it keeps it inside a magic whose default is another: spells of different lexicon
 * families compose freely (projection drops the name again wherever it is the default).
 */
function shifted(m: Magic, shift: number): { spells: Spell[]; links: Link[] } {
  return { spells: m.spells.map((s, i) => ({ ...s, lexicon: spellLexicon(m, i) })), links: m.links.map((l) => ({ from: { spell: l.from.spell + shift, port: l.from.port }, to: l.to + shift, weight: l.weight })) };
}

/** Both magics side by side, cast together, with the budget split alpha : 1 - alpha. */
export function superpose(a: Magic, b: Magic, alpha: number, reg: LexiconRegistry): Magic {
  const A = projectMagic(a, reg);
  const B = projectMagic(b, reg);
  const head = shifted(A, 0);
  const tail = shifted(B, A.spells.length);
  return pin(
    projectMagic(
      {
        format: FORMAT, lexicon: A.lexicon, pins: pinsOf(A, B),
        entry: [...A.entry.map((e) => e * alpha), ...B.entry.map((e) => e * (1 - alpha))],
        spells: [...head.spells, ...tail.spells],
        links: [...A.links, ...tail.links],
      },
      reg,
    ),
    reg,
  );
}

/**
 * Wire magic `b` onto an open port of magic `a`: b's spells follow a's, and what leaves the port
 * goes to b's entry spells in proportion to b's entry weights (b no longer receives the cast). Repeat
 * it to grow a graph as deep or as wide as wanted.
 */
export function attach(a: Magic, from: { spell: number; port: number }, b: Magic, reg: LexiconRegistry, weight = 1): Magic {
  const A = projectMagic(a, reg);
  const B = projectMagic(b, reg);
  const shift = A.spells.length;
  const tail = shifted(B, shift);
  const feeds = B.entry.map((e, i): Link => ({ from, to: i + shift, weight: weight * e })).filter((l) => l.weight > 0);
  return pin(
    projectMagic(
      { format: FORMAT, lexicon: A.lexicon, pins: pinsOf(A, B), entry: [...A.entry, ...B.spells.map(() => 0)], spells: [...shifted(A, 0).spells, ...tail.spells], links: [...A.links, ...tail.links, ...feeds] },
      reg,
    ),
    reg,
  );
}

/**
 * Add one link: `weight` of what leaves port `from` goes to spell `to` (a port's weights are capped
 * at a total of 1). Links point to later spells, which keeps every magic acyclic, so `to` must come
 * after `from.spell`: superpose a target after its sources. With `single` and `superpose` this
 * builds any magic, with any fan-in: every acyclic graph has an order in which its links point forward.
 */
export function wire(m: Magic, from: { spell: number; port: number }, to: number, reg: LexiconRegistry, weight = 1): Magic {
  const M = projectMagic(m, reg);
  const n = M.spells.length;
  const exists = (i: number): boolean => Number.isInteger(i) && i >= 0 && i < n;
  if (!exists(from.spell)) throw new RangeError(`wire: there is no spell ${from.spell}`);
  if (!exists(to)) throw new RangeError(`wire: there is no spell ${to}`);
  if (!relaysOf(M.spells[from.spell]!.root).some((r) => r.port === from.port)) throw new RangeError(`wire: spell ${from.spell} has no port ${from.port}`);
  if (to <= from.spell) throw new RangeError(`wire: links point to later spells, and spell ${to} is not after spell ${from.spell} (superpose a target after its sources)`);
  return pin(projectMagic({ ...M, links: [...M.links, { from: { spell: from.spell, port: from.port }, to, weight }] }, reg), reg);
}
