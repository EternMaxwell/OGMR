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
import { projectMagic, relaysOf } from './magic.ts';
import { FORMAT } from './spec.ts';
import type { Link, Magic, Spell } from './types.ts';

/** A magic of one spell that receives the whole cast. */
export function single(lexicon: string, s: Spell): Magic {
  return { format: FORMAT, lexicon, entry: [1], spells: [s], links: [] };
}

/** Offset a magic's spells by `shift` (for placing it after other spells). */
function shifted(m: Magic, shift: number): { spells: Spell[]; links: Link[] } {
  return { spells: m.spells, links: m.links.map((l) => ({ from: { spell: l.from.spell + shift, port: l.from.port }, to: l.to + shift, weight: l.weight })) };
}

/** Both magics side by side, cast together, with the budget split alpha : 1 - alpha. */
export function superpose(a: Magic, b: Magic, alpha: number, reg: LexiconRegistry): Magic {
  const A = projectMagic(a, reg);
  const B = projectMagic(b, reg);
  const tail = shifted(B, A.spells.length);
  return projectMagic(
    {
      format: FORMAT, lexicon: A.lexicon,
      entry: [...A.entry.map((e) => e * alpha), ...B.entry.map((e) => e * (1 - alpha))],
      spells: [...A.spells, ...tail.spells],
      links: [...A.links, ...tail.links],
    },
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
  return projectMagic(
    { format: FORMAT, lexicon: A.lexicon, entry: [...A.entry, ...B.spells.map(() => 0)], spells: [...A.spells, ...tail.spells], links: [...A.links, ...tail.links, ...feeds] },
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
  return projectMagic({ ...M, links: [...M.links, { from: { spell: from.spell, port: from.port }, to, weight }] }, reg);
}
