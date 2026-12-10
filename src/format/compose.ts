/**
 * Composition (`ogmr/0.8` / 0013): building unbounded performable Magics out of bounded Spell definitions.
 * Preserves first-argument instance indices, shares definitions in `Magic.defs`, and returns
 * projected, pinned Magic (keeping open ports for further wiring).
 */
import { clamp, finiteOr } from '../util/math.ts';
import type { LexiconRegistry } from './lexicon.ts';
import { defLexicon, portsOf, projectMagic, usedLexicons, type LexiconView } from './magic.ts';
import { FORMAT } from './spec.ts';
import type { Link, Magic, MagicInstance, Spell, SpellDef } from './types.ts';

export function pin<M extends LexiconView & { pins?: Record<string, string> }>(m: M, reg: LexiconRegistry): M {
  const pins: Record<string, string> = {};
  for (const id of usedLexicons(m, reg)) {
    const h = m.pins?.[id] ?? reg.hash(id);
    if (h !== undefined) pins[id] = h;
  }
  const { pins: _old, ...rest } = m;
  return (Object.keys(pins).length ? { ...rest, pins } : rest) as M;
}

/** A Magic with one instance of a single Spell receiving the whole cast; pinned when `reg` is given. */
export function single(
  lexicon: string,
  s: Spell,
  reg?: LexiconRegistry,
  opts: { join?: 'each' | 'all'; window?: number } = {},
): Magic {
  const m: Magic = {
    format: FORMAT,
    lexicon,
    defs: [s],
    instances: [{ spell: 0, join: opts.join ?? 'each', window: opts.window ?? 1 }],
    entry: [1],
    links: [],
  };
  return reg ? pin(projectMagic(m, reg), reg) : m;
}

const pinsOf = (a: Magic, b: Magic): Record<string, string> => ({ ...b.pins, ...a.pins });

function shifted(
  m: Magic,
  defShift: number,
  instShift: number,
): { defs: SpellDef[]; instances: MagicInstance[]; links: Link[] } {
  return {
    defs: m.defs.map((d, i) => ({ ...d, lexicon: defLexicon(m, i) })),
    instances: m.instances.map((inst) => ({ ...inst, spell: inst.spell + defShift })),
    links: m.links.map((l) => ({
      from: { instance: l.from.instance + instShift, port: l.from.port },
      to: l.to + instShift,
      weight: l.weight,
    })),
  };
}

function combineMagics(
  A: Magic,
  B: Magic,
  reg: LexiconRegistry,
  entry: number[],
  extraLinks: readonly Link[],
): Magic {
  const head = shifted(A, 0, 0);
  const tail = shifted(B, A.defs.length, A.instances.length);
  return pin(
    projectMagic(
      {
        format: FORMAT,
        lexicon: A.lexicon,
        pins: pinsOf(A, B),
        defs: [...head.defs, ...tail.defs],
        instances: [...head.instances, ...tail.instances],
        entry,
        links: [...head.links, ...tail.links, ...extraLinks],
      },
      reg,
    ),
    reg,
  );
}

/** Both Magics cast side by side, splitting budget alpha : (1 - alpha). */
export function superpose(a: Magic, b: Magic, alpha: number, reg: LexiconRegistry): Magic {
  const A = projectMagic(a, reg);
  const B = projectMagic(b, reg);
  const t = clamp(finiteOr(alpha, 0.5), 0, 1);
  return combineMagics(A, B, reg, [...A.entry.map((e) => e * t), ...B.entry.map((e) => e * (1 - t))], []);
}

/** Wire Magic `b` onto an open port of instance `from.instance` of Magic `a`. */
export function attach(a: Magic, from: { instance: number; port: number }, b: Magic, reg: LexiconRegistry, weight = 1): Magic {
  const A = projectMagic(a, reg);
  if (!Number.isInteger(from.instance) || from.instance < 0 || from.instance >= A.instances.length) {
    throw new RangeError(`attach: there is no instance ${from.instance}`);
  }
  const def = A.defs[A.instances[from.instance]!.spell]!;
  if (!portsOf(def).some((p) => p.port === from.port)) {
    throw new RangeError(`attach: instance ${from.instance} has no port ${from.port}`);
  }
  const B = projectMagic(b, reg);
  const instShift = A.instances.length;
  const feeds = B.entry
    .map((e, i): Link => ({ from, to: i + instShift, weight: weight * e }))
    .filter((l) => l.weight > 0);
  return combineMagics(A, B, reg, [...A.entry, ...B.instances.map(() => 0)], feeds);
}

/** Add one forward link from `(from.instance, from.port)` to later instance `to`. */
export function wire(m: Magic, from: { instance: number; port: number }, to: number, reg: LexiconRegistry, weight = 1): Magic {
  const M = projectMagic(m, reg);
  const n = M.instances.length;
  const exists = (i: number): boolean => Number.isInteger(i) && i >= 0 && i < n;
  if (!exists(from.instance)) throw new RangeError(`wire: there is no instance ${from.instance}`);
  if (!exists(to)) throw new RangeError(`wire: there is no instance ${to}`);
  const def = M.defs[M.instances[from.instance]!.spell]!;
  if (!portsOf(def).some((p) => p.port === from.port)) throw new RangeError(`wire: instance ${from.instance} has no port ${from.port}`);
  if (to <= from.instance) throw new RangeError(`wire: links point to later instances, and ${to} is not after ${from.instance}`);
  return pin(projectMagic({ ...M, links: [...M.links, { from: { instance: from.instance, port: from.port }, to, weight }] }, reg), reg);
}

/**
 * Instantiate an existing definition `defIndex` of Magic `m` one more time (sharing the definition
 * in `m.defs` without duplicating it), optionally with entry weight and join/window config.
 */
export function instantiateDef(
  m: Magic,
  defIndex: number,
  reg: LexiconRegistry,
  opts: { entry?: number; join?: 'each' | 'all'; window?: number } = {},
): Magic {
  const M = projectMagic(m, reg);
  if (!Number.isInteger(defIndex) || defIndex < 0 || defIndex >= M.defs.length) {
    throw new RangeError(`instantiateDef: there is no def ${defIndex}`);
  }
  return pin(
    projectMagic(
      {
        ...M,
        instances: [...M.instances, { spell: defIndex, join: opts.join ?? 'each', window: opts.window ?? 1 }],
        entry: [...M.entry, opts.entry ?? 0],
      },
      reg,
    ),
    reg,
  );
}
