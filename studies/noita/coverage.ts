/**
 * Coverage of the Noita spell catalogue by OGMR, today and under candidate extensions.
 *
 *   node studies/noita/coverage.ts
 *
 * Classes:
 *   E   expressible faithfully (Er: with the root lexicon only; Ed: with declared game concepts)
 *   A   expressible approximately (a recognisable but lossy rendering)
 *   G   not expressible: needs a feature OGMR lacks
 *   H   host / wand level: resolved by the host's wand compiler before OGMR sees the magic
 *   P   presentation only (out of scope by design)
 *   U   unknown mechanic
 */
import { CATALOGUE, SPELL_TYPES, STATED_COUNTS, type SpellType } from './catalogue.ts';

export const GAPS = ['contact', 'bounce', 'pierce', 'steer', 'accel', 'grow', 'path', 'caster', 'interact', 'motion', 'target', 'cap', 'shape', 'random'] as const;
export type Gap = (typeof GAPS)[number];
/** Approximations no extension in the scenarios removes. Shape and randomness left this list in 0.7. */
const PERMANENT: string[] = [];
export type Cls = 'Er' | 'Ed' | 'A' | 'G' | 'H' | 'P' | 'U';

export interface Spell {
  type: SpellType;
  name: string;
  tags: string[];
}

export function spells(): Spell[] {
  return SPELL_TYPES.flatMap((type) =>
    CATALOGUE[type].map((line) => {
      const [name, tags] = line.split('|') as [string, string];
      return { type, name, tags: tags.split(/\s+/).filter(Boolean) };
    }),
  );
}

export function classify(s: Spell, adopted: ReadonlySet<Gap>): Cls {
  const t = new Set(s.tags);
  if (t.has('unknown')) return 'U';
  if (t.size === 1 && t.has('pres')) return 'P';
  const bare = s.tags.map((x) => x.replace(/~$/, ''));
  if (bare.includes('host') && bare.every((x) => x === 'host' || x === 'random')) return 'H';
  const gaps = s.tags.filter((x) => (GAPS as readonly string[]).includes(x.replace(/~$/, '')));
  const missing = gaps.filter((x) => !adopted.has(x.replace(/~$/, '') as Gap));
  if (missing.some((x) => !x.endsWith('~'))) return 'G';
  if (missing.length || s.tags.some((x) => PERMANENT.includes(x.replace(/~$/, '')))) return 'A';
  return t.has('declare') ? 'Ed' : 'Er';
}

/** Extension bundles, cumulative (see the study, section 3). */
export const SCENARIOS: Array<{ name: string; adds: Gap[] }> = [
  { name: 'OGMR 0.2', adds: [] },
  { name: 'OGMR 0.3, any world', adds: ['contact', 'bounce', 'pierce', 'accel', 'grow'] },
  { name: '+ worlds that locate and report struck bodies', adds: ['steer', 'target'] },
  { name: '+ native-carrier worlds (carrier modifiers)', adds: ['path', 'caster', 'interact', 'motion'] },
  { name: 'OGMR 0.5: magic without structural limits', adds: ['cap'] },
  // 0.7 thinned the format: carrier physics became concepts worlds realise (the rows above still hold
  // where a world realises them), and shapes and randomness became concepts lexicons declare.
  { name: 'OGMR 0.7: + declared shapes, world-drawn randomness', adds: ['shape', 'random'] },
];

export function coverage(): { total: number; rows: Array<{ scenario: string; counts: Record<Cls, number> }>; perType: Record<string, Record<Cls, number>>; marginal: Record<Gap, number> } {
  const all = spells();
  const zero = (): Record<Cls, number> => ({ Er: 0, Ed: 0, A: 0, G: 0, H: 0, P: 0, U: 0 });
  const adopted = new Set<Gap>();
  const rows = SCENARIOS.map((sc) => {
    sc.adds.forEach((g) => adopted.add(g));
    const counts = zero();
    for (const s of all) counts[classify(s, adopted)]++;
    return { scenario: sc.name, counts };
  });
  const perType: Record<string, Record<Cls, number>> = {};
  for (const s of all) (perType[s.type] ??= zero())[classify(s, new Set())]++;
  const marginal = Object.fromEntries(
    GAPS.map((g) => [g, all.filter((s) => classify(s, new Set()) !== 'Er' && classify(s, new Set()) !== 'Ed' && ['Er', 'Ed'].includes(classify(s, new Set([g])))).length]),
  ) as Record<Gap, number>;
  return { total: all.length, rows, perType, marginal };
}

if (import.meta.main) {
  const all = spells();
  for (const type of SPELL_TYPES) {
    const n = all.filter((s) => s.type === type).length;
    if (n !== STATED_COUNTS[type]) throw new Error(`${type}: catalogue has ${n}, the page states ${STATED_COUNTS[type]}`);
  }
  const c = coverage();
  const pct = (x: number): string => `${x} (${((100 * x) / c.total).toFixed(1)}%)`;
  console.log(`Noita spells: ${c.total}, catalogue complete against the page's per-type counts.\n`);
  console.table(Object.fromEntries(c.rows.map((r) => [r.scenario, { ...r.counts, 'E total': pct(r.counts.Er + r.counts.Ed), 'E+A+H': pct(r.counts.Er + r.counts.Ed + r.counts.A + r.counts.H) }])));
  console.log('\nToday, by spell type:');
  console.table(c.perType);
  console.log('\nSpells each single extension would make faithful (from today):');
  console.table(c.marginal);
}
