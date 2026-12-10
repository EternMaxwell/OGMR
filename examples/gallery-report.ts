/**
 * Runs every gallery use case and every example wand on every test world (spatial + 0D), and
 * prints what each world made of it: share of budget delivered, and into which concepts.
 *
 *   node examples/gallery-report.ts            (tables)
 *   node examples/gallery-report.ts --json     (machine-readable)
 */
import { makeRegistry } from '../fixtures/lexicons.ts';
import { allScenes } from '../worlds/scenes.ts';
import { runSafely } from '../test/helpers.ts';
import { GALLERY } from './gallery.ts';
import { compileWand } from './wand/compiler.ts';
import { WANDS } from './wand/wands.ts';

export interface Cell {
  delivered: number;
  into: string[];
  ok: boolean;
}

export function report(): { worlds: string[]; rows: Array<{ id: string; what: string; kind: 'use case' | 'wand'; cells: Cell[] }> } {
  const reg = makeRegistry();
  const worlds = allScenes().map((s) => {
    s.dispose?.();
    return s.name;
  });
  const items = [
    ...GALLERY.map((g) => ({ id: g.id, what: g.what, kind: 'use case' as const, magic: g.magic, preset: g.preset ?? g.aim })),
    ...WANDS.map((w) => ({ id: `wand:${w.id}`, what: w.shows, kind: 'wand' as const, magic: compileWand(w.cards, w.spellsPerCast).magic, preset: w.aim })),
  ];
  const rows = items.map((it) => ({
    id: it.id,
    what: it.what,
    kind: it.kind,
    cells: allScenes().map((s): Cell => {
      const r = runSafely(s, reg, it.magic, 16, 1 / 20, { ...(it.preset ? { preset: it.preset } : {}) });
      s.dispose?.();
      const b = r.run.ledger.budget || 1;
      const into = [...r.run.ledger.delivered].sort((a, c) => c[1] - a[1]).map(([k]) => k.slice(k.indexOf(':') + 1));
      return {
        delivered: r.run.ledger.totalDelivered / b,
        into,
        ok: r.error === null && r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0,
      };
    }),
  }));
  return { worlds, rows };
}

if (import.meta.main) {
  const r = report();
  if (process.argv.includes('--json')) console.log(JSON.stringify(r, null, 1));
  else {
    for (const kind of ['use case', 'wand'] as const) {
      console.log(`\n${kind === 'use case' ? 'Use cases' : 'Example wands'}: share of the budget each world delivered, and into what`);
      console.table(
        Object.fromEntries(
          r.rows
            .filter((x) => x.kind === kind)
            .map((x) => [
              x.id,
              Object.fromEntries(
                r.worlds.map((w, i) => {
                  const c = x.cells[i]!;
                  return [w, `${c.ok ? '' : '!'}${(100 * c.delivered).toFixed(0)}% ${c.into.slice(0, 2).join('+') || '-'}`];
                }),
              ),
            ]),
        ),
      );
    }
  }
}
