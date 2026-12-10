/**
 * The composed examples (examples/composed.ts): graphs of spells deeper, wider, and more
 * reusable than a single bounded 8-node Flow DAG Spell, built only with composition operators,
 * running across all 8 worlds (6 spatial + 2 0D).
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { defLexicon, validateMagic } from '../src/format/magic.ts';
import { SPELL_NODES } from '../src/format/spec.ts';
import type { Magic } from '../src/format/types.ts';
import { COMPOSED, composedMagic } from '../examples/composed.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { allScenes } from '../worlds/scenes.ts';
import { runSafely } from './helpers.ts';

const reg = makeRegistry();
const built = (id: string): Magic => canonicalizeMagic(composedMagic(id, reg), reg);

/** The longest chain of links across instances in a DAG Magic. */
function depth(m: Magic): number {
  const d = m.instances.map(() => 0);
  // Relax up to instances.length times (DAG-safe regardless of index order)
  for (let pass = 0; pass < m.instances.length; pass++) {
    let changed = false;
    for (const l of m.links) {
      if (d[l.from.instance]! + 1 > d[l.to]!) {
        d[l.to] = d[l.from.instance]! + 1;
        changed = true;
      }
    }
    if (!changed) break;
  }
  return Math.max(0, ...d);
}

describe('composed magic (ogmr/0.8): non-collapsible Magic graphs over reusable SpellDefs', () => {
  it('every example is strictly valid, and no instance is pruned away', () => {
    for (const c of COMPOSED) {
      const m = composedMagic(c.id, reg);
      assert.deepEqual(validateMagic(m, reg), [], c.id);
      assert.equal(canonicalizeMagic(m, reg).instances.length, m.instances.length, `${c.id}: every instance acts`);
    }
  });

  it('shapes & SpellDef reuse: 12-deep chain, 13-instance tree, 1-def fractal, fan-in join, 3-family chain', () => {
    const chain = built('zigzag-chain');
    assert.equal(chain.instances.length, 12);
    assert.equal(depth(chain), 11);
    assert.ok(depth(chain) > SPELL_NODES, 'deeper than a single 8-node Spell may be');
    assert.ok(chain.defs.length <= 5, `deduplicated defs (${chain.defs.length})`);

    const tree = built('cascade');
    assert.deepEqual([tree.instances.length, tree.links.length, depth(tree)], [13, 12, 2]);
    assert.ok(tree.defs.length <= 6, `deduplicated defs (${tree.defs.length})`);

    const rawFractal = composedMagic('fractal-reuse', reg);
    assert.equal(rawFractal.defs.length, 1, 'authored with 1 shared SpellDef reused across 7 instances');
    const fractal = built('fractal-reuse');
    assert.equal(fractal.defs.length, 2, 'canonicalized into 2 shared SpellDefs (internal vs pruned leaf)');
    assert.equal(fractal.instances.length, 7);
    assert.equal(fractal.links.length, 6);
    assert.equal(depth(fractal), 2);

    const pincer = built('pincer');
    const join = pincer.instances.findIndex((x) => x.join === 'all');
    assert.ok(join >= 0);
    assert.equal(pincer.links.filter((l) => l.to === join).length, 2, 'two ports feed the join');

    const ritual = built('three-family-ritual');
    const families = new Set(ritual.defs.map((_d, i) => defLexicon(ritual, i)));
    assert.deepEqual([...families].sort(), ['ogmr.occult', 'ogmr.physical', 'ogmr.social']);

    const payloads = built('generated-payloads');
    assert.equal(payloads.instances.length, 5);
    assert.equal(payloads.links.length, 4);
  });

  it('each runs on all 8 worlds (6 spatial + 2 0D): terminates, conserves flux, no adapter errors; pincer joins once', () => {
    for (const c of COMPOSED) {
      const m = composedMagic(c.id, reg);
      for (const s of allScenes()) {
        const r = runSafely(s, reg, m, 20);
        const at = `${c.id}@${s.name}`;
        assert.equal(r.error, null, at);
        assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, at);
        const arrivals = r.events.filter((e) => e.type === 'arrive');
        const hasRepeat = m.defs.some((d) => d.nodes.some((n) => n.role === 'gate' || (n.role === 'propagate' && n.count > 1)));
        if (hasRepeat) {
          assert.ok(arrivals.length >= 1, `${at}: links carry flux`);
        } else {
          assert.equal(arrivals.length, m.links.length, `${at}: every link carries flux once`);
        }
        assert.ok(arrivals.every((e) => e.from !== undefined), `${at}: arrivals name their port`);
        if (c.id === 'pincer') assert.equal(r.events.filter((e) => e.type === 'join').length, 1, at);
        if (c.id === 'multi-wave-resonance') assert.ok(r.events.filter((e) => e.type === 'join').length >= 3, `${at}: multi-wave join fires repeatedly`);
        if (c.id === 'quad-family-convergence') assert.equal(r.events.filter((e) => e.type === 'join').length, 1, `${at}: 4-family diamond joins once`);
        s.dispose?.();
      }
    }
  });
});
