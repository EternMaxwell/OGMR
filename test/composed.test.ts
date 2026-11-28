/**
 * The composed examples (examples/composed.ts): graphs of spells deeper and wider than a spell may be,
 * built only with composition operators, each running on every world.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { validateMagic } from '../src/format/magic.ts';
import { SPELL_DEPTH } from '../src/format/spec.ts';
import type { Magic } from '../src/format/types.ts';
import { COMPOSED, composedMagic } from '../examples/composed.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { allScenes } from '../worlds/scenes.ts';
import { runSafely } from './helpers.ts';

const reg = makeRegistry();
const built = (id: string): Magic => canonicalizeMagic(composedMagic(id, reg), reg);

/** The longest chain of links. */
function depth(m: Magic): number {
  const d = m.spells.map(() => 0);
  for (const l of [...m.links].sort((a, b) => a.from.spell - b.from.spell)) d[l.to] = Math.max(d[l.to]!, d[l.from.spell]! + 1);
  return Math.max(0, ...d);
}

describe('composed magic: graphs of spells beyond any one spell', () => {
  it('every example is strictly valid, and nothing in it is pruned away', () => {
    for (const c of COMPOSED) {
      const m = composedMagic(c.id, reg);
      assert.deepEqual(validateMagic(m, reg), [], c.id);
      assert.equal(canonicalizeMagic(m, reg).spells.length, m.spells.length, `${c.id}: every spell acts`);
    }
  });

  it('their shapes: a 12-deep chain, a 13-spell tree, a fan-in join, a trigger with 4 generated payloads', () => {
    const chain = built('zigzag-chain');
    assert.equal(chain.spells.length, 12);
    assert.equal(depth(chain), 11);
    assert.ok(depth(chain) > SPELL_DEPTH, 'deeper than a spell may be');
    const tree = built('cascade');
    assert.deepEqual([tree.spells.length, tree.links.length, depth(tree)], [13, 12, 2]);
    const pincer = built('pincer');
    const join = pincer.spells.findIndex((s) => s.join === 'all');
    assert.equal(pincer.links.filter((l) => l.to === join).length, 2, 'two ports feed the join');
    const payloads = built('generated-payloads');
    assert.equal(payloads.spells.length, 5);
    assert.equal(payloads.links.length, 4);
  });

  it('each runs on all six worlds: terminates, conserves energy, no adapter errors; the pincer joins once', () => {
    for (const c of COMPOSED) {
      const m = composedMagic(c.id, reg);
      for (const s of allScenes()) {
        const r = runSafely(s, reg, m, 16);
        const at = `${c.id}@${s.name}`;
        assert.equal(r.error, null, at);
        assert.ok(r.run.done && r.run.maxImbalance < 1e-9 && r.run.stats.adapterErrors === 0, at);
        assert.equal(r.events.filter((e) => e.type === 'arrive').length, m.links.length, `${at}: every link carries energy once`);
        assert.ok(r.events.filter((e) => e.type === 'arrive').every((e) => e.from !== undefined), `${at}: arrivals name their port`);
        if (c.id === 'pincer') assert.equal(r.events.filter((e) => e.type === 'join').length, 1, at);
        s.dispose?.();
      }
    }
  });
});
