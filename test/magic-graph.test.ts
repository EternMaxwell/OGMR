/**
 * The performable magic is a graph of bounded spells with no structural limits of its own: any
 * number of spells, any chain depth, any fan-out or fan-in. Codecs generate single spells; wiring
 * them is composition. Runs stay finite through acyclicity, the energy quantum and runtime limits.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { carrier, ch, emit, link, magic, relay, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { sample } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { attach, single, superpose } from '../src/format/compose.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import type { Magic, SpellNode } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { ReferenceAdapter } from '../src/performer/reference.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { firebolt, ward } from '../fixtures/spells.ts';
import { allScenes } from '../worlds/scenes.ts';
import { runSafely } from './helpers.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;
/** A short hop that passes everything on at its end, through port 0. */
const hop = () => spell(carrier({ speed: 4, duration: 0.05, children: [relay([], { when: 'end', port: 0 })], modifiers: [motion.gravity(0)] }));
const burst = (concept = 'kinetic') => spell(emit({ radius: 1, channels: [ch(P(concept), 1)] }));

function perform(m: unknown, seconds = 30, budget = 1000) {
  const events: PerformerEvent[] = [];
  const ad = new ReferenceAdapter();
  const p = new Performer({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
  const run = p.perform(m, { origin: [0, 0, 1], forward: [1, 0, 0], normal: [0, 0, 1], budget });
  for (let t = 0; t < seconds && !run.done; t += 1 / 30) {
    p.tick(1 / 30);
    ad.step(1 / 30);
  }
  return { run, events };
}

describe('the magic has no structural limits', () => {
  it('a chain of 60 spells: energy flows hop by hop to the last one', () => {
    const n = 60;
    const m = magic('ogmr.physical', [...Array.from({ length: n - 1 }, hop), burst()], [1, ...Array.from({ length: n - 1 }, () => 0)], Array.from({ length: n - 1 }, (_, i) => link(i, 0, i + 1)));
    const c = canonicalizeMagic(m, reg);
    assert.equal(c.spells.length, n);
    assert.deepEqual(validateMagic(c, reg), []);
    const { run, events } = perform(c);
    assert.ok(run.done && run.maxImbalance < 1e-9);
    assert.equal(events.filter((e) => e.type === 'arrive').length, n - 1, 'every hop arrives');
    assert.ok(run.ledger.totalDelivered > 0, 'the far end delivers');
  });

  it('one port fanned out to 150 spells: each gets its link weight, and the port caps at 1 in total', () => {
    const n = 150;
    const m = magic('ogmr.physical', [hop(), ...Array.from({ length: n }, () => burst())], [1, ...Array.from({ length: n }, () => 0)], Array.from({ length: n }, (_, k) => link(0, 0, k + 1, 0.01)));
    const p = projectMagic(m, reg);
    assert.equal(p.links.length, n);
    assert.ok(Math.abs(p.links.reduce((a, l) => a + l.weight, 0) - 1) < 1e-9, '150 x 0.01 caps to 1');
    const { run, events } = perform(m);
    assert.equal(events.filter((e) => e.type === 'arrive').length, n);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it("fan-in of 40 links into an 'all' join fires once, with all of it pooled", () => {
    const n = 40;
    const spells = [...Array.from({ length: n }, hop), spell(emit({ radius: 2, channels: [ch(P('kinetic'), 1)] }), { join: 'all', window: 2 })];
    const m = magic('ogmr.physical', spells, [...Array.from({ length: n }, () => 1 / n), 0], Array.from({ length: n }, (_, i) => link(i, 0, n)));
    const { run, events } = perform(m);
    assert.equal(events.filter((e) => e.type === 'join').length, 1);
    assert.equal(events.filter((e) => e.type === 'arrive').length, n);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it('projection keeps any number of spells (500 here)', () => {
    const m = magic('ogmr.physical', Array.from({ length: 500 }, () => burst()), Array.from({ length: 500 }, () => 1 / 500));
    assert.equal(projectMagic(m, reg).spells.length, 500);
    assert.equal(canonicalizeMagic(m, reg).spells.length, 500);
  });

  it('runtime limits still bound a run, by dissipating, never by refusing the structure', () => {
    const n = 300;
    const m = magic('ogmr.physical', [hop(), ...Array.from({ length: n }, () => burst())], [1, ...Array.from({ length: n }, () => 0)], Array.from({ length: n }, (_, k) => link(0, 0, k + 1, 1 / n)));
    const ad = new ReferenceAdapter();
    const p = new Performer({ registry: reg, adapter: ad, limits: { maxActivationsPerTick: 100 } });
    const run = p.perform(m, { origin: [0, 0, 1], forward: [1, 0, 0], normal: [0, 0, 1], budget: 1000 });
    for (let t = 0; t < 5 && !run.done; t += 1 / 30) {
      p.tick(1 / 30);
      ad.step(1 / 30);
    }
    assert.ok(run.done && run.maxImbalance < 1e-9);
    assert.ok(run.stats.limitHits > 0 && (run.ledger.dissipated.get('limit:activations') ?? 0) > 0);
  });
});

describe('links and ports', () => {
  it('links leave existing ports and point forward; the rest is dropped by projection and reported by strict validation', () => {
    const m = {
      ...magic('ogmr.physical', [hop(), burst(), burst()], [1, 0, 0]),
      links: [link(0, 0, 1, 0.5), link(0, 3, 2), link(1, 0, 2), link(2, 0, 0), link(0, 0, 0)],
    };
    assert.deepEqual(projectMagic(m, reg).links, [link(0, 0, 1, 0.5)]);
    assert.ok(validateMagic(m, reg).some((e) => e.includes('later spell')));
  });

  it('inline relay targets are authoring shorthand: projection turns them into links', () => {
    const m = magic('ogmr.physical', [spell(carrier({ speed: 4, duration: 0.05, children: [relay([{ spell: 1, weight: 0.4 }, { spell: 2, weight: 0.6 }], { when: 'end' })] })), burst(), burst('heat')], [1, 0, 0]);
    assert.deepEqual(projectMagic(m, reg).links, [link(0, 0, 1, 0.4), link(0, 0, 2, 0.6)]);
    assert.ok(validateMagic(m, reg).some((e) => e.includes('shorthand')));
    assert.deepEqual(validateMagic(canonicalizeMagic(m, reg), reg), []);
  });

  it('canonical ports follow slot order, and links follow their ports through sibling sorting', () => {
    // Two relays authored as ports 5 (onset 0.2) and 2 (onset 0.1): sorting puts the onset-0.1 relay first.
    const root = carrier({ speed: 4, duration: 0.05, children: [relay([], { when: 'end', onset: 0.2, port: 5 }), relay([], { when: 'end', onset: 0.1, port: 2 })] });
    const m = magic('ogmr.physical', [spell(root), burst('heat'), burst('kinetic')], [1, 0, 0], [link(0, 5, 1), link(0, 2, 2)]);
    const c = canonicalizeMagic(m, reg);
    const kids = (c.spells[0]!.root as Extract<SpellNode, { role: 'carrier' }>).children as Array<Extract<SpellNode, { role: 'relay' }>>;
    assert.deepEqual(kids.map((k) => [k.onset, k.port]), [[0.1, 0], [0.2, 1]]);
    // The onset-0.1 relay (once port 2) still feeds the kinetic burst; the onset-0.2 one the heat burst.
    const target = (port: number) => c.spells[c.links.find((l) => l.from.port === port)!.to]!.root as Extract<SpellNode, { role: 'emit' }>;
    assert.equal(target(0).channels[0]!.concept, P('kinetic'));
    assert.equal(target(1).channels[0]!.concept, P('heat'));
  });
});

describe('composition is not codec generation', () => {
  const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));

  it('superpose places two magics side by side, with no cap on the result', () => {
    let m: Magic = firebolt;
    for (let k = 0; k < 12; k++) m = superpose(m, k % 2 ? firebolt : ward, 0.5, reg);
    assert.equal(m.spells.length, 13);
    assert.deepEqual(validateMagic(m, reg), []);
  });

  it('attach wires generated spells onto open ports, growing a graph deeper than any spell', () => {
    const rng = new Rng(5);
    // A trigger spell decoded by the codec stands in for a generated one; its port is open.
    let m = single('ogmr.physical', hop());
    let tip = { spell: 0, port: 0 };
    for (let depth = 0; depth < 25; depth++) {
      m = attach(m, tip, single('ogmr.physical', hop()), reg);
      tip = { spell: m.spells.length - 1, port: 0 };
    }
    m = attach(m, tip, single('ogmr.physical', codec.decode(sample(codec.size, 1, rng), 'ogmr.physical')), reg);
    assert.ok(m.spells.length >= 26, `${m.spells.length} spells`);
    assert.deepEqual(validateMagic(m, reg), []);
    for (const s of allScenes()) {
      const r = runSafely(s, reg, m, 20);
      assert.ok(r.error === null && r.run.done && r.run.maxImbalance < 1e-9, s.name);
      s.dispose?.();
    }
  });
});
