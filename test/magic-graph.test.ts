/**
 * The performable Magic is an unbounded graph of bounded 8-node Flow DAG SpellDefs:
 * any number of instances, any chain depth, any fan-out or fan-in, with shared `defs`.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ch, edge, emit, inst, leafSpell, link, magic, port, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { sample } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { attach, single, superpose } from '../src/format/compose.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import type { Magic, PortNode } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { firebolt, ward } from '../fixtures/spells.ts';
import { motion } from '../kits/physical-carriers.ts';
import { ReferenceAdapter } from '../kits/reference.ts';
import { makeSpatialLocus, spatial, type SpatialLocus } from '../kits/spatial.ts';
import { allScenes } from '../worlds/scenes.ts';
import { runSafely } from './helpers.ts';

const reg = makeRegistry();
const P = (n: string) => `ogmr.physical:${n}`;

const hop = () =>
  spell(
    [propagate({ duration: 0.05, scope: spatial.ballistic({ speed: 4 }), modifiers: [motion.gravity(0)] }), port(0)],
    [edge(0, 'end', 1, 1)],
  );
const burst = (concept = 'kinetic') => leafSpell(emit({ scope: spatial.sphere(1, 1), channels: [ch(P(concept), 1)] }));

function perform(m: unknown, seconds = 30, budget = 1000) {
  const events: PerformerEvent<SpatialLocus>[] = [];
  const ad = new ReferenceAdapter();
  const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
  const run = p.perform(m, { locus: makeSpatialLocus([0, 0, 1], [1, 0, 0], [0, 0, 1], 3), budget });
  for (let t = 0; t < seconds && !run.done; t += 1 / 30) {
    p.tick(1 / 30);
    ad.step(1 / 30);
  }
  return { run, events };
}

describe('the magic layer has no structural limits', () => {
  it('a chain of 60 instances sharing 2 defs: flux flows hop by hop to the end', () => {
    const n = 60;
    const m = magic('ogmr.physical', [hop(), burst()], {
      instances: [...Array.from({ length: n - 1 }, () => inst(0)), inst(1)],
      entry: [1, ...Array.from({ length: n - 1 }, () => 0)],
      links: Array.from({ length: n - 1 }, (_, i) => link(i, 0, i + 1)),
    });
    const c = canonicalizeMagic(m, reg);
    assert.equal(c.instances.length, n);
    assert.equal(c.defs.length, 2, 'shared SpellDefs stay deduplicated');
    assert.deepEqual(validateMagic(c, reg), []);
    const { run, events } = perform(c);
    assert.ok(run.done && run.maxImbalance < 1e-9);
    assert.equal(events.filter((e) => e.type === 'arrive').length, n - 1);
    assert.ok(run.ledger.totalDelivered > 0);
  });

  it('one port fanned out to 150 instances: port link weights cap at 1 in total', () => {
    const n = 150;
    const m = magic('ogmr.physical', [hop(), burst()], {
      instances: [inst(0), ...Array.from({ length: n }, () => inst(1))],
      entry: [1, ...Array.from({ length: n }, () => 0)],
      links: Array.from({ length: n }, (_, k) => link(0, 0, k + 1, 0.01)),
    });
    const p = projectMagic(m, reg);
    assert.equal(p.links.length, n);
    assert.ok(Math.abs(p.links.reduce((a, l) => a + l.weight, 0) - 1) < 1e-9);
    const { run, events } = perform(m);
    assert.equal(events.filter((e) => e.type === 'arrive').length, n);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it("fan-in of 40 links into an 'all' join fires once, with all flux pooled", () => {
    const n = 40;
    const m = magic('ogmr.physical', [hop(), burst()], {
      instances: [...Array.from({ length: n }, () => inst(0)), inst(1, 'all', 2)],
      entry: [...Array.from({ length: n }, () => 1 / n), 0],
      links: Array.from({ length: n }, (_, i) => link(i, 0, n)),
    });
    const { run, events } = perform(m);
    assert.equal(events.filter((e) => e.type === 'join').length, 1);
    assert.equal(events.filter((e) => e.type === 'arrive').length, n);
    assert.ok(run.done && run.maxImbalance < 1e-9);
  });

  it('projection keeps any number of instances (500 here)', () => {
    const m = magic('ogmr.physical', [burst()], {
      instances: Array.from({ length: 500 }, () => inst(0)),
      entry: Array.from({ length: 500 }, () => 1 / 500),
    });
    assert.equal(projectMagic(m, reg).instances.length, 500);
    assert.equal(canonicalizeMagic(m, reg).instances.length, 500);
  });

  it('runtime limits bound a run by dissipating, never by refusing the structure', () => {
    const n = 300;
    const m = magic('ogmr.physical', [hop(), burst()], {
      instances: [inst(0), ...Array.from({ length: n }, () => inst(1))],
      entry: [1, ...Array.from({ length: n }, () => 0)],
      links: Array.from({ length: n }, (_, k) => link(0, 0, k + 1, 1 / n)),
    });
    const ad = new ReferenceAdapter();
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad, limits: { maxActivationsPerTick: 100 } });
    const run = p.perform(m, { locus: makeSpatialLocus([0, 0, 1], [1, 0, 0], [0, 0, 1], 3), budget: 1000 });
    for (let t = 0; t < 5 && !run.done; t += 1 / 30) {
      p.tick(1 / 30);
      ad.step(1 / 30);
    }
    assert.ok(run.done && run.maxImbalance < 1e-9);
    assert.ok(run.stats.limitHits > 0 && (run.ledger.dissipated.get('limit:activations') ?? 0) > 0);
  });
});

describe('links and ports', () => {
  it('links leave existing ports and point forward; bad links dropped by projection and reported by validation', () => {
    const m = magic('ogmr.physical', [hop(), burst(), burst()], {
      instances: [inst(0), inst(1), inst(2)],
      entry: [1, 0, 0],
      links: [link(0, 0, 1, 0.5), link(0, 3, 2), link(1, 0, 2), link(2, 0, 0), link(0, 0, 0)],
    });
    assert.deepEqual(projectMagic(m, reg).links, [link(0, 0, 1, 0.5)]);
    assert.ok(validateMagic(m, reg).some((e) => e.includes('later instance')));
  });

  it('canonical ports follow node order, and links follow their ports through canonical sorting', () => {
    const root = spell(
      [
        propagate({ duration: 0.05, scope: spatial.ballistic({ speed: 4 }) }),
        port(5, 0.2),
        port(2, 0.1),
      ],
      [edge(0, 'end', 1, 0.5), edge(0, 'end', 2, 0.5)],
    );
    const m = magic('ogmr.physical', [root, burst('heat'), burst('kinetic')], {
      instances: [inst(0), inst(1), inst(2)],
      entry: [1, 0, 0],
      links: [link(0, 5, 1), link(0, 2, 2)],
    });
    const c = canonicalizeMagic(m, reg);
    const d0 = c.defs[c.instances[0]!.spell]!;
    const ports = d0.nodes.filter((n): n is PortNode => n.role === 'port');
    assert.deepEqual(ports.map((p) => [p.onset, p.port]), [[0.1, 0], [0.2, 1]]);
    const target = (portIdx: number) => {
      const toInst = c.links.find((l) => l.from.port === portIdx)!.to;
      return c.defs[c.instances[toInst]!.spell]!.nodes[0]!;
    };
    const t0 = target(0);
    const t1 = target(1);
    assert.ok(t0.role === 'emit' && t0.channels[0]!.concept === P('kinetic'));
    assert.ok(t1.role === 'emit' && t1.channels[0]!.concept === P('heat'));
  });
});

describe('composition is not codec generation', () => {
  const codec = new TensorCodec(new ConceptSpace(reg, 'ogmr.physical'));

  it('superpose places two magics side by side with no cap on instances', () => {
    let m: Magic = firebolt;
    for (let k = 0; k < 12; k++) m = superpose(m, k % 2 ? firebolt : ward, 0.5, reg);
    assert.equal(m.instances.length, 20);
    assert.deepEqual(validateMagic(m, reg), []);
  });

  it('attach wires generated spells onto open ports, growing a deep graph that runs on all 8 worlds', () => {
    const rng = new Rng(5);
    let m = single('ogmr.physical', hop(), reg);
    let tip = { instance: 0, port: 0 };
    for (let depth = 0; depth < 25; depth++) {
      m = attach(m, tip, single('ogmr.physical', hop(), reg), reg);
      tip = { instance: m.instances.length - 1, port: 0 };
    }
    m = attach(m, tip, single('ogmr.physical', codec.decode(sample(codec.size, 1, rng), 'ogmr.physical'), reg), reg);
    assert.ok(m.instances.length >= 26, `${m.instances.length} instances`);
    assert.deepEqual(validateMagic(m, reg), []);
    for (const s of allScenes()) {
      const r = runSafely(s, reg, m, 20);
      assert.ok(r.error === null && r.run.done && r.run.maxImbalance < 1e-9, s.name);
      s.dispose?.();
    }
  });
});
