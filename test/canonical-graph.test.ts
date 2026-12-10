/**
 * Canonical form of an `ogmr/0.8` Magic graph (`defs` + `instances` + `links`):
 * independent of instance/def/node/port numbering, deduplicates identical `SpellDef`s,
 * obeys composition laws, and scales linearly.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { ch, edge, emit, inst, leafSpell, link, magic, port, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic, magicHash } from '../src/format/canonical.ts';
import { attach, instantiateDef, single, superpose, wire } from '../src/format/compose.ts';
import { portsOf, validateMagic } from '../src/format/magic.ts';
import type { Link, Magic, Spell } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { canonicalJson } from '../src/util/hash.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { SHAPES } from '../bench/scale.ts';
import { motion } from '../kits/physical-carriers.ts';
import { ReferenceAdapter } from '../kits/reference.ts';
import { makeSpatialLocus, spatial, type SpatialLocus } from '../kits/spatial.ts';

const reg = makeRegistry();
const LEX = 'ogmr.physical';
const P = (n: string) => `${LEX}:${n}`;

const hop = (ports = 1, ev: 'start' | 'end' = 'end'): Spell =>
  spell(
    [
      propagate({ duration: 0.05, scope: spatial.ballistic({ speed: 4 }), modifiers: [motion.gravity(0)] }),
      ...Array.from({ length: ports }, (_, k) => port(k)),
    ],
    Array.from({ length: ports }, (_, k) => edge(0, ev, k + 1, 1 / ports)),
  );
const burst = (concept = 'kinetic'): Spell => leafSpell(emit({ scope: spatial.sphere(1, 1), channels: [ch(P(concept), 1)] }));
const twins = (): Spell =>
  spell(
    [
      propagate({ duration: 0.05, scope: spatial.ballistic({ speed: 4 }) }),
      propagate({ duration: 0.05, scope: spatial.ballistic({ speed: 2 }) }),
      propagate({ duration: 0.05, scope: spatial.ballistic({ speed: 2 }) }),
      port(0),
      port(1),
    ],
    [edge(0, 'end', 1, 0.5), edge(0, 'end', 2, 0.5), edge(1, 'end', 3, 1), edge(2, 'end', 4, 1)],
  );

const KINDS: Array<{ def: () => Spell; join: 'each' | 'all' }> = [
  { def: () => burst(), join: 'each' },
  { def: () => hop(), join: 'each' },
  { def: () => hop(2), join: 'each' },
  { def: twins, join: 'each' },
  { def: () => burst('kinetic'), join: 'all' },
  { def: () => hop(3), join: 'each' },
  { def: () => hop(1, 'start'), join: 'each' },
  { def: () => burst('heat'), join: 'all' },
];

const same = (a: Magic, b: Magic): boolean => canonicalJson(canonicalizeMagic(a, reg)) === canonicalJson(canonicalizeMagic(b, reg));

function randomMagic(rng: Rng, kinds: number, maxInsts = 32): Magic {
  const n = 2 + rng.int(maxInsts - 1);
  const defs: Spell[] = [];
  const instances = Array.from({ length: n }, (_, i) => {
    const k = KINDS[rng.int(kinds)]!;
    defs.push(k.def());
    return inst(i, k.join, 1);
  });
  const entry = instances.map((_, i) => (i === 0 || rng.next() < 0.3 ? [0.5, 1][rng.int(2)]! : 0));
  const links: Link[] = [];
  instances.forEach((ins, i) => {
    for (const p of portsOf(defs[ins.spell]!)) {
      for (let k = rng.int(4); k > 0 && i + 1 < n; k--) {
        links.push(link(i, p.port, i + 1 + rng.int(n - i - 1), [0.25, 0.5][rng.int(2)]!));
      }
    }
  });
  return magic(LEX, defs, { instances, entry, links });
}

/** Relabel an arbitrary Magic: random topological order of instances, shuffled defs, shuffled ports. */
function relabel(m: Magic, rng: Rng): Magic {
  const n = m.instances.length;
  const indeg = new Array<number>(n).fill(0);
  for (const l of m.links) indeg[l.to]!++;
  const ready = [...Array(n).keys()].filter((i) => indeg[i] === 0);
  const order: number[] = [];
  while (ready.length) {
    const i = ready.splice(rng.int(ready.length), 1)[0]!;
    order.push(i);
    for (const l of m.links) if (l.from.instance === i && --indeg[l.to]! === 0) ready.push(l.to);
  }
  const pos = new Map(order.map((o, k) => [o, k]));
  const shuffle = <T>(xs: T[]): void => {
    for (let k = xs.length - 1; k > 0; k--) {
      const j = rng.int(k + 1);
      [xs[k], xs[j]] = [xs[j]!, xs[k]!];
    }
  };
  const ports = new Map<string, number>();
  // Give each instance its own copy of its def with shuffled ports to stress defs deduplication too!
  const newDefs: Spell[] = [];
  const newInstances = order.map((oldIdx, newIdx) => {
    const oldInst = m.instances[oldIdx]!;
    const d = structuredClone(m.defs[oldInst.spell]!);
    const ps = portsOf(d);
    const perm = ps.map((_, k) => k);
    shuffle(perm);
    ps.forEach((p, k) => {
      ports.set(`${oldIdx}:${p.port}`, perm[k]!);
      p.port = perm[k]!;
    });
    newDefs.push(d);
    return { ...oldInst, spell: newIdx };
  });
  return {
    ...m,
    defs: newDefs,
    instances: newInstances,
    entry: order.map((i) => m.entry[i]!),
    links: m.links.map((l) => ({
      from: { instance: pos.get(l.from.instance)!, port: ports.get(`${l.from.instance}:${l.from.port}`)! },
      to: pos.get(l.to)!,
      weight: l.weight,
    })),
  };
}

function perform(m: unknown): { delivered: Record<string, number>; events: Record<string, number>; done: boolean; imbalance: number } {
  const events: PerformerEvent<SpatialLocus>[] = [];
  const ad = new ReferenceAdapter();
  const p = new Performer<SpatialLocus>({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
  const run = p.perform(m, { locus: makeSpatialLocus([0, 0, 1], [1, 0, 0], [0, 0, 1], 3), budget: 1000 });
  for (let t = 0; t < 30 && !run.done; t += 1 / 30) {
    p.tick(1 / 30);
    ad.step(1 / 30);
  }
  const count: Record<string, number> = {};
  for (const e of events) count[e.type] = (count[e.type] ?? 0) + 1;
  const delivered = Object.fromEntries([...run.ledger.delivered].map(([k, v]) => [k, Number(v.toPrecision(9))]));
  return { delivered, events: count, done: run.done, imbalance: run.maxImbalance };
}

describe('the canonical form is independent of numbering and deduplicates defs', () => {
  it('random graphs renumbered and un-deduplicated at random canonicalise identically', () => {
    for (const kinds of [8, 5, 3]) {
      const rng = new Rng(100 + kinds);
      for (let t = 0; t < 150; t++) {
        const m = randomMagic(rng, kinds);
        const c = canonicalizeMagic(m, reg);
        assert.equal(canonicalJson(canonicalizeMagic(relabel(m, rng), reg)), canonicalJson(c), `kinds ${kinds}, trial ${t}`);
        assert.equal(canonicalJson(canonicalizeMagic(c, reg)), canonicalJson(c), 'idempotent');
        assert.deepEqual(validateMagic(c, reg), []);
      }
    }
  });

  it('deduplicates identical SpellDefs automatically while preserving distinct instances', () => {
    const dup = magic(LEX, [burst('heat'), burst('heat'), burst('heat')], {
      instances: [inst(0), inst(1), inst(2)],
      entry: [0.3, 0.3, 0.4],
    });
    const shared = magic(LEX, [burst('heat')], {
      instances: [inst(0), inst(0), inst(0)],
      entry: [0.3, 0.3, 0.4],
    });
    const c = canonicalizeMagic(dup, reg);
    assert.equal(c.defs.length, 1);
    assert.equal(c.instances.length, 3);
    assert.equal(magicHash(c), magicHash(canonicalizeMagic(shared, reg)));
  });

  it('identical ports are numbered by what they are wired to, not authored order', () => {
    const a = magic(LEX, [hop(2), burst('heat'), burst('kinetic')], {
      instances: [inst(0), inst(1), inst(2)], entry: [1, 0, 0], links: [link(0, 0, 1), link(0, 1, 2)],
    });
    const b = magic(LEX, [hop(2), burst('heat'), burst('kinetic')], {
      instances: [inst(0), inst(1), inst(2)], entry: [1, 0, 0], links: [link(0, 1, 1), link(0, 0, 2)],
    });
    const c = magic(LEX, [hop(2), burst('kinetic'), burst('heat')], {
      instances: [inst(0), inst(1), inst(2)], entry: [1, 0, 0], links: [link(0, 0, 2), link(0, 1, 1)],
    });
    assert.ok(same(a, b));
    assert.ok(same(a, c));
  });

  it('a regular graph WL cannot split still canonicalises deterministically, validly, and performs identically', () => {
    const links: Link[] = [];
    for (let k = 0; k < 4; k++) links.push(link(k, 0, 8 + k, 0.5), link(k, 1, 8 + ((k + 1) % 4), 0.5));
    for (const [a, b] of [[4, 12], [6, 14]] as const) {
      links.push(link(a, 0, b, 0.5), link(a, 1, b + 1, 0.5), link(a + 1, 0, b, 0.5), link(a + 1, 1, b + 1, 0.5));
    }
    const m = magic(LEX, [hop(2), burst('kinetic')], {
      instances: [...Array.from({ length: 8 }, () => inst(0)), ...Array.from({ length: 8 }, () => inst(1, 'all', 1))],
      entry: [...Array<number>(8).fill(1 / 8), ...Array<number>(8).fill(0)],
      links,
    });
    const rng = new Rng(3);
    const base = perform(m);
    assert.ok(base.done && base.imbalance < 1e-9);
    for (let t = 0; t < 20; t++) {
      const c = canonicalizeMagic(relabel(m, rng), reg);
      assert.deepEqual(validateMagic(c, reg), []);
      assert.equal(canonicalJson(canonicalizeMagic(c, reg)), canonicalJson(c));
      assert.deepEqual(perform(c), base);
    }
  });
});

describe('composition laws hold under the canonical form', () => {
  const rng = new Rng(9);
  const pick = (): Magic => canonicalizeMagic(randomMagic(rng, 5, 12), reg);
  const allPorts = (m: Magic): Array<{ instance: number; port: number }> =>
    m.instances.flatMap((ins, i) => portsOf(m.defs[ins.spell]!).map((p) => ({ instance: i, port: p.port })));

  it('superpose commutes and associates', () => {
    for (let t = 0; t < 40; t++) {
      const [a, b, c] = [pick(), pick(), pick()];
      assert.ok(same(superpose(a, b, 0.3, reg), superpose(b, a, 0.7, reg)), 'commutes');
      assert.ok(same(superpose(superpose(a, b, 0.5, reg), c, 2 / 3, reg), superpose(a, superpose(b, c, 0.5, reg), 1 / 3, reg)), 'associates');
    }
  });

  it('attach associates, and attaching to two different ports commutes', () => {
    let checked = 0;
    for (let t = 0; t < 80 && checked < 30; t++) {
      const trigger = single(LEX, hop(2), reg);
      const [b, c] = [pick(), pick()];
      const p0 = { instance: 0, port: 0 };
      const p1 = { instance: 0, port: 1 };
      assert.ok(same(attach(attach(trigger, p0, b, reg), p1, c, reg), attach(attach(trigger, p1, c, reg), p0, b, reg)));
      const bPorts = allPorts(b);
      if (!bPorts.length) continue;
      const q = bPorts[rng.int(bPorts.length)]!;
      const left = attach(attach(trigger, p0, b, reg), { instance: q.instance + 1, port: q.port }, c, reg);
      const right = attach(trigger, p0, attach(b, q, c, reg), reg);
      assert.ok(same(left, right), 'associates');
      checked++;
    }
    assert.ok(checked >= 20);
  });

  it('instantiateDef shares definitions without duplicating defs', () => {
    let m = single(LEX, hop(1), reg);
    m = instantiateDef(m, 0, reg, { entry: 0 });
    m = wire(m, { instance: 0, port: 0 }, 1, reg);
    assert.equal(m.defs.length, 1);
    assert.equal(m.instances.length, 2);
    assert.deepEqual(validateMagic(m, reg), []);
  });

  it('wire builds fan-in, keeps indices, and refuses backward links and missing ports', () => {
    let m = superpose(single(LEX, hop(), reg), single(LEX, hop(), reg), 0.5, reg);
    m = superpose(m, single(LEX, burst('kinetic'), reg, { join: 'all', window: 1 }), 1, reg);
    m = wire(wire(m, { instance: 0, port: 0 }, 2, reg), { instance: 1, port: 0 }, 2, reg);
    const r = perform(m);
    assert.equal(r.events.join, 1);
    assert.equal(m.instances.length, 3);
    assert.throws(() => wire(m, { instance: 0, port: 0 }, 0, reg), /later instances/);
    const chain = attach(single(LEX, hop(), reg), { instance: 0, port: 0 }, single(LEX, hop(), reg), reg);
    assert.throws(() => wire(chain, { instance: 1, port: 0 }, 0, reg), /later instances/);
    assert.throws(() => wire(chain, { instance: 0, port: 4 }, 1, reg), /no port/);
  });
});

describe('the magic layer scales linearly', () => {
  it('prunes a dead 20,000-instance chain in one pass back to nothing', () => {
    const n = 20000;
    const m = magic(LEX, [hop(), { nodes: [], entry: [], edges: [] }], {
      instances: [...Array.from({ length: n - 1 }, () => inst(0)), inst(1)],
      entry: [1, ...Array<number>(n - 1).fill(0)],
      links: Array.from({ length: n - 1 }, (_, i) => link(i, 0, i + 1)),
    });
    const t = performance.now();
    const c = canonicalizeMagic(m, reg);
    assert.equal(c.instances.length, 0);
    assert.equal(c.defs.length, 0);
    assert.ok(performance.now() - t < 2000, `${(performance.now() - t).toFixed(0)} ms`);
  });

  it('canonicalisation time grows linearly with the graph', () => {
    const cost = (n: number): number => {
      const m = SHAPES.layered!(n);
      canonicalizeMagic(m, reg);
      const t = performance.now();
      canonicalizeMagic(m, reg);
      return performance.now() - t;
    };
    const ratio = cost(16000) / Math.max(cost(4000), 1);
    assert.ok(ratio < 8, `4x instances took ${ratio.toFixed(1)}x time`);
  });
});
