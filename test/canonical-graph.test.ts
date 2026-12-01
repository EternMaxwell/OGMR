/**
 * The canonical form of a magic graph: independent of how spells and ports happen to be numbered
 * (so composition order never changes a magic's hash), and near-linear in the size of the graph
 * (so "no structural limits" is not undone by cost).
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { carrier, ch, emit, link, magic, relay, spell } from '../src/format/build.ts';
import { canonicalizeMagic, magicHash } from '../src/format/canonical.ts';
import { attach, single, superpose, wire } from '../src/format/compose.ts';
import { validateMagic } from '../src/format/magic.ts';
import type { Link, Magic, Spell, SpellNode } from '../src/format/types.ts';
import { Performer, type PerformerEvent } from '../src/performer/performer.ts';
import { ReferenceAdapter } from '../src/performer/reference.ts';
import { canonicalJson } from '../src/util/hash.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { SHAPES } from '../bench/scale.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const reg = makeRegistry();
const LEX = 'ogmr.physical';
const P = (n: string) => `${LEX}:${n}`;
const hop = (ports = 1, when: 'start' | 'end' = 'end'): Spell => spell(carrier({ speed: 4, duration: 0.05, children: Array.from({ length: ports }, () => relay([], { when, share: 1 / ports })), modifiers: [motion.gravity(0)] }));
const burst = (concept = 'kinetic', join: 'each' | 'all' = 'each'): Spell => spell(emit({ radius: 1, channels: [ch(P(concept), 1)] }), { join, window: 1 });
const twins = (): Spell => spell(carrier({ speed: 4, duration: 0.05, children: [carrier({ speed: 2, duration: 0.05, children: [relay([], { when: 'end' })] }), carrier({ speed: 2, duration: 0.05, children: [relay([], { when: 'end' })] })] }));
/** Few kinds of spell, so random graphs are full of identical spells and identical relays. */
const KINDS = [() => burst(), () => hop(), () => hop(2), twins, () => burst('kinetic', 'all'), () => hop(3), () => hop(1, 'start'), () => burst('heat', 'all')];

const same = (a: Magic, b: Magic): boolean => canonicalJson(canonicalizeMagic(a, reg)) === canonicalJson(canonicalizeMagic(b, reg));

function relays(n: SpellNode | null, out: Array<Extract<SpellNode, { role: 'relay' }>> = []): Array<Extract<SpellNode, { role: 'relay' }>> {
  if (!n) return out;
  if (n.role === 'relay') out.push(n);
  if (n.role === 'carrier' || n.role === 'react') n.children.forEach((c) => relays(c, out));
  return out;
}

function randomMagic(rng: Rng, kinds: number, maxSpells = 40): Magic {
  const n = 2 + rng.int(maxSpells - 1);
  const spells = Array.from({ length: n }, () => KINDS[rng.int(kinds)]!());
  spells.forEach((s) => relays(s.root).forEach((r, k) => (r.port = k)));
  const entry = spells.map((_, i) => (i === 0 || rng.next() < 0.3 ? [0.5, 1][rng.int(2)]! : 0));
  const links: Link[] = [];
  spells.forEach((s, i) =>
    relays(s.root).forEach((r) => {
      for (let k = rng.int(4); k > 0 && i + 1 < n; k--) links.push(link(i, r.port, i + 1 + rng.int(n - i - 1), [0.25, 0.5][rng.int(2)]!));
    }),
  );
  return { ...magic(LEX, spells, entry), links };
}

/** The same magic numbered differently: a random topological order, shuffled siblings, shuffled port numbers. */
function relabel(m: Magic, rng: Rng): Magic {
  const n = m.spells.length;
  const indeg = new Array<number>(n).fill(0);
  for (const l of m.links) indeg[l.to]!++;
  const ready = [...Array(n).keys()].filter((i) => indeg[i] === 0);
  const order: number[] = [];
  while (ready.length) {
    const i = ready.splice(rng.int(ready.length), 1)[0]!;
    order.push(i);
    for (const l of m.links) if (l.from.spell === i && --indeg[l.to]! === 0) ready.push(l.to);
  }
  const pos = new Map(order.map((o, k) => [o, k]));
  const ports = new Map<string, number>();
  const shuffle = <T>(xs: T[]): void => {
    for (let k = xs.length - 1; k > 0; k--) {
      const j = rng.int(k + 1);
      [xs[k], xs[j]] = [xs[j]!, xs[k]!];
    }
  };
  const spells = order.map((i) => {
    const s = structuredClone(m.spells[i]!);
    const walk = (x: SpellNode): void => {
      if (x.role === 'carrier' || x.role === 'react') {
        shuffle(x.children);
        x.children.forEach(walk);
      }
    };
    if (s.root) walk(s.root);
    const rs = relays(s.root);
    const perm = rs.map((_, k) => k);
    shuffle(perm);
    rs.forEach((r, k) => {
      ports.set(`${i}:${r.port}`, perm[k]!);
      r.port = perm[k]!;
    });
    return s;
  });
  return {
    ...m,
    entry: order.map((i) => m.entry[i]!),
    spells,
    links: m.links.map((l) => ({ from: { spell: pos.get(l.from.spell)!, port: ports.get(`${l.from.spell}:${l.from.port}`)! }, to: pos.get(l.to)!, weight: l.weight })),
  };
}

function perform(m: unknown): { delivered: Record<string, number>; events: Record<string, number>; done: boolean; imbalance: number } {
  const events: PerformerEvent[] = [];
  const ad = new ReferenceAdapter();
  const p = new Performer({ registry: reg, adapter: ad, onEvent: (e) => events.push(e) });
  const run = p.perform(m, { origin: [0, 0, 1], forward: [1, 0, 0], normal: [0, 0, 1], budget: 1000 });
  for (let t = 0; t < 30 && !run.done; t += 1 / 30) {
    p.tick(1 / 30);
    ad.step(1 / 30);
  }
  const count: Record<string, number> = {};
  for (const e of events) count[e.type] = (count[e.type] ?? 0) + 1;
  const delivered = Object.fromEntries([...run.ledger.delivered].map(([k, v]) => [k, Number(v.toPrecision(9))]));
  return { delivered, events: count, done: run.done, imbalance: run.maxImbalance };
}

describe('the canonical form does not depend on numbering', () => {
  it('random graphs of few kinds of spell, renumbered at random, canonicalise identically', () => {
    for (const kinds of [8, 5, 3]) {
      const rng = new Rng(100 + kinds);
      for (let t = 0; t < 250; t++) {
        const m = randomMagic(rng, kinds);
        const c = canonicalizeMagic(m, reg);
        assert.equal(canonicalJson(canonicalizeMagic(relabel(m, rng), reg)), canonicalJson(c), `kinds ${kinds}, trial ${t}`);
        assert.equal(canonicalJson(canonicalizeMagic(c, reg)), canonicalJson(c), 'idempotent');
        assert.deepEqual(validateMagic(c, reg), []);
      }
    }
  });

  it('identical relays are numbered by what they are wired to, not by which was written first', () => {
    const fork = (): Spell => spell(carrier({ speed: 4, duration: 0.05, children: [relay([], { when: 'end', port: 0 }), relay([], { when: 'end', port: 1 })] }));
    const a = magic(LEX, [fork(), burst('heat'), burst('kinetic')], [1, 0, 0], [link(0, 0, 1), link(0, 1, 2)]);
    const b = magic(LEX, [fork(), burst('heat'), burst('kinetic')], [1, 0, 0], [link(0, 1, 1), link(0, 0, 2)]);
    assert.ok(same(a, b));
    // ... and spells: the heat and kinetic bursts swap places in the input, not in the canonical form.
    const c = magic(LEX, [fork(), burst('kinetic'), burst('heat')], [1, 0, 0], [link(0, 0, 2), link(0, 1, 1)]);
    assert.ok(same(a, c));
  });

  it('a regular structure colour refinement cannot split still canonicalises deterministically, validly, and performs the same', () => {
    // An 8-cycle beside two 4-cycles, as a bipartite graph of identical spells: the classic blind spot
    // of colour refinement. Numberings may serialise differently here (the spec says so); each form is
    // still valid, idempotent and behaves identically.
    const two = (): Spell => spell(carrier({ speed: 4, duration: 0.05, children: [relay([], { when: 'end', port: 0, share: 0.5 }), relay([], { when: 'end', port: 1, share: 0.5 })] }));
    const sink = (): Spell => burst('kinetic', 'all');
    const links: Link[] = [];
    for (let k = 0; k < 4; k++) links.push(link(k, 0, 8 + k, 0.5), link(k, 1, 8 + ((k + 1) % 4), 0.5));
    for (const [a, b] of [[4, 12], [6, 14]] as const) links.push(link(a, 0, b, 0.5), link(a, 1, b + 1, 0.5), link(a + 1, 0, b, 0.5), link(a + 1, 1, b + 1, 0.5));
    const m: Magic = { ...magic(LEX, [...Array.from({ length: 8 }, two), ...Array.from({ length: 8 }, sink)], [...Array<number>(8).fill(1 / 8), ...Array<number>(8).fill(0)]), links };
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
  /** A spell's ports, for attaching to. */
  const portsOf = (m: Magic): Array<{ spell: number; port: number }> => m.spells.flatMap((s, i) => relays(s.root).map((r) => ({ spell: i, port: r.port })));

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
      const trigger = single(LEX, hop(2));
      const [b, c] = [pick(), pick()];
      const p0 = { spell: 0, port: 0 };
      const p1 = { spell: 0, port: 1 };
      assert.ok(same(attach(attach(trigger, p0, b, reg), p1, c, reg), attach(attach(trigger, p1, c, reg), p0, b, reg)), 'different ports commute');
      const bPorts = portsOf(b);
      if (!bPorts.length) continue;
      const q = bPorts[rng.int(bPorts.length)]!;
      const left = attach(attach(trigger, p0, b, reg), { spell: q.spell + 1, port: q.port }, c, reg);
      const right = attach(trigger, p0, attach(b, q, c, reg), reg);
      assert.ok(same(left, right), 'associates');
      checked++;
    }
    assert.ok(checked >= 20);
  });

  it('single, superpose and wire rebuild any random magic, wiring its links in any order', () => {
    for (let t = 0; t < 30; t++) {
      const m = canonicalizeMagic(randomMagic(rng, 8, 20), reg);
      if (m.spells.length < 2) continue;
      // Superpose the spells one by one (alpha = 1: each arrives without entry), set the entry, then wire.
      let built = single(LEX, m.spells[0]!);
      for (let i = 1; i < m.spells.length; i++) built = superpose(built, single(LEX, m.spells[i]!), 1, reg);
      built = { ...built, entry: [...m.entry] };
      for (const l of [...m.links].sort(() => rng.next() - 0.5)) built = wire(built, l.from, l.to, reg, l.weight);
      assert.equal(magicHash(canonicalizeMagic(built, reg)), magicHash(m));
    }
  });

  it('wire builds fan-in, keeps indices, and refuses backward links and missing ports', () => {
    let m = superpose(single(LEX, hop()), single(LEX, hop()), 0.5, reg);
    m = superpose(m, { ...single(LEX, burst('kinetic', 'all')), entry: [0] }, 1, reg);
    m = wire(wire(m, { spell: 0, port: 0 }, 2, reg), { spell: 1, port: 0 }, 2, reg);
    const r = perform(m);
    assert.equal(r.events.join, 1, 'the all-join fires once, on both arrivals');
    assert.equal(m.spells.length, 3);
    assert.throws(() => wire(m, { spell: 0, port: 0 }, 0, reg), /later spells/);
    const chain = attach(single(LEX, hop()), { spell: 0, port: 0 }, single(LEX, hop()), reg);
    assert.throws(() => wire(chain, { spell: 1, port: 0 }, 0, reg), /later spells/);
    assert.throws(() => wire(chain, { spell: 0, port: 4 }, 1, reg), /no port/);
  });
});

describe('the magic layer scales linearly', () => {
  it('prunes a dead 20,000-spell chain in one pass, back to nothing', () => {
    const n = 20000;
    const m = magic(LEX, [...Array.from({ length: n - 1 }, () => hop()), spell(null)], [1, ...Array<number>(n - 1).fill(0)], Array.from({ length: n - 1 }, (_, i) => link(i, 0, i + 1)));
    const t = performance.now();
    assert.equal(canonicalizeMagic(m, reg).spells.length, 0);
    assert.ok(performance.now() - t < 2000, `${(performance.now() - t).toFixed(0)} ms`);
  });

  it('canonicalisation time grows linearly with the graph, not faster', () => {
    const cost = (n: number): number => {
      const m = SHAPES.layered!(n);
      canonicalizeMagic(m, reg); // warm
      const t = performance.now();
      canonicalizeMagic(m, reg);
      return performance.now() - t;
    };
    const ratio = cost(16000) / cost(4000);
    assert.ok(ratio < 8, `4x the spells took ${ratio.toFixed(1)}x the time (linear is about 4, quadratic 16)`);
  });
});
