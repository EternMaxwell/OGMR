/**
 * The magic has no structural limits, so its algorithms must not impose one by cost. This measures
 * projection, strict validation, the canonical form and a full performance on graphs of growing
 * size, and reports the time per spell (flat means linear).
 *
 *   node bench/scale.ts [maxSpells]
 */
import { carrier, ch, emit, link, magic, relay, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import type { Link, Magic, Spell } from '../src/format/types.ts';
import { Performer } from '../src/performer/performer.ts';
import { ReferenceAdapter } from '../src/performer/reference.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const reg = makeRegistry();
const LEX = 'ogmr.physical';
const P = (n: string) => `${LEX}:${n}`;
const hop = (ports = 1): Spell => spell(carrier({ speed: 4, duration: 0.05, children: Array.from({ length: ports }, (_, k) => relay([], { when: 'end', port: k, share: 1 / ports })), modifiers: [motion.gravity(0)] }));
const burst = (c = 'kinetic'): Spell => spell(emit({ radius: 1, channels: [ch(P(c), 1)] }));
const zeros = (n: number): number[] => Array.from({ length: n }, () => 0);

/** Shapes of magic, each with exactly n spells. */
export const SHAPES: Record<string, (n: number) => Magic> = {
  /** One long trigger chain: depth n. */
  chain: (n) => magic(LEX, [...Array.from({ length: n - 1 }, () => hop()), burst()], [1, ...zeros(n - 1)], Array.from({ length: n - 1 }, (_, i) => link(i, 0, i + 1))),
  /** One port wired to n - 1 bursts: fan-out n - 1. */
  fan: (n) => magic(LEX, [hop(), ...Array.from({ length: n - 1 }, (_, k) => burst(k % 2 ? 'heat' : 'kinetic'))], [1, ...zeros(n - 1)], Array.from({ length: n - 1 }, (_, k) => link(0, 0, k + 1, 1 / (n - 1)))),
  /** Layers 32 wide, each spell wired to random spells in the next two layers. */
  layered: (n) => {
    const rng = new Rng(n);
    const W = 32;
    const spells = Array.from({ length: n }, (_, i) => (i >= n - W ? burst(i % 3 ? 'kinetic' : 'heat') : hop(1 + (i % 2))));
    const links: Link[] = [];
    spells.forEach((s, i) => {
      if (i >= n - W) return;
      for (let port = 0; port < 1 + (i % 2); port++) {
        const a = Math.min(n - 1, i + W - (i % W) + rng.int(2 * W));
        const b = Math.min(n - 1, i + W - (i % W) + rng.int(2 * W));
        for (const to of [...new Set([a, b])].sort((x, y) => x - y)) links.push(link(i, port, to, 0.5));
      }
    });
    return magic(LEX, spells, spells.map((_, i) => (i < W ? 1 / W : 0)), links);
  },
};

function time<T>(f: () => T): { ms: number; value: T } {
  const t = performance.now();
  const value = f();
  return { ms: performance.now() - t, value };
}

export function measure(shape: string, n: number): Record<string, number> {
  const m = SHAPES[shape]!(n);
  const project = time(() => projectMagic(m, reg));
  const validate = time(() => validateMagic(m, reg));
  const canonical = time(() => canonicalizeMagic(m, reg));
  const perform = time(() => {
    const p = new Performer({ registry: reg, adapter: new ReferenceAdapter() });
    const run = p.perform(m, { origin: [0, 0, 1], forward: [1, 0, 0], normal: [0, 0, 1], budget: 1e6 });
    for (let t = 0; t < 130 && !run.done; t += 1 / 30) p.tick(1 / 30);
    return run;
  });
  if (validate.value.length) throw new Error(`${shape} ${n}: ${validate.value[0]}`);
  if (!(perform.value.maxImbalance < 1e-9)) throw new Error(`${shape} ${n}: energy imbalance ${perform.value.maxImbalance}`);
  return { project: project.ms, validate: validate.ms, canonical: canonical.ms, perform: perform.ms, links: m.links.length, kept: canonical.value.spells.length };
}

if (import.meta.main) {
  const max = Number(process.argv[2] ?? 100000);
  const sizes = [1000, 10000, 100000].filter((n) => n <= max);
  const rows: Record<string, Record<string, string>> = {};
  for (const shape of Object.keys(SHAPES))
    for (const n of sizes) {
      const r = measure(shape, n);
      const us = (ms: number) => `${((1000 * ms) / n).toFixed(1)} µs`;
      rows[`${shape} ${n}`] = { links: String(r.links), project: us(r.project!), validate: us(r.validate!), canonical: us(r.canonical!), perform: us(r.perform!) };
    }
  console.log('Time per spell (flat across sizes = linear):');
  console.table(rows);
}
