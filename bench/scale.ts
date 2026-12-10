/**
 * Scalability benchmark (`ogmr/0.8`): measures projection, validation, canonicalisation (with
 * `defs` deduplication), and full performance on growing Magic graphs.
 *
 *   node bench/scale.ts [maxInstances]
 */
import { ch, edge, emit, inst, leafSpell, link, magic, port, propagate, spell } from '../src/format/build.ts';
import { canonicalizeMagic } from '../src/format/canonical.ts';
import { pin } from '../src/format/compose.ts';
import { projectMagic, validateMagic } from '../src/format/magic.ts';
import type { Link, Magic, Spell } from '../src/format/types.ts';
import { Performer } from '../src/performer/performer.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { motion } from '../kits/physical-carriers.ts';
import { ReferenceAdapter } from '../kits/reference.ts';
import { makeSpatialLocus, spatial, type SpatialLocus } from '../kits/spatial.ts';

const reg = makeRegistry();
const LEX = 'ogmr.physical';
const P = (n: string) => `${LEX}:${n}`;

const hopDef = (ports = 1): Spell =>
  spell(
    [
      propagate({ duration: 0.05, scope: spatial.ballistic({ speed: 4 }), modifiers: [motion.gravity(0)] }),
      ...Array.from({ length: ports }, (_, k) => port(k)),
    ],
    Array.from({ length: ports }, (_, k) => edge(0, 'end', k + 1, 1 / ports)),
  );
const burstDef = (c = 'kinetic'): Spell => leafSpell(emit({ scope: spatial.sphere(1, 1), channels: [ch(P(c), 1)] }));
const zeros = (n: number): number[] => Array.from({ length: n }, () => 0);

/** Shapes of Magic with n instances sharing compact `defs`! */
export const SHAPES: Record<string, (n: number) => Magic> = {
  /** One long trigger chain: depth n, sharing 2 SpellDefs (`hop`, `burst`). */
  chain: (n) =>
    magic(LEX, [hopDef(1), burstDef()], {
      instances: [...Array.from({ length: n - 1 }, () => inst(0)), inst(1)],
      entry: [1, ...zeros(n - 1)],
      links: Array.from({ length: n - 1 }, (_, i) => link(i, 0, i + 1)),
    }),
  /** One port wired to n - 1 bursts: fan-out n - 1, sharing 3 SpellDefs. */
  fan: (n) =>
    magic(LEX, [hopDef(1), burstDef('kinetic'), burstDef('heat')], {
      instances: [inst(0), ...Array.from({ length: n - 1 }, (_, k) => inst(k % 2 ? 2 : 1))],
      entry: [1, ...zeros(n - 1)],
      links: Array.from({ length: n - 1 }, (_, k) => link(0, 0, k + 1, 1 / (n - 1))),
    }),
  /** Layers 32 wide, each instance wired to random targets in the next two layers. */
  layered: (n) => {
    const rng = new Rng(n);
    const W = 32;
    const defs = [hopDef(1), hopDef(2), burstDef('kinetic'), burstDef('heat')];
    const instances = Array.from({ length: n }, (_, i) =>
      i >= n - W ? inst(i % 3 ? 2 : 3) : inst(i % 2),
    );
    const links: Link[] = [];
    for (let i = 0; i < n - W; i++) {
      for (let p = 0; p < 1 + (i % 2); p++) {
        const a = Math.min(n - 1, i + W - (i % W) + rng.int(2 * W));
        const b = Math.min(n - 1, i + W - (i % W) + rng.int(2 * W));
        for (const to of [...new Set([a, b])].sort((x, y) => x - y)) links.push(link(i, p, to, 0.5));
      }
    }
    return magic(LEX, defs, { instances, entry: instances.map((_, i) => (i < W ? 1 / W : 0)), links });
  },
};

function time<T>(f: () => T): { ms: number; value: T } {
  const t = performance.now();
  const value = f();
  return { ms: performance.now() - t, value };
}

export function measure(shape: string, n: number): Record<string, number> {
  const m = pin(projectMagic(SHAPES[shape]!(n), reg), reg);
  const project = time(() => projectMagic(m, reg));
  const validate = time(() => validateMagic(m, reg));
  const canonical = time(() => canonicalizeMagic(m, reg));
  const perform = time(() => {
    const p = new Performer<SpatialLocus>({ registry: reg, adapter: new ReferenceAdapter(), recordTrace: false });
    const run = p.perform(m, { locus: makeSpatialLocus([0, 0, 1], [1, 0, 0], [0, 0, 1], 3), budget: 1e6 });
    for (let t = 0; t < 130 && !run.done; t += 1 / 30) p.tick(1 / 30);
    return run;
  });
  if (validate.value.length) throw new Error(`${shape} ${n}: ${validate.value[0]}`);
  if (!(perform.value.maxImbalance < 1e-9)) throw new Error(`${shape} ${n}: flux imbalance ${perform.value.maxImbalance}`);
  return {
    project: project.ms,
    validate: validate.ms,
    canonical: canonical.ms,
    perform: perform.ms,
    links: m.links.length,
    defs: canonical.value.defs.length,
    instances: canonical.value.instances.length,
  };
}

if (import.meta.main) {
  const max = Number(process.argv[2] ?? 10000);
  const sizes = [1000, 10000, 100000].filter((n) => n <= max);
  const rows: Record<string, Record<string, string>> = {};
  for (const shape of Object.keys(SHAPES)) {
    for (const n of sizes) {
      const r = measure(shape, n);
      const us = (ms: number) => `${((1000 * ms) / n).toFixed(1)} µs`;
      rows[`${shape} ${n}`] = {
        defs: String(r.defs),
        links: String(r.links),
        project: us(r.project!),
        validate: us(r.validate!),
        canonical: us(r.canonical!),
        perform: us(r.perform!),
      };
    }
  }
  console.log('Time per instance (flat across sizes = linear; notice compact shared `defs`!):');
  console.table(rows);
}
