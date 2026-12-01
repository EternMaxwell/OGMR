/**
 * Fusion benchmark: do blends between spells stay alive, and stay continuous?
 *
 * For each pair, decode lerp(encode(A), encode(B), t) at many t, perform each decoded spell in the
 * contact-free ideal world, and measure:
 * - liveness: the energy delivered, as a fraction of the straight line between the endpoints' own
 *   deliveries; "dead" points deliver under 10 % of it (a blend that passes through nothing). Points
 *   where that line is below 2 % of the budget are not judged.
 * - continuity: the refine ratio of the largest behavioural jump, 40 vs 160 steps (about 4 when
 *   behaviour is continuous, about 1 at a jump).
 *
 *   node bench/fusion.ts
 */
import { carrier, ch, emit, modify, react, spell } from '../src/format/build.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { single } from '../src/format/compose.ts';
import type { Spell } from '../src/format/types.ts';
import { firebolt, phased, ward } from '../fixtures/spells.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { idealScene } from '../worlds/scenes.ts';
import { behaviour, l2, runSafely } from '../test/helpers.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const reg = makeRegistry();
const LEX = 'ogmr.physical';
const P = (n: string): string => `${LEX}:${n}`;
const codec = new TensorCodec(new ConceptSpace(reg, LEX));

const burst = (c: string, value = 1): Spell => spell(emit({ radius: 2, channels: [ch(P(c), 1, value)] }));
const bolt = (c: string): Spell => spell(carrier({ speed: 8, duration: 0.4, children: [emit({ when: 'end', radius: 1.5, channels: [ch(P(c), 1)] })], modifiers: [motion.gravity(0)] }));

/** Pairs to blend: what changes between the endpoints. */
export const PAIRS: Array<{ name: string; changes: string; a: Spell; b: Spell }> = [
  { name: 'heat burst -> liquid burst', changes: 'concept (and kind)', a: burst('heat'), b: burst('liquid') },
  { name: 'heat bolt -> kinetic bolt', changes: 'concept', a: bolt('heat'), b: bolt('kinetic') },
  { name: 'heat burst -> heat bolt', changes: 'structure (root role)', a: burst('heat'), b: bolt('heat') },
  { name: 'kinetic burst -> heat bolt', changes: 'structure and concept', a: burst('kinetic'), b: bolt('heat') },
  { name: 'heat burst -> slow field', changes: 'role (emit -> modify)', a: burst('heat'), b: spell(modify({ duration: 3, radius: 3, channels: [ch(P('gravity'), 1, 0.5)] })) },
  { name: 'heat burst -> cooling burst', changes: 'sign (passes through zero by meaning)', a: burst('heat'), b: burst('heat', -1) },
  { name: 'firebolt -> phased', changes: 'fixture magics', a: firebolt.spells[0]!, b: phased.spells[0]! },
  { name: 'firebolt -> ward', changes: 'fixture magics', a: firebolt.spells[0]!, b: ward.spells[0]! },
  { name: 'ward -> pulse', changes: 'react trigger', a: ward.spells[0]!, b: spell(react({ trigger: 'periodic', cooldown: 0.5, duration: 3, perFire: 0.25, radius: 2, children: [emit({ radius: 2, channels: [ch(P('kinetic'), 1)] })] })) },
];

function run(s: Spell): { delivered: number; d: number[] } {
  const scene = idealScene(reg);
  const r = runSafely(scene, reg, single(LEX, s));
  return { delivered: r.run.ledger.totalDelivered / r.run.ledger.budget, d: behaviour(r.run, scene, 100) };
}

export function measure(a: Spell, b: Spell, steps = 40): { dead: number; minLive: number; ratio: number } {
  const xa = codec.encode(a, LEX);
  const xb = codec.encode(b, LEX);
  const at = (t: number) => run(codec.decode(lerp(xa, xb, t), LEX));
  const [la, lb] = [at(0).delivered, at(1).delivered];
  const jump = (n: number): { max: number; live: number[] } => {
    let prev: number[] | null = null;
    let max = 0;
    const live: number[] = [];
    for (let k = 0; k <= n; k++) {
      const t = k / n;
      const r = at(t);
      const line = (1 - t) * la + t * lb;
      if (line >= 0.02) live.push(Math.min(1, r.delivered / line));
      if (prev) max = Math.max(max, l2(r.d, prev));
      prev = r.d;
    }
    return { max, live };
  };
  const coarse = jump(steps);
  const fine = jump(4 * steps);
  return { dead: fine.live.filter((x) => x < 0.1).length / fine.live.length, minLive: Math.min(...fine.live), ratio: fine.max > 1e-12 ? coarse.max / fine.max : 4 };
}

if (import.meta.main) {
  const rows: Record<string, Record<string, string>> = {};
  for (const p of PAIRS) {
    const m = measure(p.a, p.b);
    rows[p.name] = { changes: p.changes, 'dead (< 10 %)': `${(100 * m.dead).toFixed(0)} %`, 'least alive': `${(100 * m.minLive).toFixed(0)} %`, 'refine ratio': m.ratio.toFixed(2) };
  }
  console.log('Blends in tensor space, decoded and performed in the ideal world (refine ratio ~4 = continuous):');
  console.table(rows);
}
