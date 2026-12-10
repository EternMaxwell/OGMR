/**
 * Fusion benchmark (`ogmr/0.8`): do blends between Flow DAG Spells stay alive and continuous?
 *
 *   node bench/fusion.ts
 */
import { ch, edge, emit, gate, leafSpell, modulate, propagate, spell } from '../src/format/build.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { lerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { single } from '../src/format/compose.ts';
import type { Spell } from '../src/format/types.ts';
import { firebolt, phased, ward } from '../fixtures/spells.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { motion } from '../kits/physical-carriers.ts';
import { spatial } from '../kits/spatial.ts';
import { idealScene } from '../worlds/scenes.ts';
import { behaviour, l2, runSafely } from '../test/helpers.ts';

const reg = makeRegistry();
const LEX = 'ogmr.physical';
const P = (n: string): string => `${LEX}:${n}`;
const codec = new TensorCodec(new ConceptSpace(reg, LEX));

const burst = (c: string, value = 1): Spell => leafSpell(emit({ scope: spatial.sphere(2, 1), channels: [ch(P(c), 1, value)] }));
const bolt = (c: string): Spell =>
  spell(
    [
      propagate({ duration: 0.4, scope: spatial.ballistic({ speed: 8 }), modifiers: [motion.gravity(0)] }),
      emit({ scope: spatial.sphere(1.5, 1), channels: [ch(P(c), 1)] }),
    ],
    [edge(0, 'end', 1, 1)],
  );

export const PAIRS: Array<{ name: string; changes: string; a: Spell; b: Spell }> = [
  { name: 'heat burst -> liquid burst', changes: 'signal concept', a: burst('heat'), b: burst('liquid') },
  { name: 'heat bolt -> kinetic bolt', changes: 'signal concept in DAG', a: bolt('heat'), b: bolt('kinetic') },
  { name: 'heat burst -> heat bolt', changes: 'structure (emit -> propagate->emit)', a: burst('heat'), b: bolt('heat') },
  { name: 'kinetic burst -> heat bolt', changes: 'structure and signal', a: burst('kinetic'), b: bolt('heat') },
  { name: 'heat burst -> gravity field', changes: 'role (emit -> modulate)', a: burst('heat'), b: leafSpell(modulate({ duration: 3, scope: spatial.sphere(3, 1), channels: [ch(P('gravity'), 1, 0.5)] })) },
  { name: 'heat burst -> cooling burst', changes: 'sign (passes through zero by meaning)', a: burst('heat'), b: burst('heat', -1) },
  { name: 'firebolt -> phased', changes: 'fixture magics (5-node -> 4-node DAG)', a: firebolt.defs[0]!, b: phased.defs[0]! },
  { name: 'firebolt -> ward', changes: 'fixture magics (propagate -> gate)', a: firebolt.defs[0]!, b: ward.defs[0]! },
  {
    name: 'ward -> pulse', changes: 'gate trigger (sense -> periodic)',
    a: ward.defs[0]!,
    b: spell([gate({ trigger: 'periodic', cooldown: 0.5, duration: 3, perFire: 0.25, scope: spatial.sphere(2, 1) }), emit({ scope: spatial.sphere(2, 1), channels: [ch(P('kinetic'), 1)] })], [edge(0, 'start', 1, 1)]),
  },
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
  return {
    dead: fine.live.filter((x) => x < 0.1).length / Math.max(1, fine.live.length),
    minLive: Math.min(...fine.live),
    ratio: fine.max > 1e-12 ? coarse.max / fine.max : 4,
  };
}

if (import.meta.main) {
  const rows: Record<string, Record<string, string>> = {};
  for (const p of PAIRS) {
    const m = measure(p.a, p.b);
    rows[p.name] = {
      changes: p.changes,
      'dead (< 10 %)': `${(100 * m.dead).toFixed(0)} %`,
      'least alive': `${(100 * m.minLive).toFixed(0)} %`,
      'refine ratio': m.ratio.toFixed(2),
    };
  }
  console.log(`Blends in Flow-DAG tensor space (size ${codec.size}), ideal world (refine ratio ~4 = continuous):`);
  console.table(rows);
}
