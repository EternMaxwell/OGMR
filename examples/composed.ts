/**
 * Magic built by composition: each example is a graph of spells deeper or wider than any one spell
 * may be, made only with the composition operators (single, superpose, attach, wire). One wires
 * spells generated with the tensor codec (blends and mutations of known spells, as a generative
 * model would make them) onto a hand-written trigger: codecs make spells, composition makes magic.
 */
import { carrier, ch, emit, relay, spell } from '../src/format/build.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { mutate, slerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { attach, single, superpose, wire } from '../src/format/compose.ts';
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import type { Magic, Spell } from '../src/format/types.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import type { Aim } from '../worlds/scenes.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const LEX = 'ogmr.physical';
const P = (n: string): string => `${LEX}:${n}`;
const END = { when: 'end' as const };

/** A short flight that turns by `yaw`, sparks where it ends, and passes the rest on through port 0. */
const hop = (yaw: number, spark = 0.25): Spell =>
  spell(carrier({ speed: 12, duration: 0.18, yaw, children: [emit({ ...END, share: spark, radius: 0.8, channels: [ch(P('kinetic'), 0.6), ch(P('heat'), 0.4)] }), relay([], { ...END, share: 1 - spark, port: 0 })], modifiers: [motion.gravity(0)] }));

/** A flight that bursts where it ends. */
const shell = (yaw: number, speed = 7, duration = 0.35): Spell =>
  spell(carrier({ speed, duration, yaw, children: [emit({ ...END, radius: 1.2, channels: [ch(P('heat'), 1)] })], modifiers: [motion.gravity(0.2)] }));

/** A flight that turns, then passes everything on at its end. */
const branch = (yaw: number): Spell => spell(carrier({ speed: 8, duration: 0.3, yaw, children: [relay([], { ...END, port: 0 })], modifiers: [motion.gravity(0)] }));

export interface Composed {
  id: string;
  what: string;
  /** What it shows about the magic layer. */
  shows: string;
  aim?: Aim;
  build: (reg: LexiconRegistry) => Magic;
}

export const COMPOSED: Composed[] = [
  {
    id: 'zigzag-chain',
    what: 'a bolt that zig-zags through 12 turns, sparking at each',
    shows: 'depth: a chain of 12 spells, far deeper than the 3 levels a spell may have',
    build: (reg) => {
      // Turns are relative to the previous heading: half a turn first, then whole turns either way,
      // so the path zig-zags about the aim instead of drifting to one side.
      let m = single(LEX, hop(0));
      for (let k = 1; k < 12; k++) m = attach(m, { spell: m.spells.length - 1, port: 0 }, single(LEX, hop(k === 1 ? 0.45 : k % 2 ? 0.9 : -0.9)), reg);
      return m;
    },
  },
  {
    id: 'cascade',
    what: 'a shot that splits in three, and each part in three again',
    shows: 'width and depth: a tree of 13 spells, one port feeding three spells at each split',
    build: (reg) => {
      const yaws = [-0.55, 0, 0.55];
      let m = single(LEX, branch(0));
      for (const y of yaws) m = attach(m, { spell: 0, port: 0 }, single(LEX, branch(y)), reg, 1 / 3);
      for (let k = 1; k <= 3; k++) for (const y of yaws) m = attach(m, { spell: k, port: 0 }, single(LEX, shell(y)), reg, 1 / 3);
      return m;
    },
  },
  {
    id: 'pincer',
    what: 'two bolts swing out wide and home in on a creature; where both arrive, one blast',
    shows: "fan-in: wire joins two spells' ports into one spell that waits for both ('all' join)",
    build: (reg) => {
      const wing = (yaw: number): Spell => spell(carrier({ speed: 9, duration: 1.15, yaw, children: [relay([], { ...END, port: 0 })], modifiers: [motion.gravity(0), motion.homing(3)] }));
      const blast = spell(emit({ radius: 2.5, channels: [ch(P('kinetic'), 0.5), ch(P('heat'), 0.5)] }), { join: 'all', window: 1.5 });
      let m = superpose(single(LEX, wing(0.8)), single(LEX, wing(-0.8)), 0.5, reg);
      m = superpose(m, single(LEX, blast), 1, reg); // alpha 1: the blast takes no cast of its own
      m = wire(m, { spell: 0, port: 0 }, 2, reg);
      return wire(m, { spell: 1, port: 0 }, 2, reg);
    },
  },
  {
    id: 'two-families',
    what: 'a heat bolt from the physical family whose impact throws a ring of rubble-breaking shards from the voxel family',
    shows: 'mixed families: spells written against unrelated lexicons in one magic; every world gets the family it does not ground through a bridge',
    build: (reg) => {
      const V = (n: string): string => `demo.voxel:${n}`;
      const bolt = spell(carrier({ speed: 10, duration: 2, children: [emit({ ...END, share: 0.3, radius: 1.5, channels: [ch(P('heat'), 1)] }), relay([], { ...END, share: 0.7, port: 0 })], modifiers: [motion.gravity(0)] }));
      const shards = spell(carrier({ speed: 6, count: 6, spread: 3.1, fan: 1, duration: 0.3, children: [emit({ ...END, radius: 1.5, channels: [ch(V('breakage'), 0.7), ch(V('force'), 0.3)] })], modifiers: [ch(V('lift'), 0.01, 0.5)] }));
      return attach(single(LEX, bolt), { spell: 0, port: 0 }, single('demo.voxel', shards), reg);
    },
  },
  {
    id: 'generated-payloads',
    what: 'a lobbed canister that releases four spells generated in tensor space',
    shows: 'codecs make spells, composition makes magic: blended, mutated, decoded spells wired onto a hand-written trigger',
    build: (reg) => {
      const codec = new TensorCodec(new ConceptSpace(reg, LEX));
      const rng = new Rng(2024);
      // Pairs of known spells to generate from, each pair within one concept (a blend across concepts
      // fades towards nothing: far concept requests decode to zero energy by design).
      const ring = (concept: string, count: number, spread: number, speed: number): Spell =>
        spell(carrier({ speed, count, spread, fan: 1, duration: 0.35, children: [emit({ ...END, radius: 0.6, channels: [ch(P(concept), 1)] })], modifiers: [motion.gravity(0)] }));
      const pairs: Array<[Spell, Spell]> = [
        [spell(emit({ radius: 2, channels: [ch(P('heat'), 1)] })), spell(emit({ duration: 1.5, radius: 1.2, channels: [ch(P('heat'), 1)] }))],
        [ring('kinetic', 8, 3.1, 7), ring('kinetic', 3, 1.2, 10)],
        [spell(emit({ duration: 2, radius: 2, channels: [ch(P('liquid'), 1)] })), spell(emit({ duration: 0.5, radius: 3, channels: [ch(P('liquid'), 1)] }))],
        [ring('solid', 6, 3.1, 4), ring('solid', 4, 1.6, 5)],
      ];
      const canister = spell(carrier({ speed: 8, duration: 0.6, bodyRadius: 0.2, children: [relay([], { ...END, port: 0 })], modifiers: [motion.gravity(0.3)] }));
      let m = single(LEX, canister);
      for (const [p, q] of pairs) {
        const x = mutate(slerp(codec.encode(p, LEX), codec.encode(q, LEX), rng.next()), 0.05, rng);
        m = attach(m, { spell: 0, port: 0 }, single(LEX, codec.decode(x, LEX)), reg, 0.25);
      }
      return m;
    },
  },
];

/** The composed magics, built against the fixture registry. */
export function composedMagic(id: string, reg: LexiconRegistry = makeRegistry()): Magic {
  const c = COMPOSED.find((x) => x.id === id);
  if (!c) throw new Error(`no composed example '${id}'`);
  return c.build(reg);
}
