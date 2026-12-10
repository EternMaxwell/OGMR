/**
 * Magic built by composition (`ogmr/0.8`):
 * Demonstrates the non-collapsible separation between `Spell` (bounded 5-node single-stage Flow DAG) and
 * `Magic` (unbounded `defs` + `instances` + `join: 'all'` + cross-family orchestration):
 * - `zigzag-chain`: 12-hop chain sharing only 3 `SpellDef`s across 12 instances!
 * - `cascade`: 13-instance 3-way fractal tree sharing only 4 `SpellDef`s!
 * - `pincer`: two homing wings converging via `join: 'all'` into one pooled blast!
 * - `two-families`: `ogmr.physical` bolt -> `demo.voxel` shards!
 * - `three-family-ritual`: `ogmr.physical` -> `ogmr.occult` -> `ogmr.social` 3-family chain!
 * - `generated-payloads`: tensor-codec blended/mutated Spells wired onto a hand-written canister!
 */
import { ch, edge, emit, gate, inst, leafSpell, link, magic, modulate, port, propagate, scope, spell } from '../src/format/build.ts';
import { ConceptSpace } from '../src/format/codec/descriptor.ts';
import { mutate, slerp } from '../src/format/codec/fusion.ts';
import { TensorCodec } from '../src/format/codec/tensor.ts';
import { attach, instantiateDef, pin, single, superpose, wire } from '../src/format/compose.ts';
import type { LexiconRegistry } from '../src/format/lexicon.ts';
import { projectMagic } from '../src/format/magic.ts';
import type { Magic, Spell } from '../src/format/types.ts';
import { Rng } from '../src/util/prng.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { motion } from '../kits/physical-carriers.ts';
import { spatial } from '../kits/spatial.ts';
import type { Aim } from '../worlds/scenes.ts';

const LEX = 'ogmr.physical';
const P = (n: string): string => `${LEX}:${n}`;
const W = (n: string): string => `demo.wand:${n}`;
const V = (n: string): string => `demo.voxel:${n}`;
const O = (n: string): string => `ogmr.occult:${n}`;
const S = (n: string): string => `ogmr.social:${n}`;

const hop = (yaw: number, spark = 0.25): Spell =>
  spell(
    [
      propagate({ duration: 0.18, scope: spatial.ballistic({ speed: 12, yaw }), modifiers: [motion.gravity(0)] }),
      emit({ scope: spatial.sphere(0.8, 1), channels: [ch(P('kinetic'), 0.6), ch(P('heat'), 0.4)] }),
      port(0),
    ],
    [edge(0, 'end', 1, spark), edge(0, 'end', 2, 1 - spark)],
  );

const shell = (yaw: number, speed = 7, duration = 0.35): Spell =>
  spell(
    [
      propagate({ duration, scope: spatial.ballistic({ speed, yaw }), modifiers: [motion.gravity(0.2)] }),
      emit({ scope: spatial.sphere(1.2, 1), channels: [ch(P('heat'), 1)] }),
    ],
    [edge(0, 'end', 1, 1)],
  );

const branch = (yaw: number): Spell =>
  spell(
    [propagate({ duration: 0.3, scope: spatial.ballistic({ speed: 8, yaw }), modifiers: [motion.gravity(0)] }), port(0)],
    [edge(0, 'end', 1, 1)],
  );

export interface Composed {
  id: string;
  what: string;
  shows: string;
  aim?: Aim;
  build: (reg: LexiconRegistry) => Magic;
}

export const COMPOSED: Composed[] = [
  {
    id: 'zigzag-chain',
    what: 'a bolt that zig-zags through 12 turns, sparking at each',
    shows: 'unbounded depth + SpellDef deduplication: 12 instances sharing only 4 canonical defs',
    build: (reg) => {
      let m = single(LEX, hop(0), reg);
      for (let k = 1; k < 12; k++) {
        m = attach(m, { instance: m.instances.length - 1, port: 0 }, single(LEX, hop(k === 1 ? 0.45 : k % 2 ? 0.9 : -0.9), reg), reg);
      }
      return m;
    },
  },
  {
    id: 'cascade',
    what: 'a shot that splits in three, and each part in three again',
    shows: 'defs reuse & branching: 13 instances across 6 shared SpellDefs',
    build: (reg) => {
      const yaws = [-0.55, 0, 0.55];
      let m = single(LEX, branch(0), reg);
      for (const y of yaws) m = attach(m, { instance: 0, port: 0 }, single(LEX, branch(y), reg), reg, 1 / 3);
      for (let k = 1; k <= 3; k++) {
        for (const y of yaws) m = attach(m, { instance: k, port: 0 }, single(LEX, shell(y), reg), reg, 1 / 3);
      }
      return m;
    },
  },
  {
    id: 'pincer',
    what: 'two bolts swing out wide and home in on a creature; where both arrive, one blast',
    shows: "Magic-exclusive fan-in: `wire` joins two instances' ports into one `join: 'all'` instance",
    build: (reg) => {
      const wing = (yaw: number): Spell =>
        spell(
          [
            propagate({ duration: 1.15, scope: spatial.ballistic({ speed: 9, yaw }), modifiers: [motion.gravity(0), motion.homing(3)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 1)],
        );
      const blast = leafSpell(emit({ scope: spatial.sphere(2.5, 1), channels: [ch(P('kinetic'), 0.5), ch(P('heat'), 0.5)] }));
      let m = superpose(single(LEX, wing(0.8), reg), single(LEX, wing(-0.8), reg), 0.5, reg);
      m = superpose(m, single(LEX, blast, reg, { join: 'all', window: 1.5 }), 1, reg);
      m = wire(m, { instance: 0, port: 0 }, 2, reg);
      return wire(m, { instance: 1, port: 0 }, 2, reg);
    },
  },
  {
    id: 'two-families',
    what: 'a heat bolt from `ogmr.physical` whose impact throws rubble-breaking shards from `demo.voxel`',
    shows: 'multi-lexicon orchestration: unrelated families wired in one Magic via bridges',
    build: (reg) => {
      const bolt = spell(
        [
          propagate({ duration: 2, scope: spatial.ballistic({ speed: 10 }), modifiers: [motion.gravity(0)] }),
          emit({ scope: spatial.sphere(1.5, 1), channels: [ch(P('heat'), 1)] }),
          port(0),
        ],
        [edge(0, 'end', 1, 0.3), edge(0, 'end', 2, 0.7)],
      );
      const shards = spell(
        [
          propagate({
            duration: 0.3, count: 6,
            scope: scope(V('throw'), { speed: 6, yaw: 0, pitch: 0, spread: 3.1, fan: 1, bodyRadius: 0.1 }),
            modifiers: [ch(V('lift'), 0.01, 0.5)],
          }),
          emit({ scope: scope(V('volume'), { radius: 1.5, falloff: 1 }), channels: [ch(V('breakage'), 0.7), ch(V('force'), 0.3)] }),
        ],
        [edge(0, 'end', 1, 1)],
      );
      return attach(single(LEX, bolt, reg), { instance: 0, port: 0 }, single('demo.voxel', shards, reg), reg);
    },
  },
  {
    id: 'three-family-ritual',
    what: 'a physical flare awakens an occult bloodline omen that erupts into a 0D social panic wave',
    shows: '3-family bridge chain (`ogmr.physical` → `ogmr.occult` → `ogmr.social`) running on spatial AND 0D worlds',
    build: (reg) => {
      const flare = spell(
        [
          propagate({ duration: 0.5, scope: spatial.ballistic({ speed: 10 }), modifiers: [motion.gravity(0)] }),
          emit({ scope: spatial.sphere(2, 1), channels: [ch(P('radiance'), 0.6), ch(P('heat'), 0.4)] }),
          port(0),
        ],
        [edge(0, 'end', 1, 0.35), edge(0, 'end', 2, 0.65)],
      );
      const rite = spell(
        [
          emit({ scope: scope(O('bloodline'), { generations: 1 }), channels: [ch(O('omen'), 0.55), ch(O('resonance'), 0.45)] }),
          propagate({ duration: 1.5, scope: scope(O('ritual-thread'), { stepDelay: 0.4, maxSteps: 2, resonanceMin: 0.2 }) }),
          port(0),
        ],
        [edge(1, 'end', 2, 1)],
        [0.4, 0.6, 0],
      );
      const panic = leafSpell(
        emit({ scope: scope(S('hops'), { depth: 2, decay: 0.65 }), channels: [ch(S('rumor'), 0.5), ch(S('fear'), 0.35), ch(S('attention'), 0.15)] }),
      );
      let m = attach(single(LEX, flare, reg), { instance: 0, port: 0 }, single('ogmr.occult', rite, reg), reg);
      m = attach(m, { instance: 1, port: 0 }, single('ogmr.social', panic, reg), reg);
      return m;
    },
  },
  {
    id: 'fractal-reuse',
    what: 'a binary 7-instance branching bolt built from ONE shared `SpellDef` via `instantiateDef`',
    shows: 'explicit `SpellDef` reuse: 1 definition instantiated 7 times into a depth-3 tree',
    build: (reg) => {
      const nodeDef = spell(
        [
          propagate({ duration: 0.25, scope: spatial.ballistic({ speed: 10 }), modifiers: [motion.gravity(0)] }),
          emit({ scope: spatial.sphere(0.9, 1), channels: [ch(P('heat'), 0.5), ch(P('kinetic'), 0.5)] }),
          port(0),
          port(1),
        ],
        [edge(0, 'end', 1, 0.3), edge(0, 'end', 2, 0.35), edge(0, 'end', 3, 0.35)],
      );
      let m = single(LEX, nodeDef, reg);
      for (let k = 0; k < 6; k++) m = instantiateDef(m, 0, reg, { join: 'each' });
      m = wire(m, { instance: 0, port: 0 }, 1, reg);
      m = wire(m, { instance: 0, port: 1 }, 2, reg);
      m = wire(m, { instance: 1, port: 0 }, 3, reg);
      m = wire(m, { instance: 1, port: 1 }, 4, reg);
      m = wire(m, { instance: 2, port: 0 }, 5, reg);
      m = wire(m, { instance: 2, port: 1 }, 6, reg);
      return pin(m, reg);
    },
  },
  {
    id: 'generated-payloads',
    what: 'a lobbed canister releasing four spells generated in 0013 Flow-DAG tensor space',
    shows: 'codecs make Spells, composition makes Magic: slerp+mutate decoded Spells wired onto a canister',
    build: (reg) => {
      const codec = new TensorCodec(new ConceptSpace(reg, LEX));
      const rng = new Rng(2024);
      const ring = (concept: string, count: number, spread: number, speed: number): Spell =>
        spell(
          [
            propagate({ duration: 0.35, count, scope: spatial.ballistic({ speed, spread, fan: 1 }), modifiers: [motion.gravity(0)] }),
            emit({ scope: spatial.sphere(0.6, 1), channels: [ch(P(concept), 1)] }),
          ],
          [edge(0, 'end', 1, 1)],
        );
      const pairs: Array<[Spell, Spell]> = [
        [leafSpell(emit({ scope: spatial.sphere(2, 1), channels: [ch(P('heat'), 1)] })), leafSpell(emit({ duration: 1.5, scope: spatial.sphere(1.2, 1), channels: [ch(P('heat'), 1)] }))],
        [ring('kinetic', 8, 3.1, 7), ring('kinetic', 3, 1.2, 10)],
        [leafSpell(emit({ duration: 2, scope: spatial.sphere(2, 1), channels: [ch(P('liquid'), 1)] })), leafSpell(emit({ duration: 0.5, scope: spatial.sphere(3, 1), channels: [ch(P('liquid'), 1)] }))],
        [ring('solid', 6, 3.1, 4), ring('solid', 4, 1.6, 5)],
      ];
      const canister = spell(
        [propagate({ duration: 0.6, scope: spatial.ballistic({ speed: 8, bodyRadius: 0.2 }), modifiers: [motion.gravity(0.3)] }), port(0)],
        [edge(0, 'end', 1, 1)],
      );
      let m = single(LEX, canister, reg);
      for (const [p, q] of pairs) {
        const x = mutate(slerp(codec.encode(p, LEX), codec.encode(q, LEX), rng.next()), 0.05, rng);
        m = attach(m, { instance: 0, port: 0 }, single(LEX, codec.decode(x, LEX), reg), reg, 0.25);
      }
      return m;
    },
  },

  // ---- Complex Compound & Stress-Test Magics (multi-stage, moving-carrier, multi-family, join:'all') ----
  {
    id: 'orbiting-turret-carrier',
    what: 'a flying homing carrier towing a live periodic sweeping turret that fires radial plasma bolts along its flight path',
    shows: 'live moving-carrier attachment across Magic ports (`start -> port -> gate -> sub-carrier`) + automatic `host-ended` stop',
    build: (reg) => {
      const carrier = spell(
        [
          propagate({ duration: 2.6, scope: spatial.ballistic({ speed: 8, bodyRadius: 0.18 }), modifiers: [motion.gravity(0), motion.homing(2.2)] }),
          port(0),
          emit({ scope: spatial.sphere(2.2, 1), channels: [ch(P('heat'), 0.5), ch(P('kinetic'), 0.5)] }),
        ],
        [edge(0, 'start', 1, 0.8), edge(0, 'end', 2, 0.2)],
      );
      const turret = spell(
        [
          gate({ trigger: 'periodic', onset: 0.16, duration: 4.0, cooldown: 0.25, perFire: 0.16, scope: spatial.sphere(1, 1), aspects: [spatial.sweep(2.8)] }),
          port(0),
        ],
        [edge(0, 'start', 1, 1)],
      );
      const shot = spell(
        [
          propagate({ duration: 0.65, count: 3, scope: spatial.ballistic({ speed: 15, spread: 1.2, fan: 1, bodyRadius: 0.08 }), modifiers: [motion.gravity(0)] }),
          emit({ scope: spatial.sphere(1.4, 1), channels: [ch(P('heat'), 0.5), ch(P('cohesion'), 0.3, -1), ch(P('kinetic'), 0.2)] }),
        ],
        [edge(0, 'end', 1, 1)],
      );
      return pin(
        projectMagic(
          magic(LEX, [carrier, turret, shot], {
            instances: [inst(0), inst(1), inst(2)],
            entry: [1, 0, 0],
            links: [link(0, 0, 1), link(1, 0, 2)],
          }),
          reg,
        ),
        reg,
      );
    },
  },
  {
    id: 'quad-family-convergence',
    what: '4-family diamond (`demo.wand` -> `demo.voxel` + `ogmr.occult` -> `join: all` -> `ogmr.social`) running across all 8 worlds',
    shows: '4-lexicon multi-hop bridging + `join: all` synchronization + multi-family `pins`',
    build: (reg) =>
      pin(
        projectMagic(
          magic(
            LEX,
            [
              {
                lexicon: 'demo.wand',
                ...spell(
                  [
                    propagate({ duration: 0.6, scope: spatial.ballistic({ speed: 14 }), modifiers: [motion.gravity(0)] }),
                    emit({ scope: spatial.sphere(2, 1), channels: [ch(W('freeze'), 0.5), ch(W('lava'), 0.5)] }),
                    port(0),
                  ],
                  [edge(0, 'end', 1, 0.35), edge(0, 'end', 2, 0.65)],
                ),
              },
              {
                lexicon: 'demo.voxel',
                ...spell(
                  [
                    propagate({ duration: 0.45, count: 2, scope: scope(V('throw'), { speed: 10, spread: 0.35 }) }),
                    emit({ scope: scope(V('volume'), { radius: 2.5, falloff: 1 }), channels: [ch(V('breakage'), 0.6), ch(V('thermal'), 0.4)] }),
                    port(0),
                  ],
                  [edge(0, 'end', 1, 0.35), edge(0, 'end', 2, 0.65)],
                ),
              },
              {
                lexicon: 'ogmr.occult',
                ...spell(
                  [
                    propagate({ duration: 0.45, scope: scope(O('ritual-thread'), { maxSteps: 2, stepDelay: 0.25 }) }),
                    emit({ scope: scope(O('bloodline'), { generations: 2 }), channels: [ch(O('corruption'), 0.5), ch(O('omen'), 0.5)] }),
                    port(0),
                  ],
                  [edge(0, 'end', 1, 0.35), edge(0, 'end', 2, 0.65)],
                ),
              },
              {
                lexicon: 'ogmr.social',
                ...leafSpell(emit({ scope: scope(S('hops'), { depth: 2, decay: 0.7 }), channels: [ch(S('rumor'), 0.5), ch(S('fear'), 0.5)] })),
              },
            ],
            {
              instances: [inst(0), inst(1), inst(2), inst(3, 'all', 2.0)],
              entry: [1, 0, 0, 0],
              links: [link(0, 0, 1, 0.5), link(0, 0, 2, 0.5), link(1, 0, 3), link(2, 0, 3)],
            },
          ),
          reg,
        ),
        reg,
      ),
  },
  {
    id: 'multi-wave-resonance',
    what: 'two phase-shifted periodic beacons synchronizing repeatedly across a `join: all` barrier into 4 pulsing shockwaves',
    shows: 'multi-wave `join: all` barrier re-triggering + locus merging across repeated periodic arrivals',
    build: (reg) =>
      pin(
        projectMagic(
          magic(
            LEX,
            [
              spell([gate({ trigger: 'periodic', duration: 1.8, cooldown: 0.5, perFire: 0.25 }), port(0)], [edge(0, 'start', 1, 1)]),
              spell([gate({ trigger: 'periodic', onset: 0.18, duration: 1.8, cooldown: 0.5, perFire: 0.25 }), port(0)], [edge(0, 'start', 1, 1)]),
              leafSpell(
                emit({
                  scope: spatial.sphere(4.5, 1),
                  aspects: spatial.dir([1, 0, 0]),
                  channels: [ch(P('kinetic'), 0.45), ch(P('heat'), 0.35), ch(P('radiance'), 0.2)],
                }),
              ),
            ],
            {
              instances: [inst(0), inst(1), inst(2, 'all', 0.6)],
              entry: [0.5, 0.5, 0],
              links: [link(0, 0, 2), link(1, 0, 2)],
            },
          ),
          reg,
        ),
        reg,
      ),
  },
  {
    id: 'living-black-hole-cascade',
    what: 'a slow piercing singularity carrying a live moving anti-gravity aura and periodic vortex pulses, ending in a delayed supernova',
    shows: 'live moving `modulate` (`moveModifier` + `host-ended` auto-revoke) + live `start -> port -> gate` + `end` supernova',
    build: (reg) =>
      pin(
        projectMagic(
          magic(
            LEX,
            [
              spell(
                [
                  propagate({ duration: 2.8, scope: spatial.ballistic({ speed: 4.5, bodyRadius: 0.35 }), modifiers: [motion.gravity(0), motion.pierce(8)] }),
                  modulate({ duration: 4.0, scope: spatial.sphere(3.5, 1), channels: [ch(P('gravity'), 1, -0.75)] }),
                  port(0),
                  port(1),
                ],
                [edge(0, 'start', 1, 0.2), edge(0, 'start', 2, 0.45), edge(0, 'end', 3, 0.35)],
              ),
              spell(
                [
                  gate({ trigger: 'periodic', onset: 0.2, duration: 3.5, cooldown: 0.35, perFire: 0.18, scope: spatial.sphere(2.8, 1) }),
                  emit({ scope: spatial.sphere(2.8, 0.5), aspects: spatial.dir([-0.8, 0, 0.5]), channels: [ch(P('cohesion'), 0.55, -1), ch(P('kinetic'), 0.45)] }),
                ],
                [edge(0, 'start', 1, 1)],
              ),
              spell(
                [
                  emit({ duration: 0.25, scope: spatial.sphere(1.5, 1), channels: [ch(P('radiance'), 1)] }),
                  emit({ onset: 0.25, scope: spatial.sphere(4.5, 1.4), aspects: spatial.dir([1, 0, 0]), channels: [ch(P('heat'), 0.45), ch(P('cohesion'), 0.35, -1), ch(P('kinetic'), 0.2)] }),
                ],
                [],
                [0.15, 0.85],
              ),
            ],
            {
              instances: [inst(0), inst(1), inst(2)],
              entry: [1, 0, 0],
              links: [link(0, 0, 1), link(0, 1, 2)],
            },
          ),
          reg,
        ),
        reg,
      ),
  },
  {
    id: 'bouncing-crit-relay-storm',
    what: 'a bouncing carrier that splashes water on contact, checks wet targets via a sense gate for shock crits, and splits into a converging finale',
    shows: '5-stage Noita-style stateful combo: `contact` wet-prime + `contact` sense-gate crit + `end` twin split -> `join: all` finisher',
    build: (reg) =>
      pin(
        projectMagic(
          magic(
            'demo.wand',
            [
              spell(
                [
                  propagate({ duration: 2.2, perContact: 0.4, scope: spatial.ballistic({ speed: 20, bodyRadius: 0.12 }), modifiers: [motion.gravity(0.15), motion.bounce(3), motion.restitution(0.85)] }),
                  emit({ scope: spatial.sphere(1.8, 0.5), channels: [ch(P('liquid'), 1)] }),
                  port(0),
                  port(1),
                ],
                [edge(0, 'contact', 1, 0.25), edge(0, 'contact', 2, 0.35), edge(0, 'end', 3, 0.4)],
              ),
              spell(
                [
                  gate({ trigger: 'sense', sensor: P('liquid'), threshold: 0.5, duration: 0, scope: spatial.sphere(1.8, 1) }),
                  emit({ scope: spatial.sphere(2.2, 1.1), channels: [ch(W('electricity'), 0.65), ch(P('cohesion'), 0.35, -1)] }),
                ],
                [edge(0, 'start', 1, 1)],
              ),
              spell(
                [
                  propagate({ duration: 0.45, scope: spatial.ballistic({ speed: 12, yaw: 0.55 }), modifiers: [motion.gravity(0), motion.homing(3.5)] }),
                  port(0),
                ],
                [edge(0, 'end', 1, 1)],
              ),
              spell(
                [
                  propagate({ duration: 0.45, scope: spatial.ballistic({ speed: 12, yaw: -0.55 }), modifiers: [motion.gravity(0), motion.homing(3.5)] }),
                  port(0),
                ],
                [edge(0, 'end', 1, 1)],
              ),
              leafSpell(
                emit({ scope: spatial.sphere(3.5, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [ch(W('electricity'), 0.5), ch(P('heat'), 0.3), ch(P('kinetic'), 0.2)] }),
              ),
            ],
            {
              instances: [inst(0), inst(1), inst(2), inst(3), inst(4, 'all', 1.5)],
              entry: [1, 0, 0, 0, 0],
              links: [link(0, 0, 1), link(0, 1, 2, 0.5), link(0, 1, 3, 0.5), link(2, 0, 4), link(3, 0, 4)],
            },
          ),
          reg,
        ),
        reg,
      ),
  },
  {
    id: 'abyssal-8-stage-cascade',
    what: '8-stage exponential fan-out stress cascade (4 -> 16 -> 64 -> 256 carriers) testing Performer safety limits & exact flux conservation',
    shows: 'stress-test: bounded carrier/activation limits under exponential branching with zero imbalance and sub-50ms completion',
    build: (reg) => {
      const stage = (count: number, dur: number, spread: number): Spell =>
        spell(
          [
            propagate({ duration: dur, count, scope: spatial.ballistic({ speed: 14, spread, fan: 1, bodyRadius: 0.08 }), modifiers: [motion.gravity(0)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 1)],
        );
      return pin(
        projectMagic(
          magic(
            LEX,
            [
              stage(4, 0.16, 0.6),
              stage(4, 0.16, 0.8),
              stage(4, 0.16, 1.0),
              stage(4, 0.16, 1.2),
              stage(2, 0.16, 0.6),
              stage(2, 0.16, 0.6),
              stage(2, 0.16, 0.6),
              leafSpell(emit({ scope: spatial.sphere(2.2, 1), channels: [ch(P('kinetic'), 0.5), ch(P('heat'), 0.5)] })),
            ],
            {
              instances: [0, 1, 2, 3, 4, 5, 6, 7].map((i) => inst(i)),
              entry: [1, 0, 0, 0, 0, 0, 0, 0],
              links: [0, 1, 2, 3, 4, 5, 6].map((i) => link(i, 0, i + 1)),
            },
          ),
          reg,
        ),
        reg,
      );
    },
  },
];

export function composedMagic(id: string, reg: LexiconRegistry = makeRegistry()): Magic {
  const c = COMPOSED.find((x) => x.id === id);
  if (!c) throw new Error(`no composed example '${id}'`);
  return c.build(reg);
}
