/**
 * Fixture magics (`ogmr/0.8` — bounded 8-node Flow DAG Spells & defs/instances Magics).
 * Every one of them is plain OGMR data: no engine calls, no game spell IDs.
 * Covers `ogmr.physical`, `demo.frostfire`, `demo.voxel`, `ogmr.social`, `ogmr.occult`,
 * and cross-family bridged compositions.
 */
import { call, ch, edge, emit, gate, inst, leafSpell, link, magic, modulate, port, propagate, scope, spell } from '../src/format/build.ts';
import { FORMAT } from '../src/format/spec.ts';
import type { Magic } from '../src/format/types.ts';
import { motion } from '../kits/physical-carriers.ts';
import { spatial } from '../kits/spatial.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const F = (n: string): string => `demo.frostfire:${n}`;
const V = (n: string): string => `demo.voxel:${n}`;
const S = (n: string): string => `ogmr.social:${n}`;
const O = (n: string): string => `ogmr.occult:${n}`;

/**
 * Hot projectile Magic (2 single-stage atomic Spells linked in Magic):
 * - Def 0: Bolt that sheds heat along its path (`start`), explodes on impact (`end`), and hands
 *   35% flux out via `port(0)` on `end`.
 * - Def 1: 12 radial shrapnel fragments that strike with kinetic + cohesion damage where they land.
 */
export const firebolt: Magic = magic(
  'ogmr.physical',
  [
    spell(
      [
        propagate({
          duration: 3,
          scope: spatial.ballistic({ speed: 25, bodyRadius: 0.15 }),
          modifiers: [motion.gravity(0.2)],
        }),
        emit({
          duration: 0.6,
          scope: spatial.sphere(0.8, 1),
          channels: [ch(P('heat'), 1)],
        }),
        emit({
          scope: spatial.sphere(3, 1.5),
          aspects: spatial.dir([1, 0, 0]),
          channels: [ch(P('heat'), 0.45), ch(P('kinetic'), 0.35), ch(P('cohesion'), 0.2, -1)],
        }),
        port(0),
      ],
      [
        edge(0, 'start', 1, 0.12),
        edge(0, 'end', 2, 0.48),
        edge(0, 'end', 3, 0.35),
      ],
    ),
    spell(
      [
        propagate({
          duration: 0.6,
          count: 12,
          scope: spatial.ballistic({ speed: 30, spread: Math.PI, bodyRadius: 0.05 }),
        }),
        emit({
          scope: spatial.sphere(0.6, 1),
          aspects: spatial.dir([0, 1, 0]),
          channels: [ch(P('kinetic'), 0.6), ch(P('cohesion'), 0.4, -1)],
        }),
      ],
      [edge(0, 'end', 1, 1)],
    ),
  ],
  {
    instances: [inst(0), inst(1)],
    entry: [1, 0],
    links: [link(0, 0, 1)],
  },
);

/** Reactive ward: senses kinetic energy nearby, repels with a radial push; cooldown and per-fire budget. */
export const ward: Magic = magic('ogmr.physical', [
  spell(
    [
      gate({
        trigger: 'sense',
        sensor: P('kinetic'),
        polarity: 1,
        threshold: 20,
        scope: spatial.sphere(4, 1),
        cooldown: 1,
        perFire: 0.2,
        duration: 20,
      }),
      emit({
        scope: spatial.sphere(4, 0.5),
        aspects: spatial.dir([1, 0, 0]),
        channels: [ch(P('kinetic'), 1)],
      }),
    ],
    [edge(0, 'start', 1, 1)],
  ),
]);

/** Timed phases on a stationary anchor: reversible low gravity 0-4 s, heat 1-3 s, a push at 5 s. */
export const phased: Magic = magic('ogmr.physical', [
  spell(
    [
      propagate({
        duration: 8,
        scope: spatial.ballistic({ speed: 0 }),
        modifiers: [motion.gravity(0)],
      }),
      // gravity is an offset modulation with bounds [-2, 2]: strength -0.45 -> offset -0.9 -> g_eff = 0.1 g
      modulate({
        duration: 4,
        scope: spatial.sphere(5, 1),
        channels: [ch(P('gravity'), 1, -0.45)],
      }),
      emit({
        onset: 1,
        duration: 2,
        scope: spatial.sphere(3, 1),
        channels: [ch(P('heat'), 1)],
      }),
      emit({
        onset: 5,
        scope: spatial.sphere(4, 1),
        aspects: spatial.dir([1, 0, 0]),
        channels: [ch(P('kinetic'), 1)],
      }),
    ],
    [
      edge(0, 'start', 1, 0.5),
      edge(0, 'start', 2, 0.2),
      edge(0, 'start', 3, 0.3),
    ],
  ),
]);

/**
 * Magic DAG: two bolts, each with a `port(0)` at its end, linked into one burst instance.
 * With `join: 'all'` it fires once, pooled, at the adapter's `mergeLoci` locus.
 */
export function converge(join: 'each' | 'all' = 'all', window = 1, delayB = 0): Magic {
  const boltA = spell(
    [propagate({ duration: 0.5, scope: spatial.ballistic({ speed: 15, yaw: 0.6 }) }), port(0)],
    [edge(0, 'end', 1, 1)],
  );
  const boltB = spell(
    [propagate({ duration: 0.5 + delayB, scope: spatial.ballistic({ speed: 15, yaw: -0.6 }) }), port(0)],
    [edge(0, 'end', 1, 1)],
  );
  const burst = leafSpell(
    emit({
      scope: spatial.sphere(3, 1),
      aspects: spatial.dir([1, 0, 0]),
      channels: [ch(P('kinetic'), 0.7), ch(P('heat'), 0.3)],
    }),
  );
  return magic('ogmr.physical', [boltA, boltB, burst], {
    instances: [inst(0), inst(1), inst(2, join, window)],
    entry: [0.5, 0.5, 0],
    links: [link(0, 0, 2), link(1, 0, 2)],
  });
}

/** An RPG-flavoured magic in a lexicon that extends the physical root. */
export const frostNova: Magic = magic('demo.frostfire', [
  leafSpell(
    emit({
      scope: spatial.sphere(5, 0.5),
      aspects: spatial.dir([1, 0, 0]),
      channels: [ch(F('frost'), 0.6), ch(F('fear'), 0.2), ch(P('kinetic'), 0.2)],
    }),
  ),
]);

/** A magic from an unrelated lexicon family (`demo.voxel`), runnable via bridge or natively on VoxelWorld. */
export const voxelBlast: Magic = magic('demo.voxel', [
  spell(
    [
      propagate({
        duration: 2,
        scope: scope(V('throw'), { speed: 20, yaw: 0, pitch: 0, spread: 0, fan: 0, bodyRadius: 0.1 }),
        modifiers: [ch(V('lift'), 0.01, 0.45)],
      }),
      emit({
        scope: scope(V('volume'), { radius: 3, falloff: 1 }),
        channels: [ch(V('thermal'), 0.5), ch(V('force'), 0.4), ch(V('breakage'), 0.1)],
      }),
    ],
    [edge(0, 'end', 1, 1)],
  ),
]);

/** Pure 0D social rumour wave (`ogmr.social`): spreads rumour across trust edges, spiking fear on arrival. */
export const rumorWave: Magic = magic('ogmr.social', [
  spell(
    [
      propagate({
        duration: 6,
        count: 2,
        perContact: 0.45,
        scope: scope(S('rumor-spread'), { hopDelay: 0.45, maxHops: 4, minTrust: 0.25 }),
        modifiers: [ch(S('viral'), 0.08, 0.5), ch(S('stealth'), 0.06, 0.6)],
      }),
      emit({
        scope: scope(S('direct')),
        channels: [ch(S('rumor'), 0.6), ch(S('attention'), 0.4)],
      }),
      emit({
        scope: scope(S('hops'), { depth: 1, decay: 0.6 }),
        channels: [ch(S('fear'), 0.55), ch(S('trust'), 0.45, -1)],
      }),
    ],
    [
      edge(0, 'contact', 1, 0.65),
      edge(0, 'end', 2, 0.35),
    ],
  ),
]);

/** Pure 0D occult bloodline curse (`ogmr.occult`): threads sympathetic ties, amplifies resonance, drains vitality. */
export const bloodlineHex: Magic = magic('ogmr.occult', [
  spell(
    [
      propagate({
        duration: 6,
        perContact: 0.4,
        scope: scope(O('ritual-thread'), { stepDelay: 0.4, maxSteps: 4, resonanceMin: 0.2 }),
        modifiers: [ch(O('fate-tether'), 0.08, 0.5), ch(O('conceal'), 0.06, 0.5)],
      }),
      emit({
        scope: scope(O('true-name')),
        channels: [ch(O('omen'), 0.5), ch(O('corruption'), 0.5)],
      }),
      emit({
        scope: scope(O('bloodline'), { generations: 2 }),
        channels: [ch(O('corruption'), 0.55), ch(O('vitality'), 0.45, -1)],
      }),
    ],
    [
      edge(0, 'contact', 1, 0.5),
      edge(0, 'end', 2, 0.5),
    ],
  ),
]);

/** 3-family cross-domain bridged Magic (`ogmr.physical` -> `ogmr.occult` -> `ogmr.social`). */
export const threeWorldChain: Magic = magic(
  'ogmr.physical',
  [
    // Def 0 (physical): heat/radiance flash -> port 0
    spell(
      [
        propagate({ duration: 0.5, scope: spatial.ballistic({ speed: 12 }), modifiers: [motion.gravity(0)] }),
        emit({ scope: spatial.sphere(2, 1), channels: [ch(P('radiance'), 0.6), ch(P('heat'), 0.4)] }),
        port(0),
      ],
      [edge(0, 'end', 1, 0.4), edge(0, 'end', 2, 0.6)],
    ),
    // Def 1 (occult): sympathetic omen pulse -> port 0
    {
      ...spell(
        [
          emit({ scope: scope(O('bloodline'), { generations: 1 }), channels: [ch(O('omen'), 0.6), ch(O('resonance'), 0.4)] }),
          propagate({ duration: 1.5, scope: scope(O('ritual-thread'), { stepDelay: 0.4, maxSteps: 2, resonanceMin: 0.2 }) }),
          port(0),
        ],
        [edge(1, 'end', 2, 1)],
        [0.4, 0.6, 0],
      ),
      lexicon: 'ogmr.occult',
    },
    // Def 2 (social): citywide rumour & panic wave
    {
      ...leafSpell(
        emit({
          scope: scope(S('hops'), { depth: 2, decay: 0.65 }),
          channels: [ch(S('rumor'), 0.5), ch(S('fear'), 0.35), ch(S('attention'), 0.15)],
        }),
      ),
      lexicon: 'ogmr.social',
    },
  ],
  {
    instances: [inst(0), inst(1), inst(2)],
    entry: [1, 0, 0],
    links: [link(0, 0, 1), link(1, 0, 2)],
  },
);

/** The physical-root magics usable as blend endpoints. */
export const physicalSet: Record<string, Magic> = { firebolt, ward, phased, converge: converge() };

/** Macro magic (R8): the frostfire lexicon's `volley` macro, which calls `bolt`, which calls `burst`. */
export const frostVolley = {
  format: FORMAT,
  lexicon: 'demo.frostfire',
  defs: [
    {
      nodes: [call(F('volley'), { count: 5, spread: 0.6, speed: 30, element: F('frost') })],
      entry: [1],
      edges: [],
    },
  ],
  instances: [inst(0)],
  entry: [1],
  links: [],
};
