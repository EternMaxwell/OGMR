/**
 * Stress magics. Every one of them is plain OGMR data: no engine calls, no game spell IDs.
 * The physical ones are written against the root lexicon, so every world can run them.
 */
import { call, carrier, ch, emit, link, magic, modify, react, relay, spell } from '../src/format/build.ts';
import { FORMAT } from '../src/format/spec.ts';
import type { Magic } from '../src/format/types.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const F = (n: string): string => `demo.frostfire:${n}`;
const V = (n: string): string => `demo.voxel:${n}`;

/**
 * Hot projectile: sheds heat along its path; on contact it explodes (heat + radial shock + structural
 * damage) and throws 12 fragments that each strike with kinetic + cohesion damage where they land.
 */
export const firebolt: Magic = magic('ogmr.physical', [
  spell(
    carrier({
      speed: 25, duration: 3, bodyRadius: 0.15,
      children: [
        emit({ when: 'start', share: 0.12, duration: 0.6, radius: 0.8, channels: [ch(P('heat'), 1)] }),
        emit({ when: 'end', share: 0.48, radius: 3, falloff: 1.5, dir: [1, 0, 0], channels: [ch(P('heat'), 0.45), ch(P('kinetic'), 0.35), ch(P('cohesion'), 0.2, -1)] }),
        carrier({
          when: 'end', share: 0.35, speed: 30, spread: Math.PI, count: 12, duration: 0.6, bodyRadius: 0.05,
          children: [emit({ when: 'end', radius: 0.6, dir: [0, 1, 0], channels: [ch(P('kinetic'), 0.6), ch(P('cohesion'), 0.4, -1)] })],
        }),
      ],
      modifiers: [motion.gravity(0.2)],
    }),
  ),
]);

/** Reactive ward: senses kinetic energy nearby, repels with a radial push; cooldown and a per-fire budget. */
export const ward: Magic = magic('ogmr.physical', [
  spell(
    react({
      trigger: 'sense', sensor: P('kinetic'), polarity: 1, threshold: 20, radius: 4, cooldown: 1, perFire: 0.2, duration: 20,
      children: [emit({ radius: 4, falloff: 0.5, dir: [1, 0, 0], channels: [ch(P('kinetic'), 1)] })],
    }),
  ),
]);

/** Timed phases on a stationary anchor: reversible low gravity 0-4 s, heat 1-3 s, a push at 5 s. */
export const phased: Magic = magic('ogmr.physical', [
  spell(
    carrier({
      speed: 0, duration: 8,
      children: [
        // gravity is an offset modifier with bounds [-2, 2]: strength -0.45 -> offset -0.9 -> g_eff = 0.1 g
        modify({ share: 0.5, duration: 4, radius: 5, channels: [ch(P('gravity'), 1, -0.45)] }),
        emit({ share: 0.2, onset: 1, duration: 2, radius: 3, channels: [ch(P('heat'), 1)] }),
        emit({ share: 0.3, onset: 5, radius: 4, dir: [1, 0, 0], channels: [ch(P('kinetic'), 1)] }),
      ],
      modifiers: [motion.gravity(0)],
    }),
  ),
]);

/**
 * DAG: two bolts, each with a relay port at its end, linked into one burst spell. With join 'all'
 * it fires once, pooled, at the mean frame.
 */
export function converge(join: 'each' | 'all' = 'all', window = 1, delayB = 0): Magic {
  return magic(
    'ogmr.physical',
    [
      spell(carrier({ speed: 15, yaw: 0.6, duration: 0.5, children: [relay([], { when: 'end', port: 0 })] })),
      spell(carrier({ speed: 15, yaw: -0.6, duration: 0.5 + delayB, children: [relay([], { when: 'end', port: 0 })] })),
      spell(emit({ radius: 3, dir: [1, 0, 0], channels: [ch(P('kinetic'), 0.7), ch(P('heat'), 0.3)] }), { join, window }),
    ],
    [0.5, 0.5, 0],
    [link(0, 0, 2), link(1, 0, 2)],
  );
}

/** An RPG-flavoured magic in a lexicon that extends the root. */
export const frostNova: Magic = magic('demo.frostfire', [
  spell(emit({ radius: 5, falloff: 0.5, dir: [1, 0, 0], channels: [ch(F('frost'), 0.6), ch(F('fear'), 0.2), ch(P('kinetic'), 0.2)] })),
]);

/** A magic from an unrelated lexicon family, runnable only through the voxel->physical bridge. */
export const voxelBlast: Magic = magic('demo.voxel', [
  spell(
    carrier({
      speed: 20, duration: 2,
      children: [emit({ when: 'end', radius: 3, dir: [1, 0, 0], channels: [ch(V('thermal'), 0.5), ch(V('force'), 0.4), ch(V('breakage'), 0.1)] })],
      // The voxel family asks for low gravity with its own lift, which the bridge turns into gravity.
      modifiers: [ch(V('lift'), 0.01, 0.45)],
    }),
  ),
]);

/** The physical-root magics usable as blend endpoints. */
export const physicalSet: Record<string, Magic> = { firebolt, ward, phased, converge: converge() };

/** Macro magic (R8): the frostfire lexicon's `volley` macro, which calls `bolt`, which calls `burst`. */
export const frostVolley = {
  format: FORMAT,
  lexicon: 'demo.frostfire',
  entry: [1],
  spells: [{ join: 'each' as const, window: 1, root: call(F('volley'), { count: 5, spread: 0.6, speed: 30, element: F('frost') }) }],
  links: [],
};
