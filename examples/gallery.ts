/**
 * A gallery of everyday magic use cases beyond any one game, written once and run on every test
 * world. Each is plain OGMR data. `examples/gallery-report.ts` prints how each world realises or
 * degrades each one.
 */
import { carrier, ch, emit, magic, modify, react, spell } from '../src/format/build.ts';
import { pin } from '../src/format/compose.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import type { Magic } from '../src/format/types.ts';
import type { Aim } from '../worlds/scenes.ts';
import { motion } from '../lexicons/physical-carriers.ts';

const P = (n: string): string => `ogmr.physical:${n}`;
const F = (n: string): string => `demo.frostfire:${n}`;
const W = (n: string): string => `demo.wand:${n}`;
/** Throw something a few metres ahead, then do `then` where it lands. */
const lob = (then: Parameters<typeof carrier>[0]['children'], speed = 8): ReturnType<typeof carrier> =>
  carrier({ speed, duration: 0.6, bodyRadius: 0.2, children: then.map((c) => ({ ...c, when: 'end' as const })), modifiers: [motion.gravity(0.3)] });

export interface UseCase {
  id: string;
  what: string;
  magic: Magic;
  /** Where to aim so the mechanic shows (default: straight at the targets). */
  aim?: Aim;
}

const unpinned: UseCase[] = [
  { id: 'heal-over-time', what: 'healing around the caster for 5 s', magic: magic('demo.wand', [spell(emit({ duration: 5, radius: 3, falloff: 0, channels: [ch(W('healing'), 1)] }))]) },
  { id: 'haste-aura', what: 'allies nearby act faster for 6 s', magic: magic('demo.frostfire', [spell(modify({ duration: 6, radius: 4, channels: [ch(F('haste'), 1, 0.6)] }))]) },
  { id: 'slow-field', what: 'a field ahead that slows whatever is in it', magic: magic('demo.frostfire', [spell(lob([modify({ duration: 6, radius: 3, channels: [ch(F('haste'), 1, -0.6)] })]))]) },
  {
    id: 'stone-wall', what: 'an arc of rock raised ahead',
    magic: magic('ogmr.physical', [spell(carrier({ speed: 6, count: 5, spread: 0.5, fan: 1, duration: 0.5, children: [emit({ when: 'end', radius: 0.6, channels: [ch(P('solid'), 1)] })], modifiers: [motion.gravity(0)] }))]),
  },
  { id: 'flood', what: 'water poured out ahead for 3 s', magic: magic('ogmr.physical', [spell(lob([emit({ duration: 3, radius: 2.5, channels: [ch(P('liquid'), 1)] })]))]) },
  { id: 'freeze', what: 'everything ahead is chilled hard', magic: magic('demo.frostfire', [spell(lob([emit({ duration: 2, radius: 4, falloff: 0.5, channels: [ch(F('frost'), 1)] })]))]) },
  {
    id: 'chain-lightning', what: 'a bolt that seeks creatures and passes through three of them', aim: 'off-target',
    magic: magic('demo.wand', [spell(carrier({ speed: 30, duration: 1.5, children: [emit({ when: 'contact', radius: 1, channels: [ch(W('electricity'), 1)] })], modifiers: [motion.gravity(0), motion.pierce(3), motion.homing(4)], perContact: 1 / (1 + 3) }))]),
  },
  {
    id: 'meteor-storm', what: 'heavy rocks rain down across the field ahead, every half second for 3 s',
    // The aim sweeps from 0.6 rad to one side to 0.6 rad to the other, so the rocks land across the field.
    magic: magic('ogmr.physical', [spell(react({ duration: 3, cooldown: 0.5, perFire: 0.15, sweep: 0.4, children: [carrier({ speed: 14, pitch: 0.4, yaw: -0.6, duration: 3, bodyRadius: 0.3, children: [emit({ when: 'end', radius: 2.5, falloff: 1.5, dir: [1, 0, 0], channels: [ch(P('kinetic'), 0.5), ch(P('cohesion'), 0.3, -1), ch(P('heat'), 0.2)] })] })] }))]),
  },
  {
    id: 'proximity-mine', what: 'a mine thrown ahead that explodes when something moves near it',
    magic: magic('ogmr.physical', [spell(lob([react({ trigger: 'sense', sensor: P('kinetic'), threshold: 30, radius: 2.5, duration: 15, cooldown: 1, perFire: 1, children: [emit({ radius: 3, falloff: 1.5, dir: [1, 0, 0], channels: [ch(P('kinetic'), 0.6), ch(P('cohesion'), 0.4, -1)] })] })], 5))]),
  },
  { id: 'summon-ally', what: 'a creature appears beside the caster', magic: magic('ogmr.physical', [spell(emit({ radius: 1, channels: [ch(P('creature'), 1)] }))]) },
  {
    id: 'earthquake', what: 'the ground ahead shakes and cracks for 3 s',
    magic: magic('ogmr.physical', [spell(lob([emit({ duration: 3, radius: 6, falloff: 0.5, dir: [0, 0, 1], channels: [ch(P('cohesion'), 0.6, -1), ch(P('kinetic'), 0.4)] })], 12))]),
  },
  {
    id: 'delayed-blast', what: 'a charge placed ahead explodes after 2 s',
    magic: magic('ogmr.physical', [spell(lob([carrier({ speed: 0, duration: 2, children: [emit({ when: 'expire', radius: 3.5, falloff: 1.5, dir: [1, 0, 0], channels: [ch(P('cohesion'), 0.5, -1), ch(P('kinetic'), 0.3), ch(P('heat'), 0.2)] })], modifiers: [motion.gravity(0)] })]))]),
  },
  {
    id: 'missile-swarm', what: 'six homing missiles that seek the nearest creatures', aim: 'off-target',
    magic: magic('demo.wand', [spell(carrier({ speed: 15, count: 6, spread: 0.6, duration: 3, children: [emit({ when: 'contact', radius: 1.5, dir: [1, 0, 0], channels: [ch(P('kinetic'), 0.6), ch(P('cohesion'), 0.4, -1)] })], modifiers: [motion.gravity(0), motion.homing(3)] }))]),
  },
  {
    id: 'gravity-well', what: 'heavy gravity ahead that pulls things in',
    magic: magic('ogmr.physical', [spell(lob([modify({ share: 0.5, duration: 4, radius: 4, channels: [ch(P('gravity'), 1, 0.5)] }), emit({ share: 0.5, duration: 4, radius: 4, falloff: 0, dir: [-1, 0, 0], channels: [ch(P('kinetic'), 1)] })], 10))]),
  },
  { id: 'fear-shout', what: 'a frightening shout in a cone ahead', magic: magic('demo.frostfire', [spell(emit({ radius: 6, coneCos: 0.5, channels: [ch(F('fear'), 1)] }))]) },
  { id: 'poison-cloud', what: 'a lingering toxic cloud thrown ahead', magic: magic('demo.wand', [spell(lob([emit({ duration: 4, radius: 3, falloff: 0, channels: [ch(W('poison'), 1)] })]))]) },
];

/** The use cases, pinned to the fixture lexicons as strict validity requires. */
const galleryReg = makeRegistry();
export const GALLERY: UseCase[] = unpinned.map((g) => ({ ...g, magic: pin(g.magic, galleryReg) }));
