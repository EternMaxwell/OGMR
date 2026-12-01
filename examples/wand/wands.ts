/**
 * Example wands for the deck-wand compiler. Each one exercises a mechanic of the Noita coverage
 * study; `noita` lists the Noita spells whose mechanics it reproduces (names only, for the
 * comparison).
 */
import type { Aim } from '../../worlds/scenes.ts';

export interface ExampleWand {
  id: string;
  /** Where to aim so the mechanic shows (default: straight at the targets). */
  aim?: Aim;
  cards: string[];
  spellsPerCast?: number;
  noita: string[];
  shows: string;
}

export const WANDS: ExampleWand[] = [
  { id: 'spark', cards: ['spark'], noita: ['Spark Bolt'], shows: 'one projectile card is one carrier with an end burst' },
  { id: 'trigger', cards: ['spark-trigger', 'bomb'], noita: ['Spark Bolt With Trigger', 'Bomb'], shows: 'a trigger payload is a second spell, relayed on contact only' },
  { id: 'double-trigger', cards: ['spark-double-trigger', 'spark', 'bolt'], noita: ['Spark Bolt With Double Trigger'], shows: 'two payload spells fed by two contact relays' },
  { id: 'timer', cards: ['spark-timer', 'triple', 'spark', 'spark', 'spark'], noita: ['Spark Bolt With Timer', 'Triple Spell'], shows: 'payload at contact or timeout; a continuation flies on after a timeout' },
  { id: 'expiry', aim: 'open', cards: ['spark-expiry', 'explosion'], noita: ['Add Expiration Trigger', 'Explosion'], shows: 'a payload only if the carrier expires' },
  { id: 'add-trigger', cards: ['add-trigger', 'fireball', 'divide-3', 'spark'], noita: ['Add Trigger', 'Fireball', 'Divide By 3'], shows: 'a trigger added by a card; a divided payload' },
  { id: 'multicast', cards: ['double', 'spark', 'bolt'], noita: ['Double Spell'], shows: 'a multicast is sibling spells cast together' },
  { id: 'divide', cards: ['divide-4', 'bolt'], noita: ['Divide By 4'], shows: 'copies are carrier count; the energy splits by itself' },
  { id: 'scatter', cards: ['scatter-triple', 'arrow', 'arrow', 'arrow'], noita: ['Triple Scatter Spell', 'Arrow'], shows: 'fixed deterministic spread instead of random spread' },
  { id: 'formation', cards: ['behind-your-back', 'fireball'], noita: ['Formation - Behind Your Back'], shows: 'a formation is copies at fixed yaws' },
  { id: 'pentagon', cards: ['pentagon', 'spark'], noita: ['Formation - Pentagon'], shows: 'five copies around the caster' },
  { id: 'bounce', aim: 'floor', cards: ['bounce', 'explosive-bounce', 'bolt'], noita: ['Bounce', 'Explosive Bounce'], shows: 'bounces with an explosion at every contact' },
  { id: 'bouncy', aim: 'floor', cards: ['bubble'], noita: ['Bubble Spark', 'Bouncing Burst'], shows: 'a natively bouncy projectile' },
  { id: 'pierce', cards: ['lance'], noita: ['Holy Lance', 'Piercing Shot'], shows: 'passes through bodies, striking each once' },
  { id: 'homing', aim: 'off-target', cards: ['homing', 'spark'], noita: ['Homing', 'Auto-Aim'], shows: 'steers toward the nearest creature the world locates' },
  { id: 'boomerang', cards: ['boomerang', 'disc'], noita: ['Boomerang', 'Disc Projectile'], shows: 'steers back toward the caster' },
  { id: 'pollen', aim: 'off-target', cards: ['pollen'], noita: ['Pollen'], shows: 'a slow homing poison projectile' },
  { id: 'accelerate', cards: ['accelerate', 'anti-gravity', 'arrow'], noita: ['Accelerating Shot', 'Anti-Gravity'], shows: 'speed growth and negative gravity in flight' },
  { id: 'trail', cards: ['fire-trail', 'speed-up', 'bubble'], noita: ['Fire Trail', 'Speed Up'], shows: 'a trail is a start child in the moving frame' },
  { id: 'crit-on-wet', cards: ['crit-on-wet', 'bolt'], noita: ['Critical On Wet (Water) Enemies'], shows: 'a contact react senses the struck target itself' },
  { id: 'carrier-modifiers', cards: ['drag', 'wave', 'orb'], noita: ['Slithering Path', 'Decelerating Shot'], shows: 'carrier modifiers: realised where a world grounds them, reported elsewhere' },
  { id: 'echo', cards: ['bolt', 'echo'], spellsPerCast: 2, noita: ['Alpha'], shows: 'a copy card is resolved by the compiler; OGMR sees two bolts' },
  { id: 'black-hole', cards: ['black-hole'], noita: ['Black Hole'], shows: 'a slow carrier whose trail destroys what is ahead of it' },
  { id: 'expanding', cards: ['expanding-sphere'], noita: ['Expanding Sphere', 'Giga Black Hole'], shows: 'a growing area' },
  { id: 'field', cards: ['low-gravity-field'], noita: ['Circle of Buoyancy'], shows: 'a static field modifier, realised where a world can change gravity' },
  { id: 'materials', cards: ['triple', 'water', 'oil', 'acid'], noita: ['Water', 'Oil', 'Acid'], shows: 'materials are substance deliveries; worlds without them degrade' },
  { id: 'healing', cards: ['healing-circle'], noita: ['Circle of Vigour'], shows: 'healing degrades to repair where there is no health' },
  { id: 'summon', cards: ['summon-creature'], noita: ['Summon Egg', 'Summon Rock Spirit'], shows: 'summoning delivers the root concept creature' },
];
