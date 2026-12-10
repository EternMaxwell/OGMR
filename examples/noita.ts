/**
 * Complete Noita Showcase & Full Catalogue in unmodified `ogmr/0.8` (`examples/noita.ts`).
 *
 * ZERO changes to `src/format/` or `src/performer/`!
 * - `Spell`: Route 2 single-stage Flow DAG (<= 1 driver + <= 4 leaves = 5 nodes)
 * - `Magic`: unbounded `defs` + `instances` + `links` + `join: all`
 * - Lexicon: `ogmr.physical` + `demo.wand`
 *
 * Combines:
 * - 35 handcrafted flagship Noita Spells (preserving all legacy preset IDs)
 * - 338 additional Noita Spells from `examples/noita-catalog.ts`
 *   -> 373 distinct single-spell Noita presets covering **364/364 (100%)** of every expressible
 *      (`Er` + `Ed`) spell across all 8 types of the 422-spell Noita wiki catalogue, plus
 *      9 host-compiled Greek Letter / Spell Duplication demonstrations!
 * - 16 iconic Multi-Spell Noita God-Wands showcasing `Magic` composition (`defs` sharing,
 *   multi-port fan-out, 3-stage timer cascades, and `join: all` convergence).
 */
import { ch, edge, emit, gate, inst, leafSpell, link, magic, modulate, port, propagate, spell } from '../src/format/build.ts';
import { attach, instantiateDef, pin, single, superpose, wire } from '../src/format/compose.ts';
import { projectMagic } from '../src/format/magic.ts';
import type { Magic, Spell } from '../src/format/types.ts';
import { makeRegistry } from '../fixtures/lexicons.ts';
import { motion } from '../kits/physical-carriers.ts';
import { spatial } from '../kits/spatial.ts';
import { compileWand } from './wand/compiler.ts';
import { EXTRA_NOITA_PRESETS, type NoitaGroup, type NoitaPreset, type NoitaType } from './noita-catalog.ts';

export type { NoitaGroup, NoitaPreset, NoitaType };

const P = (n: string): string => `ogmr.physical:${n}`;
const W = (n: string): string => `demo.wand:${n}`;
const LEX = 'demo.wand';

const kin = (w = 1) => ch(P('kinetic'), w);
const heat = (w = 1) => ch(P('heat'), w);
const harm = (w = 1) => ch(P('cohesion'), w, -1);
const rad = (w = 1) => ch(P('radiance'), w);
const elec = (w = 1) => ch(W('electricity'), w);
const freeze = (w = 1) => ch(W('freeze'), w);

const reg = makeRegistry();
const finish = (m: Magic): Magic => pin(projectMagic(m, reg), reg);
const oneSpell = (s: Spell): Magic => finish(magic(LEX, [s]));

// Reusable Spell building blocks for God-Wands
const plasmaCrossSpell = (): Spell =>
  spell(
    [
      gate({ trigger: 'periodic', duration: 2.6, cooldown: 0.12, perFire: 0.08, scope: spatial.sphere(1, 1), aspects: [spatial.sweep(2.4)] }),
      emit({ duration: 0.12, scope: spatial.line(7.5, 0.24, 0.4), channels: [heat(0.45), harm(0.4), rad(0.15)] }),
      emit({ duration: 0.12, scope: spatial.line(7.5, 0.24, 0.4), aspects: [spatial.sweep(Math.PI / 2)], channels: [heat(0.45), harm(0.4), rad(0.15)] }),
    ],
    [edge(0, 'start', 1, 0.5), edge(0, 'start', 2, 0.5)],
  );

const deathCrossSpell = (): Spell =>
  spell(
    [
      emit({ duration: 0.75, scope: spatial.sphere(1.0, 1), channels: [rad(1)] }),
      emit({ onset: 0.75, duration: 0.18, scope: spatial.line(7.5, 0.45, 0.4), channels: [harm(0.55), kin(0.3), heat(0.15)] }),
      emit({ onset: 0.75, duration: 0.18, scope: spatial.wall(7.5, 0.5, 0.4), channels: [harm(0.55), kin(0.3), heat(0.15)] }),
      emit({ onset: 0.75, scope: spatial.sphere(3.2, 1.4), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.5), kin(0.5)] }),
    ],
    [],
    [0.08, 0.34, 0.34, 0.24],
  );

const nukeSpell = (): Spell =>
  spell(
    [
      propagate({ duration: 2.2, scope: spatial.ballistic({ speed: 12, bodyRadius: 0.28 }), modifiers: [motion.gravity(0.9)] }),
      emit({ duration: 0.9, scope: spatial.sphere(2.2, 1.2), aspects: [spatial.growth(3.4)], channels: [heat(0.5), harm(0.35), kin(0.15)] }),
      emit({ scope: spatial.sphere(5.5, 2.0), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.55), kin(0.35), rad(0.1)] }),
      emit({ onset: 0.85, duration: 1.4, scope: spatial.sphere(7.0, 0.6), channels: [ch(P('granular'), 0.55), heat(0.45)] }),
    ],
    [edge(0, 'end', 1, 0.35), edge(0, 'end', 2, 0.5), edge(0, 'end', 3, 0.15)],
  );

const crystalLobSpell = (yaw = 0): Spell =>
  spell(
    [
      propagate({ duration: 0.55, scope: spatial.ballistic({ speed: 11, yaw, bodyRadius: 0.15 }), modifiers: [motion.gravity(0.7)] }),
      port(0),
    ],
    [edge(0, 'end', 1, 1)],
  );

const crystalMineSpell = (): Spell =>
  spell(
    [
      gate({ trigger: 'sense', sensor: P('kinetic'), threshold: 8, duration: 9, cooldown: 0.5, perFire: 1, scope: spatial.sphere(3.4, 1) }),
      emit({ scope: spatial.sphere(3.8, 1.3), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.55), kin(0.45)] }),
    ],
    [edge(0, 'start', 1, 1)],
  );

const chainMagic = (...stages: Spell[]): Magic =>
  finish(
    magic(LEX, stages, {
      instances: stages.map((_, i) => inst(i)),
      entry: stages.map((_, i) => (i === 0 ? 1 : 0)),
      links: Array.from({ length: stages.length - 1 }, (_, i) => link(i, 0, i + 1)),
    }),
  );

const flagshipPresets: NoitaPreset[] = [
  // =========================================================================
  // A. FLAGSHIP NOITA PROJECTILES (20)
  // =========================================================================
  {
    id: 'noita:spark-bolt', title: 'Spark Bolt', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Spark Bolt'], technique: 'ballistic + instant end emit',
    what: 'Noita’s signature starter bolt: fast, crisp kinetic/cohesion impact with subtle drop.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 1.2, scope: spatial.ballistic({ speed: 40, bodyRadius: 0.05 }), modifiers: [motion.gravity(0.05)] }),
        emit({ scope: spatial.sphere(0.65, 1), channels: [kin(0.7), harm(0.3)] }),
      ],
      [edge(0, 'end', 1, 1)],
    )),
  },
  {
    id: 'noita:triplicate-bolt', title: 'Triplicate Bolt', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Triplicate Bolt'], technique: 'propagate count=3 tight fan',
    what: 'Three tight-spread high-velocity pellets firing together in a crisp fan.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 1.1, count: 3, scope: spatial.ballistic({ speed: 36, spread: 0.15, fan: 1, bodyRadius: 0.06 }), modifiers: [motion.gravity(0.1)] }),
        emit({ scope: spatial.sphere(0.55, 1), channels: [kin(0.6), harm(0.4)] }),
      ],
      [edge(0, 'end', 1, 1)],
    )),
  },
  {
    id: 'noita:spitter-bolt', title: 'Spitter Bolt', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Spitter Bolt'], technique: 'short-lifetime burst carrier',
    what: 'Short-lived punchy bolt that pops quickly into a tight kinetic/cohesion burst.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 0.38, scope: spatial.ballistic({ speed: 34, bodyRadius: 0.06 }), modifiers: [motion.gravity(0.15)] }),
        emit({ scope: spatial.sphere(0.9, 1), channels: [kin(0.55), harm(0.45)] }),
      ],
      [edge(0, 'end', 1, 1)],
    )),
  },
  {
    id: 'noita:bouncing-burst', title: 'Bouncing Burst', group: 'projectile', noitaType: 'Projectile', aim: 'floor', featured: true,
    noita: ['Bouncing Burst'], technique: 'bounce(8) + restitution(0.92) + contact reserve',
    what: 'Ricochets rapidly across floors and walls, striking on every bounce.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 3.2, perContact: 0.25, scope: spatial.ballistic({ speed: 24, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.2), motion.bounce(8), motion.restitution(0.92)] }),
        emit({ scope: spatial.sphere(0.7, 1), channels: [kin(0.65), harm(0.35)] }),
      ],
      [edge(0, 'contact', 1, 0.8), edge(0, 'end', 1, 0.2)],
    )),
  },
  {
    id: 'noita:luminous-drill', title: 'Luminous Drill', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Luminous Drill'], technique: 'line scope (3.8m × 0.22m)',
    what: 'Pinpoint concentrated laser beam that carves straight through rock and enemies.',
    magic: oneSpell(leafSpell(
      emit({ duration: 0.14, scope: spatial.line(3.8, 0.22, 0.3), channels: [harm(0.65), rad(0.2), kin(0.15)] }),
    )),
  },
  {
    id: 'noita:plasma-beam', title: 'Plasma Beam', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Plasma Beam'], technique: 'delayed onset + sustained line emitter',
    what: 'Brief telegraph glow followed by a searing 11m sustained plasma beam.',
    magic: oneSpell(spell(
      [
        emit({ duration: 0.25, scope: spatial.line(11, 0.12, 0.2), channels: [rad(1)] }),
        emit({ onset: 0.25, duration: 2.2, scope: spatial.line(11, 0.3, 0.2), channels: [heat(0.5), harm(0.35), rad(0.15)] }),
      ],
      [],
      [0.06, 0.94],
    )),
  },
  {
    id: 'noita:plasma-beam-cross', title: 'Plasma Beam Cross', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Plasma Beam Cross'], technique: 'periodic gate + sweep aspect (evolveLocus) + line beams',
    what: 'Rotating cross of searing plasma beams sweeping continuously around the cast point.',
    magic: oneSpell(plasmaCrossSpell()),
  },
  {
    id: 'noita:giga-death-cross', title: 'Giga Death Cross', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Giga Death Cross'], technique: 'delayed telegraph + orthogonal line/wall cross blast',
    what: 'Hovers with a quiet warning pulse, then detonates in a huge cross-shaped laser explosion.',
    magic: oneSpell(deathCrossSpell()),
  },
  {
    id: 'noita:chainsaw', title: 'Chainsaw', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Chainsaw'], technique: 'instant tight-cone melee cut',
    what: 'Brutal zero-delay close-quarters slice — iconic Noita rapid-fire finisher.',
    magic: oneSpell(leafSpell(
      emit({ scope: spatial.cone(2.0, 0.5, 0.4), channels: [harm(0.72), kin(0.28)] }),
    )),
  },
  {
    id: 'noita:lightning-bolt', title: 'Lightning Bolt', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Lightning Bolt'], technique: 'high-speed piercing carrier + electricity shockwave',
    what: 'Blinding high-speed electrical arc that explodes on impact with thunderous force.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 0.45, perContact: 0.5, scope: spatial.ballistic({ speed: 55, bodyRadius: 0.12 }), modifiers: [motion.gravity(0), motion.pierce(2)] }),
        emit({ scope: spatial.line(4.5, 0.25, 0.4), channels: [elec(0.8), rad(0.2)] }),
        emit({ scope: spatial.sphere(2.8, 1.2), aspects: spatial.dir([1, 0, 0]), channels: [elec(0.65), kin(0.35)] }),
      ],
      [edge(0, 'start', 1, 0.15), edge(0, 'contact', 2, 0.45), edge(0, 'end', 2, 0.4)],
    )),
  },
  {
    id: 'noita:glowing-lance', title: 'Glowing Lance', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Glowing Lance'], technique: 'pierce(5) + zero-gravity lance',
    what: 'High-velocity piercing energy spear punching cleanly through a whole row of enemies.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 1.0, perContact: 0.3, scope: spatial.ballistic({ speed: 58, bodyRadius: 0.06 }), modifiers: [motion.gravity(0), motion.pierce(5)] }),
        emit({ scope: spatial.sphere(0.65, 1), channels: [harm(0.65), kin(0.25), rad(0.1)] }),
      ],
      [edge(0, 'contact', 1, 0.85), edge(0, 'end', 1, 0.15)],
    )),
  },
  {
    id: 'noita:giga-disc', title: 'Giga Disc Projectile', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Giga Disc Projectile'], technique: 'recall(6) + bounce(4) + pierce(2)',
    what: 'Notoriously lethal sawblade that slices forward, bounces, then boomerangs back toward its caster.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 3.2, perContact: 0.3, scope: spatial.ballistic({ speed: 22, bodyRadius: 0.24 }), modifiers: [motion.gravity(0), motion.recall(6), motion.bounce(4), motion.restitution(0.9), motion.pierce(2)] }),
        emit({ scope: spatial.sphere(0.95, 1), channels: [harm(0.82), kin(0.18)] }),
      ],
      [edge(0, 'contact', 1, 0.85), edge(0, 'end', 1, 0.15)],
    )),
  },
  {
    id: 'noita:unstable-crystal', title: 'Unstable Crystal', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Unstable Crystal'], technique: 'Magic 2-stage: lobbed crystal -> proximity sense mine',
    what: 'Lobbed crystal that rests silently and detonates when any moving creature passes nearby.',
    magic: chainMagic(crystalLobSpell(0), crystalMineSpell()),
  },
  {
    id: 'noita:freezing-gaze', title: 'Freezing Gaze', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Freezing Gaze'], technique: '12-pellet level cone volley of freeze (-heat)',
    what: 'Shattering 12-shard fan of cryogenic projectiles that flash-freeze targets in place.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 0.9, count: 12, scope: spatial.ballistic({ speed: 28, spread: 0.45, fan: 1, bodyRadius: 0.06 }), modifiers: [motion.gravity(0.05)] }),
        emit({ scope: spatial.sphere(0.65, 1), channels: [freeze(0.75), kin(0.25)] }),
      ],
      [edge(0, 'end', 1, 1)],
    )),
  },
  {
    id: 'noita:propane-tank', title: 'Propane Tank', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Propane Tank'], technique: 'thrust + high jitter + violent freezing blast',
    what: 'Wildly fishtailing pressurized canister that careens erratically and erupts in freezing shrapnel.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 2.2, scope: spatial.ballistic({ speed: 9, bodyRadius: 0.25 }), modifiers: [motion.gravity(0.5), motion.thrust(2.8), motion.jitter(0.9)] }),
        emit({ duration: 1.5, scope: spatial.sphere(0.8, 1), channels: [freeze(1)] }),
        emit({ scope: spatial.sphere(4.6, 1.4), aspects: spatial.dir([1, 0, 0]), channels: [freeze(0.45), harm(0.35), kin(0.2)] }),
      ],
      [edge(0, 'start', 1, 0.1), edge(0, 'end', 2, 0.9)],
    )),
  },
  {
    id: 'noita:black-hole', title: 'Black Hole', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Black Hole'], technique: 'slow piercing singularity + vortex pull + terrain eater',
    what: 'Slow, unstoppable void orb that pulls debris inward and carves a clean tunnel through rock.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 4.5, scope: spatial.ballistic({ speed: 3.4, bodyRadius: 0.48 }), modifiers: [motion.gravity(0), motion.pierce(12)] }),
        emit({ duration: 4.5, scope: spatial.sphere(2.4, 0.4), aspects: spatial.dir([-0.8, 0, 0.6]), channels: [harm(0.65), kin(0.35)] }),
        modulate({ duration: 4.0, scope: spatial.sphere(3.5, 1), channels: [ch(P('gravity'), 1, -0.7)] }),
      ],
      [edge(0, 'start', 1, 0.8), edge(0, 'start', 2, 0.2)],
    )),
  },
  {
    id: 'noita:pollen', title: 'Pollen', group: 'projectile', noitaType: 'Projectile', aim: 'off-target', featured: true,
    noita: ['Pollen'], technique: 'count=4 homing toxin spores',
    what: 'Four drifting homing spores that seek nearby enemies and burst with poison.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 5.0, count: 4, scope: spatial.ballistic({ speed: 6, spread: 0.4, fan: 1, bodyRadius: 0.06 }), modifiers: [motion.gravity(0), motion.homing(3.2)] }),
        emit({ scope: spatial.sphere(0.8, 1), channels: [ch(W('poison'), 0.75), kin(0.25)] }),
      ],
      [edge(0, 'end', 1, 1)],
    )),
  },
  {
    id: 'noita:meteor', title: 'Meteor', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Meteor'], technique: 'Magic 2-stage: flaming meteor + blast -> 8 molten shrapnel',
    what: 'Blazing celestial rock that leaves a scorching trail and shatters into 8 molten fragments.',
    magic: chainMagic(
      spell(
        [
          propagate({ duration: 2.2, scope: spatial.ballistic({ speed: 20, bodyRadius: 0.3 }), modifiers: [motion.gravity(0.8)] }),
          emit({ duration: 2.2, scope: spatial.sphere(1.0, 1), channels: [heat(0.7), ch(W('lava'), 0.3)] }),
          emit({ scope: spatial.sphere(5.2, 1.4), aspects: spatial.dir([1, 0, 0]), channels: [heat(0.45), harm(0.35), kin(0.2)] }),
          port(0),
        ],
        [edge(0, 'start', 1, 0.1), edge(0, 'end', 2, 0.6), edge(0, 'end', 3, 0.3)],
      ),
      spell(
        [
          propagate({ duration: 0.65, count: 8, scope: spatial.ballistic({ speed: 12, spread: Math.PI, fan: 1, bodyRadius: 0.1 }), modifiers: [motion.gravity(0.7)] }),
          emit({ scope: spatial.sphere(1.4, 1), channels: [heat(0.6), ch(W('lava'), 0.4)] }),
        ],
        [edge(0, 'end', 1, 1)],
      ),
    ),
  },
  {
    id: 'noita:nuke', title: 'Nuke', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Nuke'], technique: '4-node Flow DAG: lob -> growing fireball + shockwave + delayed fallout',
    what: 'Cataclysmic warhead: expanding plasma sphere, 9.5m blast wave, and delayed falling rubble.',
    magic: oneSpell(nukeSpell()),
  },
  {
    id: 'noita:holy-bomb', title: 'Holy Bomb', group: 'projectile', noitaType: 'Projectile', featured: true,
    noita: ['Holy Bomb'], technique: 'bouncing timed warhead -> expire-only radiant mega-blast',
    what: 'Heavy bouncing sacred bomb that waits its full fuse before unleashing a golden shockwave.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 2.2, scope: spatial.ballistic({ speed: 9, bodyRadius: 0.28 }), modifiers: [motion.gravity(0.85), motion.bounce(4), motion.restitution(0.6)] }),
        emit({ duration: 2.2, scope: spatial.sphere(1.2, 1), channels: [rad(1)] }),
        emit({ scope: spatial.sphere(6.8, 1.4), aspects: spatial.dir([1, 0, 0]), channels: [harm(0.45), kin(0.35), rad(0.2)] }),
      ],
      [edge(0, 'start', 1, 0.08), edge(0, 'expire', 2, 0.92)],
    )),
  },

  // =========================================================================
  // B. FLAGSHIP STATIC PROJECTILES, MATERIALS & UTILITIES (8)
  // =========================================================================
  {
    id: 'noita:rain-cloud', title: 'Rain Cloud', group: 'static', noitaType: 'Static Projectile', featured: true,
    noita: ['Rain Cloud'], technique: 'periodic gate pouring liquid rain',
    what: 'Conjures a sustained raincloud that drenches enemies (priming Crit-on-Wet!) and fills sand basins.',
    magic: oneSpell(spell(
      [
        gate({ trigger: 'periodic', duration: 6, cooldown: 0.35, perFire: 0.14, scope: spatial.sphere(3.2, 0) }),
        emit({ scope: spatial.sphere(3.4, 0.4), channels: [ch(P('liquid'), 1)] }),
      ],
      [edge(0, 'start', 1, 1)],
    )),
  },
  {
    id: 'noita:thundercloud', title: 'Thundercloud', group: 'static', noitaType: 'Static Projectile', featured: true,
    noita: ['Thundercloud'], technique: 'periodic gate combining rain + periodic lightning strikes',
    what: 'Storm cloud that soaks the battlefield and periodically smites beneath it with lightning bolts.',
    magic: oneSpell(spell(
      [
        gate({ trigger: 'periodic', duration: 6, cooldown: 0.7, perFire: 0.2, scope: spatial.sphere(3.8, 0) }),
        emit({ scope: spatial.sphere(3.8, 0.5), channels: [ch(P('liquid'), 1)] }),
        emit({ scope: spatial.line(6.5, 0.35, 0.4), channels: [elec(0.75), kin(0.25)] }),
      ],
      [edge(0, 'start', 1, 0.35), edge(0, 'start', 2, 0.65)],
    )),
  },
  {
    id: 'noita:circle-of-vigour', title: 'Circle of Vigour', group: 'static', noitaType: 'Static Projectile', featured: true,
    noita: ['Circle of Vigour'], technique: 'sustained healing/repair sanctuary',
    what: 'Warm restorative aura that continuously heals wounded allies and mends cracked structures.',
    magic: oneSpell(leafSpell(
      emit({ duration: 5, scope: spatial.sphere(3.5, 0), channels: [ch(W('healing'), 1)] }),
    )),
  },
  {
    id: 'noita:circle-of-stillness', title: 'Circle of Stillness', group: 'static', noitaType: 'Static Projectile', featured: true,
    noita: ['Circle of Stillness'], technique: 'simultaneous freeze field + drag slow',
    what: 'Wide cryogenic ring that flash-freezes everything inside and slows motion.',
    magic: oneSpell(spell(
      [
        emit({ duration: 4.5, scope: spatial.sphere(4.5, 0.4), channels: [freeze(1)] }),
        modulate({ duration: 4.5, scope: spatial.sphere(4.5, 0.4), channels: [ch(P('drag'), 1, 0.8)] }),
      ],
      [],
      [0.75, 0.25],
    )),
  },
  {
    id: 'noita:circle-of-buoyancy', title: 'Circle of Buoyancy', group: 'static', noitaType: 'Static Projectile', featured: true,
    noita: ['Circle of Buoyancy'], technique: 'M2 anti-gravity modulation zone',
    what: 'Reversible zero/negative-gravity zone that lifts crates, debris, and projectiles skyward.',
    magic: oneSpell(leafSpell(
      modulate({ duration: 6, scope: spatial.sphere(4.5, 1), channels: [ch(P('gravity'), 1, -0.85)] }),
    )),
  },
  {
    id: 'noita:circle-of-acid', title: 'Circle of Acid', group: 'material', noitaType: 'Material', featured: true,
    noita: ['Circle of Acid'], technique: 'expanding growth aspect + corrosive acid',
    what: 'Growing pool of sizzling acid that eats through terrain and enemies alike.',
    magic: oneSpell(leafSpell(
      emit({ duration: 3.5, scope: spatial.sphere(1.4, 0.4), aspects: [spatial.growth(3.0)], channels: [ch(W('acid'), 1)] }),
    )),
  },
  {
    id: 'noita:sea-of-lava', title: 'Sea Of Lava', group: 'material', noitaType: 'Material', featured: true,
    noita: ['Sea Of Lava'], technique: 'ring + sphere sustained lava deluge',
    what: 'Floods a wide ring and basin with blistering molten lava.',
    magic: oneSpell(spell(
      [
        emit({ duration: 3.0, scope: spatial.shell(4.8, 1.5, 0.4), channels: [ch(W('lava'), 0.75), heat(0.25)] }),
        emit({ duration: 2.0, scope: spatial.sphere(3.0, 0.5), channels: [ch(W('lava'), 0.8), heat(0.2)] }),
      ],
      [],
      [0.65, 0.35],
    )),
  },
  {
    id: 'noita:summon-wall', title: 'Summon Wall', group: 'utility', noitaType: 'Utility', featured: true,
    noita: ['Summon Wall'], technique: 'wall scope solid material creation',
    what: 'Raises an instant slab of solid rock directly across the line of fire.',
    magic: oneSpell(leafSpell(
      emit({ scope: spatial.wall(5.5, 0.6, 0), channels: [ch(P('solid'), 1)] }),
    )),
  },

  // =========================================================================
  // C. FLAGSHIP MODIFIERS & LARPA (7 — multi-stage mechanics composed in Magic!)
  // =========================================================================
  {
    id: 'noita:fireball-thrower', title: 'Fireball Thrower', group: 'modifier', noitaType: 'Projectile Modifier', featured: true,
    noita: ['Fireball Thrower'], technique: 'Magic 3-stage: carrier -> periodic gate -> swappable radial fireballs',
    what: 'A slow carrier that sprays explosive fireballs outward every 0.28s throughout its flight.',
    magic: chainMagic(
      spell(
        [
          propagate({ duration: 3.2, scope: spatial.ballistic({ speed: 9, bodyRadius: 0.16 }), modifiers: [motion.gravity(0.05)] }),
          port(0),
          emit({ scope: spatial.sphere(1.8, 1), channels: [heat(0.6), kin(0.25), harm(0.15)] }),
        ],
        [edge(0, 'start', 1, 0.85), edge(0, 'end', 2, 0.15)],
      ),
      spell([gate({ trigger: 'periodic', onset: 0.18, duration: 3.0, cooldown: 0.28, perFire: 0.22, scope: spatial.sphere(1, 1) }), port(0)], [edge(0, 'start', 1, 1)]),
      spell(
        [
          propagate({ duration: 0.75, count: 4, scope: spatial.ballistic({ speed: 12, spread: Math.PI, fan: 1, bodyRadius: 0.1 }), modifiers: [motion.gravity(0.2)] }),
          emit({ scope: spatial.sphere(1.8, 1), channels: [heat(0.6), kin(0.25), harm(0.15)] }),
        ],
        [edge(0, 'end', 1, 1)],
      ),
    ),
  },
  {
    id: 'noita:orbit-larpa', title: 'Orbit Larpa', group: 'modifier', noitaType: 'Projectile Modifier', featured: true,
    noita: ['Orbit Larpa'], technique: 'Magic 3-stage: carrier -> periodic gate -> orbiting spark-copies',
    what: 'Launches an electric orb surrounded by periodic orbiting spark-copies.',
    magic: chainMagic(
      spell(
        [
          propagate({ duration: 3.2, scope: spatial.ballistic({ speed: 8, bodyRadius: 0.2 }), modifiers: [motion.gravity(0)] }),
          port(0),
          emit({ scope: spatial.sphere(1.2, 1), channels: [elec(0.6), kin(0.4)] }),
        ],
        [edge(0, 'start', 1, 0.8), edge(0, 'end', 2, 0.2)],
      ),
      spell([gate({ trigger: 'periodic', onset: 0.18, duration: 3.0, cooldown: 0.35, perFire: 0.22, scope: spatial.sphere(1, 1) }), port(0)], [edge(0, 'start', 1, 1)]),
      spell(
        [
          propagate({ duration: 0.9, count: 2, scope: spatial.ballistic({ speed: 10, spread: Math.PI, fan: 1, bodyRadius: 0.08 }), modifiers: [motion.gravity(0), ch(W('orbit'), 0.05, 0.5)] }),
          emit({ scope: spatial.sphere(1.2, 1), channels: [elec(0.6), kin(0.4)] }),
        ],
        [edge(0, 'end', 1, 1)],
      ),
    ),
  },
  {
    id: 'noita:chaos-larpa', title: 'Chaos Larpa', group: 'modifier', noitaType: 'Projectile Modifier', featured: true,
    noita: ['Chaos Larpa'], technique: 'Magic 3-stage: carrier -> periodic gate -> high-jitter clones',
    what: 'Sprays erratic high-jitter clones in random directions all along the primary bolt’s flight.',
    magic: chainMagic(
      spell(
        [
          propagate({ duration: 2.8, scope: spatial.ballistic({ speed: 12, bodyRadius: 0.14 }), modifiers: [motion.gravity(0.1)] }),
          port(0),
          emit({ scope: spatial.sphere(1.1, 1), channels: [kin(0.5), harm(0.5)] }),
        ],
        [edge(0, 'start', 1, 0.82), edge(0, 'end', 2, 0.18)],
      ),
      spell([gate({ trigger: 'periodic', duration: 2.6, cooldown: 0.25, perFire: 0.2, scope: spatial.sphere(1, 1) }), port(0)], [edge(0, 'start', 1, 1)]),
      spell(
        [
          propagate({ duration: 0.8, count: 3, scope: spatial.ballistic({ speed: 14, spread: Math.PI, fan: 1, bodyRadius: 0.07 }), modifiers: [motion.gravity(0.1), motion.jitter(0.9)] }),
          emit({ scope: spatial.sphere(1.1, 1), channels: [kin(0.5), harm(0.5)] }),
        ],
        [edge(0, 'end', 1, 1)],
      ),
    ),
  },
  {
    id: 'noita:downwards-bolt-bundle', title: 'Downwards Bolt Bundle', group: 'modifier', noitaType: 'Projectile Modifier', featured: true,
    noita: ['Downwards Bolt Bundle'], technique: 'Magic 2-stage: high arc -> 6 downward-diving bolts',
    what: 'Arcs up over obstacles, then splits into 6 steep downward-diving bolts.',
    magic: chainMagic(
      spell([propagate({ duration: 0.65, scope: spatial.ballistic({ speed: 16, pitch: 0.35, bodyRadius: 0.12 }), modifiers: [motion.gravity(0.3)] }), port(0)], [edge(0, 'end', 1, 1)]),
      spell(
        [
          propagate({ duration: 1.4, count: 6, scope: spatial.ballistic({ speed: 24, pitch: -0.95, spread: 0.5, fan: 1, bodyRadius: 0.07 }), modifiers: [motion.gravity(0.6)] }),
          emit({ scope: spatial.sphere(1.3, 1), channels: [harm(0.5), kin(0.5)] }),
        ],
        [edge(0, 'end', 1, 1)],
      ),
    ),
  },
  {
    id: 'noita:quantum-split', title: 'Quantum Split', group: 'modifier', noitaType: 'Projectile Modifier', featured: true,
    noita: ['Quantum Split'], technique: 'count=3 tight wave-weaving parallel copies',
    what: 'Splits one shot into three tightly interwoven wave-oscillating quantum bolts.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 2.2, count: 3, scope: spatial.ballistic({ speed: 22, spread: 0.18, fan: 1, bodyRadius: 0.08 }), modifiers: [motion.gravity(0), ch(W('wave'), 0.06, 0.55)] }),
        emit({ scope: spatial.sphere(1.2, 1), channels: [elec(0.55), kin(0.45)] }),
      ],
      [edge(0, 'end', 1, 1)],
    )),
  },
  {
    id: 'noita:matter-eater-bolt', title: 'Matter Eater', group: 'modifier', noitaType: 'Projectile Modifier', featured: true,
    noita: ['Matter Eater'], technique: 'pierce + start continuous cohesion-dissolving aura',
    what: 'Fast drilling projectile that continuously erases rock walls right ahead of its nose.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 2.4, scope: spatial.ballistic({ speed: 16, bodyRadius: 0.16 }), modifiers: [motion.gravity(0), motion.pierce(8)] }),
        emit({ duration: 2.4, scope: spatial.sphere(1.3, 0), channels: [harm(1)] }),
        emit({ scope: spatial.sphere(1.2, 1), channels: [kin(0.6), harm(0.4)] }),
      ],
      [edge(0, 'start', 1, 0.7), edge(0, 'end', 2, 0.3)],
    )),
  },
  {
    id: 'noita:crit-on-burning', title: 'Critical On Burning', group: 'modifier', noitaType: 'Projectile Modifier', featured: true,
    noita: ['Critical On Burning'], technique: 'Magic 2-stage: fire-trail bolt -> contact heat sense crit',
    what: 'Ignites targets along its flight path and triggers a heavy critical strike on burning foes.',
    magic: chainMagic(
      spell(
        [
          propagate({ duration: 1.8, scope: spatial.ballistic({ speed: 26, bodyRadius: 0.1 }), modifiers: [motion.gravity(0.1)] }),
          emit({ duration: 1.8, scope: spatial.sphere(0.8, 1), channels: [heat(1)] }),
          emit({ scope: spatial.sphere(1.0, 1), channels: [heat(0.5), kin(0.5)] }),
          port(0),
        ],
        [edge(0, 'start', 1, 0.12), edge(0, 'end', 2, 0.38), edge(0, 'contact', 3, 0.5)],
      ),
      spell(
        [
          gate({ trigger: 'sense', sensor: P('heat'), threshold: 5, duration: 0, scope: spatial.sphere(1.3, 1) }),
          emit({ scope: spatial.sphere(1.8, 1), channels: [harm(0.75), heat(0.25)] }),
        ],
        [edge(0, 'start', 1, 1)],
      ),
    ),
  },
];

// =========================================================================
// D. LEGENDARY MULTI-SPELL NOITA GOD-WANDS (`Magic` defs/instances/links/join) (16)
// =========================================================================
const godWandPresets: NoitaPreset[] = [
  {
    id: 'noita-wand:trigger-plasma-cross', title: 'Trigger → Plasma Cross', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Spark Bolt With Trigger', 'Plasma Beam Cross'], technique: 'Magic link: contact port -> rotating beam cross',
    what: 'Delivers a deadly spinning Plasma Beam Cross safely at long range on contact.',
    magic: finish(compileWand(['spark-trigger', 'plasma-beam-cross']).magic),
  },
  {
    id: 'noita-wand:trigger-giga-death-cross', title: 'Trigger → Giga Death Cross', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Spark Bolt With Trigger', 'Giga Death Cross'], technique: 'Magic link: trigger bolt -> delayed cross explosion',
    what: 'Plants a delayed Giga Death Cross directly on the struck enemy via Spark Trigger.',
    magic: finish(compileWand(['spark-trigger', 'death-cross']).magic),
  },
  {
    id: 'noita:homing-damage-mist', title: 'Homing Damage Mist', group: 'god-wand', noitaType: 'God-Wand', aim: 'off-target', featured: true,
    noita: ['Toxic Mist', 'Homing', 'Damage Field'], technique: 'slow homing piercing mist + continuous damage field',
    what: 'Classic Noita god-combo: slow homing toxic cloud carrying a lethal continuous damage field.',
    magic: oneSpell(spell(
      [
        propagate({ duration: 5.5, scope: spatial.ballistic({ speed: 4.5, bodyRadius: 0.25 }), modifiers: [motion.gravity(0), motion.homing(3.8), motion.pierce(10)] }),
        emit({ duration: 5.5, scope: spatial.sphere(2.3, 0.4), channels: [harm(0.65), ch(W('poison'), 0.35)] }),
      ],
      [edge(0, 'start', 1, 1)],
    )),
  },
  {
    id: 'noita-wand:homing-mist-fireball-thrower', title: 'Homing Mist + Fireball Thrower', group: 'god-wand', noitaType: 'God-Wand', aim: 'off-target', featured: true,
    noita: ['Toxic Mist', 'Homing', 'Damage Field', 'Fireball Thrower'], technique: 'Magic 3-stage: homing mist -> periodic gate -> radial fireballs',
    what: 'Legendary boss-melter: slow homing mist with damage field AND periodic radial fireballs.',
    magic: chainMagic(
      spell(
        [
          propagate({ duration: 5.0, scope: spatial.ballistic({ speed: 4.5, bodyRadius: 0.25 }), modifiers: [motion.gravity(0), motion.homing(3.6), motion.pierce(8)] }),
          emit({ duration: 5.0, scope: spatial.sphere(2.2, 0.4), channels: [harm(0.6), ch(W('poison'), 0.4)] }),
          port(0),
        ],
        [edge(0, 'start', 1, 0.45), edge(0, 'start', 2, 0.55)],
      ),
      spell([gate({ trigger: 'periodic', onset: 0.35, duration: 4.5, cooldown: 0.45, perFire: 0.2, scope: spatial.sphere(1, 1) }), port(0)], [edge(0, 'start', 1, 1)]),
      spell(
        [
          propagate({ duration: 0.7, count: 4, scope: spatial.ballistic({ speed: 12, spread: Math.PI, fan: 1, bodyRadius: 0.1 }), modifiers: [motion.gravity(0.15)] }),
          emit({ scope: spatial.sphere(1.8, 1), channels: [heat(0.55), harm(0.25), kin(0.2)] }),
        ],
        [edge(0, 'end', 1, 1)],
      ),
    ),
  },
  {
    id: 'noita-wand:double-trigger-freeze-chainsaw', title: 'Double Trigger → Freeze + Chainsaw', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Spark Bolt With Double Trigger', 'Freezing Gaze', 'Chainsaw'], technique: 'Magic fan-out: 1 contact port -> freeze volley + instant chainsaw',
    what: 'Classic freeze-melee one-shot: spark hits, flash-freezes, and instantly chainsaws the target.',
    magic: finish(compileWand(['spark-double-trigger', 'freezing-gaze', 'chainsaw']).magic),
  },
  {
    id: 'noita-wand:divide4-explosive-bounce', title: 'Divide×4 Explosive Bounce Fireball', group: 'god-wand', noitaType: 'God-Wand', aim: 'floor', featured: true,
    noita: ['Divide By 4', 'Bounce', 'Explosive Bounce', 'Fireball'], technique: 'Divide-4 count + bounce contact blasts',
    what: 'Four bouncing fireballs carpeting the room in rapid explosions on every surface hit.',
    magic: finish(compileWand(['divide-4', 'bounce', 'explosive-bounce', 'fireball']).magic),
  },
  {
    id: 'noita-wand:long-distance-luminous-drill', title: 'Long-Distance Luminous Drill', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Long-Distance Cast', 'Luminous Drill'], technique: 'piercing ghost relay -> line beam through walls',
    what: 'Punches an invisible relay through solid walls and fires a Luminous Drill on the other side.',
    magic: finish(compileWand(['long-distance', 'luminous-drill']).magic),
  },
  {
    id: 'noita-wand:timer-fireworks-cascade', title: '3-Stage Timer Fireworks Cascade', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Spark Bolt With Timer', 'Triple Spell', 'Fireworks!'], technique: 'Magic defs reuse: 3-deep timer tree sharing 2 SpellDefs',
    what: 'Timer bolt splits in midair into 3 timed rockets, each bursting into fiery stars.',
    magic: finish((() => {
      const stage = (yaw: number, dur: number, speed: number): Spell =>
        spell(
          [
            propagate({ duration: dur, scope: spatial.ballistic({ speed, yaw, bodyRadius: 0.1 }), modifiers: [motion.gravity(0.15)] }),
            emit({ scope: spatial.sphere(1.2, 1), channels: [heat(0.5), rad(0.5)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 0.2), edge(0, 'end', 2, 0.8)],
        );
      const starBurst = spell(
        [
          propagate({ duration: 0.45, count: 6, scope: spatial.ballistic({ speed: 11, spread: Math.PI, fan: 1, bodyRadius: 0.08 }), modifiers: [motion.gravity(0.3)] }),
          emit({ scope: spatial.sphere(1.5, 1), channels: [heat(0.45), elec(0.35), kin(0.2)] }),
        ],
        [edge(0, 'end', 1, 1)],
      );
      let m = single(LEX, stage(0, 0.45, 18), reg);
      for (const y of [-0.55, 0, 0.55]) m = attach(m, { instance: 0, port: 0 }, single(LEX, stage(y, 0.45, 14), reg), reg, 1 / 3);
      m = superpose(m, single(LEX, starBurst, reg), 1, reg);
      const burstDefIdx = m.instances.at(-1)!.spell;
      m = wire(m, { instance: 1, port: 0 }, 4, reg);
      m = instantiateDef(m, burstDefIdx, reg);
      m = wire(m, { instance: 2, port: 0 }, 5, reg);
      m = instantiateDef(m, burstDefIdx, reg);
      m = wire(m, { instance: 3, port: 0 }, 6, reg);
      return m;
    })()),
  },
  {
    id: 'noita-wand:unstable-crystal-pentagon', title: 'Pentagon Unstable Crystal Field', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Formation - Pentagon', 'Unstable Crystal'], technique: 'Magic: 5 lobbed arms -> 5 mines sharing 1 Proximity Mine SpellDef',
    what: 'Deploys a 5-point minefield of proximity-sensing Unstable Crystals around the caster.',
    magic: finish((() => {
      const arms = Array.from({ length: 5 }, (_, k) => crystalLobSpell((2 * Math.PI * k) / 5));
      const mine = crystalMineSpell();
      const defs = [...arms, mine];
      const instances = [...arms.map((_, k) => inst(k)), ...arms.map(() => inst(5))];
      const entry = [...arms.map(() => 0.2), ...arms.map(() => 0)];
      const links = arms.map((_, k) => link(k, 0, 5 + k));
      return magic(LEX, defs, { instances, entry, links });
    })()),
  },
  {
    id: 'noita-wand:trigger-nuke-escape', title: 'Trigger → Nuke', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Spark Bolt With Trigger', 'Nuke'], technique: 'Magic link: long-range contact delivery of 3-phase Nuke',
    what: 'Safely delivers a full Nuke (expanding fireball + shockwave + rubble) at the impact point.',
    magic: finish(compileWand(['spark-trigger', 'nuke']).magic),
  },
  {
    id: 'noita-wand:pincer-lightning-arc', title: 'Twin Pincer Thunder Convergence', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Formation - Bifurcated', 'Homing', 'Lightning Bolt', 'Thunder Charge'], technique: 'Magic exclusive join: all + mergeLoci convergence',
    what: 'Two bifurcated homing lightning arcs converge on the target and fuse (`join: all`) into a Thunder Charge.',
    magic: finish((() => {
      const wing = (yaw: number): Spell =>
        spell(
          [
            propagate({ duration: 1.0, scope: spatial.ballistic({ speed: 14, yaw, bodyRadius: 0.1 }), modifiers: [motion.gravity(0), motion.homing(3.5)] }),
            emit({ scope: spatial.sphere(1.0, 1), channels: [elec(1)] }),
            port(0),
          ],
          [edge(0, 'end', 1, 0.25), edge(0, 'end', 2, 0.75)],
        );
      const thunder = leafSpell(
        emit({ scope: spatial.sphere(4.2, 1.3), aspects: spatial.dir([1, 0, 0]), channels: [elec(0.55), kin(0.3), harm(0.15)] }),
      );
      let m = superpose(single(LEX, wing(0.65), reg), single(LEX, wing(-0.65), reg), 0.5, reg);
      m = superpose(m, single(LEX, thunder, reg, { join: 'all', window: 1.6 }), 1, reg);
      m = wire(m, { instance: 0, port: 0 }, 2, reg);
      return wire(m, { instance: 1, port: 0 }, 2, reg);
    })()),
  },
  {
    id: 'noita-wand:teleport-luminous-dig', title: 'Teleport + Luminous Drill Travel Wand', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Small Teleport Bolt', 'Luminous Drill', 'Double Spell'], technique: 'Magic parallel cast: instant wall drill + blink warp',
    what: 'End-game Noita parallel-world travel wand: carves stone ahead while blinking straight through.',
    magic: finish((() => {
      const drill = leafSpell(emit({ duration: 0.14, scope: spatial.line(5.2, 0.35, 0.25), channels: [harm(0.75), rad(0.25)] }));
      const blink = spell([
        propagate({ duration: 0.22, scope: spatial.ballistic({ speed: 52, bodyRadius: 0.05 }), modifiers: [motion.gravity(0), motion.pierce(4)] }),
        emit({ scope: spatial.sphere(0.9, 0.8), channels: [ch(W('teleport'), 0.85), rad(0.15)] }),
      ], [edge(0, 'end', 1, 1)]);
      return superpose(single(LEX, drill, reg), single(LEX, blink, reg), 0.55, reg);
    })()),
  },
  {
    id: 'noita-wand:boomerang-vigour-sanctuary', title: 'Boomerang Circle of Vigour', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Boomerang', 'Healing Bolt', 'Circle of Vigour'], technique: 'Magic link: recalling carrier -> mobile healing sanctuary',
    what: 'Classic god-run healing wand: curves straight back to the caster and blooms a Circle of Vigour.',
    magic: finish((() => {
      const boom = spell([
        propagate({ duration: 0.9, scope: spatial.ballistic({ speed: 16, bodyRadius: 0.08 }), modifiers: [motion.gravity(0), motion.recall(5.5)] }),
        emit({ scope: spatial.sphere(1.0, 1), channels: [ch(W('healing'), 1)] }),
        port(0),
      ], [edge(0, 'end', 1, 0.2), edge(0, 'end', 2, 0.8)]);
      const circle = leafSpell(emit({ duration: 4.5, scope: spatial.sphere(3.6, 0.2), channels: [ch(W('healing'), 0.8), ch(W('shield'), 0.2)] }));
      return attach(single(LEX, boom, reg), { instance: 0, port: 0 }, single(LEX, circle, reg), reg);
    })()),
  },
  {
    id: 'noita-wand:chain-bolt-thundercloud', title: 'Chain Bolt → Thundercloud Storm', group: 'god-wand', noitaType: 'God-Wand', aim: 'off-target', featured: true,
    noita: ['Chain Bolt', 'Add Trigger', 'Thundercloud'], technique: 'Magic link: homing piercing chain -> contact storm cloud',
    what: 'Arcing Chain Bolt leaps across enemies and seeds a lightning-smiting Thundercloud on contact.',
    magic: finish((() => {
      const chain = spell([
        propagate({ duration: 1.8, perContact: 0.35, scope: spatial.ballistic({ speed: 30, bodyRadius: 0.09 }), modifiers: [motion.gravity(0), motion.homing(5.0), motion.pierce(4)] }),
        emit({ scope: spatial.sphere(1.2, 1), channels: [elec(0.75), kin(0.25)] }),
        port(0),
      ], [edge(0, 'contact', 1, 0.3), edge(0, 'contact', 2, 0.7)]);
      const storm = spell([
        gate({ trigger: 'periodic', duration: 4.5, cooldown: 0.65, perFire: 0.25, scope: spatial.sphere(3.5, 0) }),
        emit({ scope: spatial.sphere(3.6, 0.4), channels: [ch(P('liquid'), 1)] }),
        emit({ scope: spatial.line(5.8, 0.32, 0.4), channels: [elec(0.75), kin(0.25)] }),
      ], [edge(0, 'start', 1, 0.35), edge(0, 'start', 2, 0.65)]);
      return attach(single(LEX, chain, reg), { instance: 0, port: 0 }, single(LEX, storm, reg), reg);
    })()),
  },
  {
    id: 'noita-wand:shielded-trigger-acid-sea', title: 'Shielded Trigger → Sea of Acid', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Energy Shield', 'Spark Bolt With Trigger', 'Sea Of Acid'], technique: 'Magic parallel + link: defensive shell + remote acid deluge',
    what: 'Raises an Energy Shield around the caster while a Trigger Bolt unleashes Sea of Acid far downrange.',
    magic: finish((() => {
      const ward = leafSpell(emit({ duration: 5.5, scope: spatial.shell(2.0, 0.45, 0.2), aspects: spatial.dir([1, 0, 0]), channels: [ch(W('shield'), 0.75), kin(0.25)] }));
      const trig = spell([
        propagate({ duration: 1.2, scope: spatial.ballistic({ speed: 42, bodyRadius: 0.06 }), modifiers: [motion.gravity(0.05)] }),
        emit({ scope: spatial.sphere(0.7, 1), channels: [kin(0.7), harm(0.3)] }),
        port(0),
      ], [edge(0, 'end', 1, 0.15), edge(0, 'contact', 2, 0.85)]);
      const acidSea = spell([
        emit({ duration: 2.6, scope: spatial.shell(4.2, 1.4, 0.4), channels: [ch(W('acid'), 0.85), harm(0.15)] }),
        emit({ duration: 1.8, scope: spatial.sphere(2.8, 0.5), channels: [ch(W('acid'), 0.85), harm(0.15)] }),
      ], [], [0.62, 0.38]);
      let m = superpose(single(LEX, ward, reg), single(LEX, trig, reg), 0.25, reg);
      m = attach(m, { instance: 1, port: 0 }, single(LEX, acidSea, reg), reg);
      return m;
    })()),
  },
  {
    id: 'noita-wand:omega-divide-supernova', title: 'Omega Divide×4 Cross Supernova', group: 'god-wand', noitaType: 'God-Wand', featured: true,
    noita: ['Omega', 'Divide By 4', 'Plasma Beam Cross', 'Giga Death Cross'], technique: 'Magic: 4-way homing relay -> join: all -> Plasma + Death Cross',
    what: 'Four orbiting omega relays converge (`join: all`) to detonate a simultaneous Plasma + Giga Death Cross.',
    magic: finish((() => {
      const arm = (yaw: number): Spell => spell([
        propagate({ duration: 0.75, scope: spatial.ballistic({ speed: 15, yaw, bodyRadius: 0.1 }), modifiers: [motion.gravity(0), motion.homing(3.2)] }),
        emit({ scope: spatial.sphere(0.9, 1), channels: [rad(0.6), heat(0.4)] }),
        port(0),
      ], [edge(0, 'end', 1, 0.2), edge(0, 'end', 2, 0.8)]);
      let m = single(LEX, arm(-0.6), reg);
      for (const [k, y] of ([-0.2, 0.2, 0.6] as const).entries()) {
        m = superpose(m, single(LEX, arm(y), reg), (k + 1) / (k + 2), reg);
      }
      m = superpose(m, single(LEX, plasmaCrossSpell(), reg, { join: 'all', window: 1.8 }), 1, reg);
      m = superpose(m, single(LEX, deathCrossSpell(), reg, { join: 'all', window: 1.8 }), 1, reg);
      for (let i = 0; i < 4; i++) {
        m = wire(m, { instance: i, port: 0 }, 4, reg, 0.5);
        m = wire(m, { instance: i, port: 0 }, 5, reg, 0.5);
      }
      return m;
    })()),
  },
];

const GROUP_ORDER: NoitaGroup[] = ['god-wand', 'projectile', 'static', 'modifier', 'material', 'multicast', 'utility', 'passive', 'other'];

export const NOITA_PRESETS: NoitaPreset[] = [...godWandPresets, ...flagshipPresets, ...EXTRA_NOITA_PRESETS].sort((a, b) => {
  const ga = GROUP_ORDER.indexOf(a.group);
  const gb = GROUP_ORDER.indexOf(b.group);
  if (ga !== gb) return ga - gb;
  const fa = a.featured ? 0 : 1;
  const fb = b.featured ? 0 : 1;
  if (fa !== fb) return fa - fb;
  return a.title.localeCompare(b.title);
});
