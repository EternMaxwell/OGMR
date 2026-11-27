/**
 * Coverage study: Noita's spell catalogue mapped onto OGMR.
 *
 * Spell NAMES and TYPES come from the Noita wiki's Spells page (noita.wiki.gg/wiki/Spells, read
 * 2026-11-26; it lists 422 spells in 8 types). The classification tags are our own analysis of how
 * each spell's mechanic would be expressed in OGMR; no wiki text is reproduced.
 *
 * Each entry is "Name|tags". Tags say what expressing the spell needs:
 *
 *   (no tag)  expressible with OGMR as it is and the ogmr.physical root lexicon
 *   declare   expressible, but needs a concept a game lexicon declares (a status, a material, a
 *             summoned entity, a teleport...) and a world that grounds it. This is OGMR working as
 *             designed: the core fixes the grammar, games declare the vocabulary.
 *   host      wand-level: deck order, copies, random picks, mana / cast delay / recharge, cast
 *             counters. A host's wand compiler resolves it before OGMR sees the magic.
 *   pres      presentation only (visual or audio). OGMR does not describe how magic looks.
 *   unknown   mechanic not described clearly enough to classify.
 *
 * Feature gaps (missing from OGMR format ogmr/0.2; format ogmr/0.3 adds all of them, see README.md):
 *   contact   a payload on CONTACT only or on EXPIRY only (OGMR's `when: end` fires on either)
 *   bounce    a carrier that reflects off surfaces
 *   pierce    a carrier that passes through what it hits
 *   steer     a carrier that turns toward a target found in the world (homing, auto-aim, chaining)
 *   accel     speed or gravity that changes during flight, including negative gravity
 *   grow      an area that grows during its lifetime
 *   path      a scripted flight path (orbit, spiral, wave, ping-pong...)
 *   caster    an effect attached to the caster over time (orbits the caster, lights the wand)
 *   interact  an effect on OTHER projectiles in flight (fields, conversions, shields, arcs)
 *   motion    a payload that triggers on the carrier's own motion (moving down, slowing)
 *   target    a payload that depends on the struck target's state (crits on wet, explodes on slimy)
 *   cap       more simultaneous spells than one magic held before ogmr/0.5 (8). Since 0.5 a magic
 *             has no structural limit, so this gap is closed.
 * Permanent approximations (by design):
 *   random    randomness. The Performer is deterministic, so it uses fixed spreads or expected values.
 *   shape     a non-spherical area (beam, barrier, ring), built from spheres or narrow cones
 *
 * A trailing "~" on a gap tag means a recognisable approximation exists without the feature.
 * For example, a trigger that would also fire on expiry, or a black hole that drills by destroying
 * the terrain ahead of it.
 */

export const SPELL_TYPES = ['Projectile', 'Static Projectile', 'Passive', 'Utility', 'Projectile Modifier', 'Material', 'Multicast', 'Other'] as const;
export type SpellType = (typeof SPELL_TYPES)[number];

/** Counts stated on the wiki page, used to check the catalogue is complete. */
export const STATED_COUNTS: Record<SpellType, number> = {
  Projectile: 122, 'Static Projectile': 45, Passive: 5, Utility: 25, 'Projectile Modifier': 143, Material: 26, Multicast: 14, Other: 42,
};

export const CATALOGUE: Record<SpellType, string[]> = {
  Projectile: [
    '???|unknown', 'Acid Ball|declare', 'Black Hole|pierce~', 'Black Hole with Death Trigger|pierce~ contact~', 'Bomb|', 'Bomb Cart|declare',
    'Bubble Spark|bounce random~', 'Bubble Spark With Trigger|bounce contact~ random~', 'Burst Of Air|', 'Chain Bolt|steer', 'Chainsaw|',
    'Cursed Sphere|declare', 'Deadly Heal|declare', 'Death Cross|pierce~', 'Giga Death Cross|pierce~', 'Plasma Beam Cross|shape~',
    'Digging Blast|', 'Digging Bolt|', 'Dormant Crystal|', 'Dormant Crystal With Trigger|', 'Dropper Bolt|', 'Dynamite|', 'Earthquake|',
    'Eldritch Portal|declare', 'Energy Orb|', 'Energy Orb With A Trigger|contact~', 'Energy Orb With A Timer|contact~', 'Expanding Sphere|grow~',
    'Fireball|', 'Firebolt|bounce', 'Firebolt With Trigger|bounce contact~', 'Large Firebolt|bounce', 'Giant Firebolt|bounce', 'Odd Firebolt|bounce',
    'Firebomb|', 'Fireworks!|', 'Flamethrower|', 'Glitter Bomb|', 'Glowing Lance|pierce~', 'Glue Ball|declare', 'Healing Bolt|declare',
    'Holy Lance|pierce', 'Holy Bomb|', 'Giga Holy Bomb|', 'Hookbolt|declare', 'Iceball|', 'Concentrated Light|shape~', 'Lightning Bolt|pierce~ declare',
    'Thunder Charge|declare', 'Ball Lightning|declare', 'Luminous Drill|shape~', 'Luminous Drill With Timer|shape~ contact~', 'Magic Arrow|',
    'Magic Arrow With Trigger|contact~', 'Magic Arrow With Timer|contact~', 'Magic Bolt|', 'Magic Bolt With Trigger|contact~', 'Magic Bolt With Timer|contact~',
    'Magic Guard|caster path', 'Big Magic Guard|caster path', 'Magic Missile|', 'Large Magic Missile|', 'Giant Magic Missile|', 'Meteor|',
    'Blood Mist|declare', 'Mist Of Spirits|declare', 'Slime Mist|declare', 'Toxic Mist|declare', 'Flock Of Ducks|declare random~', 'Freezing Gaze|',
    'Intense Concentrated Light|shape~ declare', 'Triplicate Bolt|', 'Infestation|random~', 'Nuke|', 'Giga Nuke|', 'Path Of Dark Flame|',
    'Pinpoint Of Light|', 'Plasma Beam|shape~', 'Plasma Cutter|shape~', 'Pollen|steer', 'Prickly Spore Pod|', 'Propane Tank|declare',
    'Random Projectile Spell|host', 'Rock|', 'Disc Projectile|', 'Giga Disc Projectile|path~', 'Summon Omega Sawblade|declare', 'Slimeball|declare',
    'Spark Bolt|', 'Spark Bolt With Trigger|contact~', 'Spark Bolt With Double Trigger|contact~', 'Spark Bolt With Timer|contact~', 'Arrow|declare',
    'Bouncing Burst|bounce', 'Energy Sphere|', 'Energy Sphere With Timer|contact~', 'Spiral Shot|path', 'Spitter Bolt|', 'Spitter Bolt With Timer|contact~',
    'Large Spitter Bolt|', 'Large Spitter Bolt With Timer|contact~', 'Giant Spitter Bolt|', 'Giant Spitter Bolt With Timer|contact~',
    'Summon Deercoy|declare', 'Summon Egg|declare', 'Summon Explosive Box|declare', 'Summon Large Explosive Box|declare', 'Summon Fish|declare',
    'Summon Hollow Egg|declare', 'Summon Missile|declare', 'Summon Rock Spirit|declare', 'Summon Tentacle|declare', 'Summon Tentacle With Timer|declare contact~',
    'Homebringer Teleport Bolt|declare', 'Return|declare', 'Swapper|declare', 'Teleport Bolt|declare', 'Small Teleport Bolt|declare',
    'Unstable Crystal|', 'Unstable Crystal With Trigger|', 'White Hole|pierce~', 'Worm Launcher|declare',
  ],
  'Static Projectile': [
    'Horizontal Barrier|shape~', 'Vertical Barrier|shape~', 'Square Barrier|shape~', 'Circle of Buoyancy|', 'Circle of Displacement|declare',
    'Circle of Fervour|declare', 'Circle of Shielding|declare', 'Circle of Stillness|declare', 'Circle of Thunder|declare',
    'Circle of Transmogrification|declare', 'Circle of Unstable Metamorphosis|declare', 'Circle of Vigour|declare', 'Rain Cloud|', 'Oil Cloud|declare',
    'Blood Cloud|declare', 'Acid Cloud|declare', 'Thundercloud|declare', 'Destruction|declare', 'Explosive Detonator|interact', 'Glittering Field|random~',
    'Matosade|unknown', 'Meteorisade|', 'Summon Fly Swarm|declare', 'Summon Firebug Swarm|declare', 'Summon Wasp Swarm|declare', 'Delayed Spellcast|',
    'Muodonmuutos|declare', 'Projectile Gravity Field|interact', 'Projectile Thunder Field|interact', 'Projectile Transmutation Field|interact',
    'Random Static Projectile Spell|host', 'Giga Black Hole|grow~', 'Giga White Hole|grow~', 'Omega Black Hole|grow~', 'Explosion|',
    'Explosion of Brimstone|', 'Explosion of Poison|declare', 'Explosion of Spirits|declare', 'Explosion of Thunder|declare', 'Magical Explosion|',
    'Omega White Hole|grow~', 'Summon Friendly Fly|declare', 'Liquid Vacuum Field|', 'Powder Vacuum Field|', 'Vacuum Field|interact~',
  ],
  Passive: ['Energy Shield|interact caster', 'Energy Shield Sector|interact caster', 'Summon Tiny Ghost|declare', 'Electric Torch|caster', 'Torch|pres'],
  Utility: [
    'All-Seeing Eye|declare', 'Blood Magic|host', 'Inner Spell|', 'Iplicate Spell|', 'Yplicate Spell|', 'Tiplicate Spell|', 'Wuplicate Spell|',
    'Quplicate Spell|', 'Peplicate Spell|', 'Heplicate Spell|', 'Long-Distance Cast|', 'Teleporting Cast|steer', 'Warp Cast|', 'Spells To Acid|interact',
    'Spells To Black Holes|interact', 'Spells To Death Crosses|interact', 'Spells To Magic Missiles|interact', 'Spells To Nukes|interact',
    'Spells To Giga Sawblades|interact', 'Summon Taikasauva|declare', 'Summon Platform|', 'Summon Wall|', 'Blood To Power|host', 'Gold To Power|host',
    'Wand Refresh|host',
  ],
  'Projectile Modifier': [
    'Clusterbolt|contact~', 'Add Mana|host', 'Fire Arc|interact', 'Gunpowder Arc|interact', 'Poison Arc|interact', 'Electric Arc|interact',
    'Downwards Bolt Bundle|motion', 'Octagonal Bolt Bundle|motion', 'Bounce|bounce', 'Bubbly Bounce|bounce', 'Concentrated Light Bounce|bounce',
    'Remove Bounce|', 'Sparkly Bounce|bounce', 'Vacuum Bounce|bounce', 'Explosive Bounce|bounce', 'Larpa Bounce|bounce', 'Lightning Bounce|bounce',
    'Plasma Beam Bounce|bounce', 'Concentrated Explosion|', 'Critical On Bloody Enemies|target~', 'Critical On Burning|target~',
    'Critical On Oiled Enemies|target~', 'Critical On Wet (Water) Enemies|target~', 'Critical Plus|random~', 'Damage Field|', 'Bloodlust|',
    'Damage Plus|', 'Heavy Shot|', 'Mana To Damage|host', 'Random Damage|random~', 'Null Shot|', 'Light Shot|', 'Earthquake Shot|', 'Freeze Charge|',
    'Electric Charge|declare', 'Explosion On Drunk Enemies|target~', 'Giant Explosion On Drunk Enemies|target~', 'Explosion On Slimy Enemies|target~',
    'Giant Explosion On Slimy Enemies|target~', 'Charm On Toxic Sludge|target~ declare', 'Fizzle|random~', 'Red Glimmer|pres', 'Orange Glimmer|pres',
    'Yellow Glimmer|pres', 'Green Glimmer|pres', 'Blue Glimmer|pres', 'Purple Glimmer|pres', 'Rainbow Glimmer|pres', 'Invisible Spell|pres',
    'Heavy Spread|host random~', 'Knockback|', 'Chaos Larpa|random~', 'Copy Trail|', 'Downwards Larpa|', 'Larpa Explosion|', 'Upwards Larpa|',
    'Chain Spell|', 'Increase Lifetime|', 'Nolla|', 'Reduce Lifetime|', 'Light|pres', 'Necromancy|declare', 'Fireball Orbit|path', 'Nuke Orbit|path',
    'Sawblade Orbit|path', 'Orbit Larpa|path', 'Plasma Beam Orbit|path', 'Horizontal Path|', 'Linear Arc|path~', 'Anti-Gravity|accel~', 'Gravity|',
    'Fly Downwards|contact~', 'Fly Upwards|contact~', 'Chaotic Path|path random~', 'Slithering Path|path', 'Orbiting Arc|path', 'Phasing Arc|path',
    'Ping-Pong Path|path', 'Spiral Arc|path', 'True Orbit|path caster', 'Accelerative Homing|steer', 'Aiming Arc|steer', 'Anti Homing|steer',
    'Auto-Aim|steer', 'Boomerang|steer', 'Homing|steer', 'Projectile Area Teleport|steer', 'Rotate Towards Foes|steer', 'Short-range Homing|steer',
    'Wand Homing|steer', 'Personal Fireball Thrower|declare', 'Personal Gravity Field|declare', 'Personal Tentacler|declare',
    'Personal Lightning Caster|declare', 'Petrify|declare', 'Piercing Shot|pierce', 'Plasma Beam Enhancer|', 'Quantum Split|', 'Chaos Magic|host',
    'Random Modifier Spell|host', 'Recoil|', 'Recoil Damper|', 'Reduce Recharge Time|host', 'Reduce Spread|', 'Remove Explosion|', 'Slow But Steady|host',
    'Speed Up|', 'Accelerating Shot|accel~', 'Decelerating Shot|accel~', 'Projectile Energy Shield|interact', 'Avoiding Arc|steer', 'Drilling Shot|pierce~',
    'Explosive Projectile|', 'Firecrackers|contact~', 'Floating Arc|path', 'Matter Eater|', 'Fireball Thrower|random~', 'Lightning Thrower|random~ declare',
    'Tentacler|random~ declare', 'Two-Way Fireball Thrower|', 'Plasma Beam Thrower|random~ shape~', 'Essence to Power|target~', 'Spells To Power|interact',
    'Acid Trail|declare', 'Burning Trail|', 'Fire Trail|', 'Gunpowder Trail|declare', 'Oil Trail|declare', 'Poison Trail|declare', 'Rainbow Trail|pres',
    'Water Trail|', 'Blood To Acid|declare', 'Chaotic Transmutation|declare random~', 'Ground To Sand|', 'Lava To Blood|declare', 'Liquid Detonation|declare',
    'Toxic Sludge To Acid|declare', 'Water To Poison|declare', 'Weakening Curse - Electricity|declare', 'Weakening Curse - Explosives|declare',
    'Weakening Curse - Melee|declare', 'Weakening Curse - Projectiles|declare', 'Venomous Curse|declare',
  ],
  Material: [
    'Touch of Gold?|declare', 'Touch of Grass|declare', 'Chunk of Soil|', 'Circle of Fire|shape~', 'Circle of Acid|shape~ declare',
    'Circle of Oil|shape~ declare', 'Circle of water|shape~', 'Acid|declare', 'Blood|declare', 'Cement|declare', 'Oil|declare', 'Water|',
    'Sea Of Lava|declare', 'Sea Of Alcohol|declare', 'Sea Of Oil|declare', 'Sea Of Water|', 'Sea Of Acid|declare', 'Sea Of Flammable Gas|declare',
    'Summon Swamp|declare', 'Sea of Mimicium|declare', 'Touch Of Blood|declare', 'Touch Of Gold|declare', 'Touch Of Oil|declare',
    'Touch Of Smoke|declare', 'Touch Of Spirits|declare', 'Touch Of Water|',
  ],
  Multicast: [
    'Double Spell|', 'Triple Spell|', 'Quadruple Spell|', 'Octuple Spell|', 'Myriad Spell|cap~', 'Double Scatter Spell|random~', 'Triple Scatter Spell|random~',
    'Quadruple Scatter Spell|random~', 'Formation - Behind Your Back|', 'Formation - Above And Below|', 'Formation - Pentagon|', 'Formation - Hexagon|',
    'Formation - Bifurcated|', 'Formation - Trifurcated|',
  ],
  Other: [
    'Add Trigger|contact~', 'Add Timer|contact~', 'Add Expiration Trigger|contact~', 'Cessation|unknown', 'Divide By 2|', 'Divide By 3|', 'Divide By 4|',
    'Divide By 10|', 'Alpha|host', 'Gamma|host', 'Mu|host', 'Omega|host', 'Phi|host', 'Sigma|host', 'Tau|host', 'Zeta|host', 'Kantele - Note A|pres',
    'Kantele - Note D|pres', 'Kantele - Note D+|pres', 'Kantele - Note E|pres', 'Kantele - Note G|pres', 'Ocarina - Note A|pres', 'Ocarina - Note B|pres',
    'Ocarina - Note C|pres', 'Ocarina - Note D|pres', 'Ocarina - Note E|pres', 'Ocarina - Note F|pres', 'Ocarina - Note G+|pres', 'Ocarina - Note A2|pres',
    'Random Spell|host', 'Copy Random Spell|host', 'Copy Random Spell Thrice|host', 'Copy Three Random Spells|host', 'Requirement - Projectile Spells|interact',
    'Requirement - Low Health|host', 'Requirement - Enemies|target~', 'Requirement - Every Other|host', 'Requirement - Otherwise|host',
    'Requirement - Endpoint|host', 'Spell Duplication|host', 'Summon Portal|declare', 'The End Of Everything|unknown',
  ],
};
