# How much of Noita's spell system can OGMR express?

A mechanics-coverage study: every spell of Noita (422 spells in 8 types) mapped onto OGMR.

- **Source.** Spell names and types come from the Noita wiki's Spells page
  (noita.wiki.gg/wiki/Spells, read 2026-11-26), and the wand draw rules from its wand mechanics
  guides. No wiki text is reproduced here. The classification of every spell is our own analysis,
  in [catalogue.ts](catalogue.ts).
- **Running it.** `npm run coverage` prints the tables below. The catalogue is checked against
  the page's per-type counts.
- **The examples are not a recreation of Noita.** The example wands use generic card names in
  their own lexicon (`demo.wand`); Noita's names appear only in this comparison.

**What the study is for.** It checks whether OGMR's design can represent complex magic. Full
coverage is not a goal:
- **Rules come first.** Some Noita mechanics break OGMR's rules, energy above all: in OGMR every
  effect is paid from the cast's energy. Where a Noita spell breaks a rule, the mapping adjusts the
  spell; the format does not bend to fit it.
- **Expressing is not performing.** A spell that maps faithfully is one the format can say. It is
  not a promise that every world performs it as Noita does.
- **The format stays small.** It organises, structures and limits how spells and magic are formed,
  so that they share one view. A gap is a reason to ask whether a lexicon could declare the missing
  concept, not a reason to add format features (design record 0010).

## 1. The structural difference

**Noita.** A wand is a **linear** list of spells, and casting draws from it in order:
- modifiers stack onto the next projectile;
- a multicast draws several spells that fire together;
- a trigger makes the following spells its payload, fired where it hits.

**OGMR.** OGMR has no deck. A spell is a bounded **tree**, and a magic wires spells into a **DAG**
with no limit of its own (since `ogmr/0.5`; before that it held at most 8 spells). One cast of a
Noita wand therefore maps to an OGMR magic in one of three ways:

| One Noita spell | OGMR | Example |
|---|---|---|
| a projectile | a carrier node with burst and trail children | Spark Bolt |
| a modifier | carrier parameters, or extra children | Bounce, Fire Trail |
| a trigger and its payload | a carrier plus a *separate spell*, linked from a relay port that fires on contact | Spark Bolt With Trigger |
| a multicast | sibling spells cast together | Double Spell |
| Divide By N | carrier count (the energy splits by itself) | Divide By 4 |
| a copy spell (Alpha, Tau, …) | nothing: the wand compiler resolves it | Alpha |

[examples/wand/compiler.ts](../../examples/wand/compiler.ts) is a working deck-wand compiler for
this genre mechanic. It turns a linear card list into an OGMR graph. Mana becomes the budget share,
and copy and random cards are resolved at compile time.

## 2. Classes

| Class | Meaning |
|---|---|
| **E** | Expressible faithfully. *Er*: with the physical root lexicon only. *Ed*: with concepts a game lexicon declares, such as a status, a material or a summoned creature. |
| **A** | Expressible approximately: recognisable but lossy. |
| **G** | Not expressible: needs a feature OGMR lacks. |
| **H** | Wand level: deck order, copies, random picks, mana, cast delay. A host's wand compiler resolves these before OGMR sees the magic. |
| **P** | Presentation only (visual or audio). Out of scope by design. |
| **U** | Mechanic too unclear to classify. |

## 3. Results

| Scenario | Er | Ed | A | G | H | P | U | **Faithful (E)** | E + A + H |
|---|---|---|---|---|---|---|---|---|---|
| OGMR 0.2 (before this study) | 115 | 97 | 81 | 71 | 30 | 24 | 4 | **212 (50.2 %)** | 76.5 % |
| OGMR 0.3, any world | 167 | 99 | 46 | 52 | 30 | 24 | 4 | **266 (63.0 %)** | 81.0 % |
| + worlds that locate targets and report struck bodies | 191 | 100 | 35 | 38 | 30 | 24 | 4 | **291 (69.0 %)** | 84.4 % |
| + native-carrier worlds realising carrier modifiers | 231 | 100 | 33 | 0 | 30 | 24 | 4 | **331 (78.4 %)** | 93.4 % |
| OGMR 0.5: magic without structural limits | 232 | 100 | 32 | 0 | 30 | 24 | 4 | **332 (78.7 %)** | 93.4 % |

At the last level **no spell is inexpressible**. The 32 that remain approximate are deliberate
design choices:
- **Randomness.** The Performer is deterministic, so random spreads, crit chances and chaotic paths
  become fixed spreads or expected values. Hosts can still randomise at compile time.
- **Non-spherical areas.** Beams, barriers and rings are built from narrow cones or spheres.

Until `ogmr/0.5` a third reason applied: one magic held at most 8 spells, so Myriad Spell (cast
everything at once) was approximate. A magic now has no structural limit, and a multicast of any size
is sibling spells.

**Faithful coverage by type**, from OGMR 0.2 to the last level:

| Type | 0.2 | 0.3, any world | + locate and struck bodies | + native carriers |
|---|---|---|---|---|
| Projectile (122) | 74 | 103 | 105 | 109 |
| Static Projectile (45) | 30 | 34 | 34 | 39 |
| Passive (5) | 1 | 1 | 1 | 4 |
| Utility (25) | 14 | 14 | 15 | 21 |
| Projectile Modifier (143) | 56 | 74 | 95 | 116 |
| Material (26) | 22 | 22 | 22 | 22 |
| Multicast (14) | 10 | 10 | 10 | 10 |
| Other (42) | 5 | 8 | 9 | 10 |

Most of "Other" is wand-level: copies, requirements and wand refresh (17 spells, class H), plus 13
music notes (P).

## 4. What closed the gaps (format `ogmr/0.3`)

Each extension lists the number of spells it makes faithful on its own, starting from 0.2:

| Extension | Spells | Where it lives | Supported by (tested in) |
|---|---|---|---|
| Child timing on contact only / on expiry only | 21 | the Performer | every world (tested: reference) |
| Bounce (count, restitution) | 14 | the Performer | any world with surfaces (tested: reference, Rapier) |
| Pierce (count; struck bodies ignored) | 9 | the Performer, plus body hits with ids | reference, RPG, rigid2d, kinematic, Rapier, voxel (tested: reference, Rapier) |
| Speed change and negative gravity | 3 | the Performer | every world (tested: reference) |
| Growing areas | 5 | the Performer | every world (tested: reference) |
| Steering toward a located concept, or the caster | 14 | the optional port call `locate` | reference, RPG, rigid2d, kinematic, Rapier, voxel (tested: reference) |
| The struck body as the subject of a sense | 11 | `SenseQuery.subject` | reference, RPG, rigid2d, Rapier, voxel (tested: reference) |
| Carrier modifiers on native carriers (paths, caster-attached effects, projectile fields, motion conditions) | 18 + 14 + 2 + 1 | optional native carriers | Rapier: drag, gravity, `wave` and `orbit` paths; engine gravity zones bend native projectiles |

**What the native-carrier level means.** The format *can* express these behaviours, but a world has
to implement each carrier modifier. This repository realises drag, gravity, wave and orbit in the
Rapier world. A projectile gravity field emerges there too, because engine zones act on native
projectiles.

Not yet realised by any world here:
- caster-following effects (Magic Guard, Torch);
- conversions of other projectiles ("Spells To …");
- conditions on a projectile's own motion.

## 5. Example wands (all run on all six test worlds)

[examples/wand/wands.ts](../../examples/wand/wands.ts) holds 28 wands, each standing for the
mechanic of the Noita spells listed:

| Wand | Cards | Noita mechanic |
|---|---|---|
| trigger | spark-trigger, bomb | Spark Bolt With Trigger, Bomb |
| double-trigger | spark-double-trigger, spark, bolt | Spark Bolt With Double Trigger |
| timer | spark-timer, triple, spark × 3 | Spark Bolt With Timer, Triple Spell |
| expiry | spark-expiry, explosion | Add Expiration Trigger, Explosion |
| add-trigger | add-trigger, fireball, divide-3, spark | Add Trigger, Divide By 3 |
| multicast / scatter | double / scatter-triple | Double Spell, Triple Scatter Spell |
| formation / pentagon | behind-your-back / pentagon | Formation - Behind Your Back / Pentagon |
| divide | divide-4, bolt | Divide By 4 |
| bounce / bouncy | bounce, explosive-bounce, bolt / bubble | Bounce, Explosive Bounce, Bubble Spark, Bouncing Burst |
| pierce | lance | Holy Lance, Piercing Shot |
| homing / boomerang / pollen | homing, spark / boomerang, disc / pollen | Homing, Auto-Aim, Boomerang, Pollen |
| accelerate / trail | accelerate, anti-gravity, arrow / fire-trail, speed-up, bubble | Accelerating Shot, Anti-Gravity, Fire Trail, Speed Up |
| crit-on-wet | crit-on-wet, bolt | Critical On Wet (Water) Enemies |
| carrier-modifiers | drag, wave, orb | Slithering Path, Decelerating Shot |
| echo | bolt, echo | Alpha |
| black-hole / expanding / field | (one card each) | Black Hole, Expanding Sphere, Circle of Buoyancy |
| materials / healing / summon | water, oil, acid / healing-circle / summon-creature | Water, Oil, Acid, Circle of Vigour, Summon Egg |

The tests check that every wand compiles to strictly valid magic with nothing dropped. They check
that it runs on every world, terminates and conserves energy. They also check the mechanic itself:

- a trigger casts its payload at the hit, and only on contact;
- a timer fires at the first contact, or at the timeout with a continuation;
- a bouncing bolt explodes at every bounce;
- crit-on-wet strikes only a wet target;
- a copy card produces identical spells.

`npm run gallery` prints how each world realised each wand.

## 6. Method notes and caveats

- The classification is judgement, made spell by spell from the wiki's one-line descriptions, not
  from each spell's own page. Exact numbers (damage, lifetimes) do not matter to the class;
  mechanics do. A different reader might move a handful of spells between E and A.
- "Expressible" means the magic can say it; how it plays depends on how each world grounds the
  concepts. The gallery report shows that degradation honestly, world by world.
- The study compares *representational* coverage. It makes no claim about matching Noita's balance
  or feel.

## Since 0.7

Format 0.7 (design record 0010) made shapes and randomness concepts that lexicons declare and worlds
realise, so the `shape` and `random` tags are no longer permanent approximations. The coverage table
gains a row "OGMR 0.7". Like every row after the first, it counts what the format can say; a world
still has to realise it. Carrier physics (bounce, pierce, steering, acceleration) also moved out of the
format into the root lexicon's carrier modifiers. The rows that adopted those gaps still hold wherever
a world realises the modifiers.
