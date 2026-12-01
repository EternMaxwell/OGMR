# 0010 — A thin format: the design reviewed against its goals

- **Status:** implemented and accepted (2026-11-30). Requested by the user: "use the primary goals
  to review your design now, fix them, redesign the parts that are against the goal".
- **Versions:** `ogmr/0.7`, `ogmr-lexicon/0.5`, `ogmr-tensor/0.7` and `ogmr-tokens/0.6`.
  `ogmr-bridge/0.1` is unchanged. The spec is now edition 8.

## 1. The goals, and the test they give

From the kickoff, and the decisions since:
- OGMR ships two things: an engine-agnostic representation, and one Performer. Hosts write only
  adapters.
- Spells are first-class for generative models.
- **Concepts are declared per use:** "fix the grammar of concepts, not the dictionary".

When shapes came up, the user added: "different usage might need more shapes than what we can
predefine". Then: "you got too deep and sharpen in the format, which is against our primary goal".

On accepting this record, the user set out what the format is for:
- **Simple and lightweight.** The format and the representation organise, structure and limit how
  spells and magic are formed, so that they share one view.
- **No promise of the same behaviour everywhere.** A spell or magic need not work as expected in
  every world.
- **Noita is a check, not a target.** The Noita study tests whether the design can represent
  complex magic. Some Noita spells break OGMR's rules, energy among them; those spells are
  adjusted, and the format does not bend to fit them.

**The test applied to every rule:**
- **Grammar** stays in the format. Grammar is how energy flows through spells and wiring, when
  things happen, and how a use declares its concepts.
- **Dictionary** moves out. Dictionary is anything that says what happens in a world:
  - what is delivered;
  - how a body moves;
  - what a region looks like;
  - chance.

  These become concepts that a lexicon declares and a world realises, with degradation where a world
  cannot realise them.

## 2. What the review found

**Against the goals: redesigned**

| # | What it was | Why it was against the goals | Now |
|---|---|---|---|
| 1 | **Carrier physics in the format:** `gravityScale`, `accel`, `bounces`, `restitution`, `pierce`, `steer`, `range` and `seek`, plus the Performer's own integrator for them and the same eight fields again in the port's `CarrierLaunch` | A fixed menu of motion, grown field by field from Noita coverage (0004, 0005). `gravityScale` even duplicated the root lexicon's own `gravity` modifier. The declared route already existed: carrier modifiers, which the wand lexicon used for `wave` and `orbit`. | Carrier modifiers, which are concepts. The root lexicon declares `thrust`, `bounce`, `restitution`, `pierce`, `homing`, `recall` and `jitter`; `gravity` and `drag` were already there. Worlds realise them. A carrier the Performer moves itself only falls under world gravity and stops at its first contact. |
| 2 | **The seek target** read through sense routes (0009) | Belonged to `seek`. | Gone. A homing concept names what it seeks, and whoever realises it locates that. |
| 3 | **The contact split** `1/(1 + bounces + pierce)` | Hard-coded the physics fields into energy accounting. | `perContact`, the share of the contact children's energy that each reported contact fires. How the Performer rations energy over the contacts a world reports is control flow, so it stays in the format. |
| 4 | **Region shape fixed to a sphere or cone,** with no way to extend it | A dictionary of one shape. The user's objection exactly. | A fifth concept kind, `shape`. Like a predicate it carries no energy, and it has up to three bounded parameters. A region names one; the world lays it out within the sphere or cone, or the sphere or cone stands in. The root lexicon declares `line`, `wall` and `shell`. |
| 5 | **Randomness,** as proposed in the last round: a format-specified generator | Would have specified chance in the format. | No format change. Randomness is a concept, as the user suggested: the root's `jitter` is the example. The world draws the randomness from its own seed, and the Performer stays deterministic. |
| 6 | **`phase`,** a closed list of six values | A dictionary inside the grammar. | A label the lexicon chooses. |

**Consequences of 1, adjusted in the same change:**
- **Modifier slots.** A carrier has 6 carrier-modifier slots instead of 3, because motion now
  competes for them. The 6 is a bound of the spell, as allowed.
- **Pruning.** A carrier with no children is pruned whatever modifiers it has: they only ask how it
  carries what it carries.

**Grammar: kept, and why**
- **Control flow and energy:**
  - roles, shares, `onset` and `when`;
  - triggers, relays, joins and wiring;
  - the ledger and the safety limits.

  The goals give these to the Performer: lifecycle, scheduling, triggers and energy bounds.
- **Placement of energy:**
  - an emit's `radius`, `coneCos`, `falloff`, `dir` and `growth`;
  - a react's `sweep`;
  - a carrier's `speed`, `yaw`, `pitch`, `spread`, `fan` and `count`.

  These say where, and in which frame, the Performer places energy. Frames are the Performer's. As
  numbers they keep codec blends smooth.

  `growth`, `sweep` and `fan` also came from Noita (0005). They stay because they place energy rather
  than describe a world. If shapes ever gain time, they could move into shapes (§6).
- **Resolution:** refines, degrade, bridges, R10 emulation and the sensing rules, split bridges
  included. They are the grammar by which declared concepts reach a world.
- **Pins, the canonical form and the codecs:** they serve identity and the generative goal.

## 3. What changed

**The format:**
- **Carrier:** `{duration, speed, yaw, pitch, spread, fan, count, bodyRadius, perContact, modifiers
  (up to 6), children}`.
- **Regions:** emit, modify and react nodes take an optional `shape: {concept, args}`.
  - Projection keeps a visible shape, clamps every declared parameter into its range, defaults the
    missing ones and drops the rest.
  - Validation reports a shape that is not visible.
  - Macro bodies may use shapes, but cannot bind a shape to a parameter: concept parameters are
    energetic.
- **Lexicons:** the kind `shape` (with `params`, at most 3), and `phase` as a label.

**The Performer:**
- **Steering, bounces, piercing and thrust are gone** from its carrier simulation. A simulated
  carrier falls under world gravity and ends at its first contact.
- **Native carriers.** The world reports contacts. Every contact fires the contact children and
  becomes a `carrier-contact` event whose detail is the hit's kind (`surface` or `body`). A carrier
  the world stopped ends at its last contact.
- **Shapes.** A region carries its shape only to a world that lists it in
  `capabilities().shapes`, and the plan reports `native` or `sphere`.

**The port:**
- `CarrierLaunch` is `{pos, vel, normal, bodyRadius, home, ignore, modifiers, source}`.
- `Region` may carry a `shape`, and capabilities may list `shapes`.
- Conformance checks that every listed shape is a shape concept.

**The codecs:**
- **The descriptor's kind one-hot** gains `shape`, so it is 5 + B + 8 long. The tensor field `seek`
  becomes `shape`.
- **The tensor slot:**
  - loses the eight physics fields and the seek descriptor;
  - gains `perContact`, the shape (descriptor, on/off, 3 arguments) and 3 more modifier slots;
  - is 390 values with the root, whose 17 energetic concepts make D = 30.
- **Tokens:** `SHAPE` and `KIND_SHAPE` take the reserved ids 30 and 31. A shape is matched by its
  identity bucket and dropped when the decoding lexicon has none.

**The root lexicon's companions** (outside the two deliverables, like the root lexicon itself):
- **`lexicons/physical-carriers.ts`** is a carrier kit that realises the root's carrier modifiers for
  any adapter, using the world's own `probe` and `locate`. Its `jitter` draws from a seed the host
  gives the kit.
- **`motion`** builds carrier-modifier channels: `motion.gravity(0.2)`, `motion.bounce(6)`, and so on.
- **`lexicons/physical-shapes.ts`** lays out `line`, `wall` and `shell` for adapters.

**The worlds:**
- **The five plain worlds** move carriers with the kit: one constructor line, three delegating calls,
  and a step. They lay out the root shapes.
- **The Rapier world** realises the same modifiers with its engine: gravity scale, damping and real
  bounces, plus pierce counting, homing and thrust on top.

**Examples and fixtures:**
- **`gravityScale` and friends** became carrier modifiers.
- **Voxel-family carriers** ask for low gravity with their own `lift`, which the bridge turns into
  gravity.
- **The wand compiler** keeps a shot's physics and compiles it into carrier modifiers and
  `perContact`.

## 4. Consequences

- **Physics costs essence,** like any concept. A carrier modifier takes its weight of the carrier's
  energy, 0.01 with the `motion` helpers. The gallery now shows about 1% delivered as `gravity` or
  `homing` where it showed nothing. Per-world deliveries otherwise stay close to before.
- **A world without native carriers loses bounce, pierce and homing** unless it adopts a kit or does
  them itself. Its carriers degrade honestly, and the plan reports the modifiers as unsupported.
- **Kit carriers move in the world's step,** so their contacts reach the Performer one tick later
  than simulated ones did.
- **The extension ceiling** reads as before: games declare concepts and macros. The kind set grew by
  one, `shape`, which is a spec-version change, as the rule requires.
- **Noita coverage.** Shape and randomness are no longer permanent approximations. A new row,
  "OGMR 0.7", reaches 364 faithful spells (86.3%), up from 332. The earlier rows are unchanged. As
  in every row, a world still has to realise what the format can now say.
- **The Performer and the spec are smaller.** §9.7 lost steering, bounces, piercing and the seek
  target.

## 5. Validation

- **`npm run check`:** 232 tests pass.
- **`test/carriers.test.ts`,** rewritten:
  - the fallback carrier: gravity, first contact, unsupported modifiers;
  - `perContact` continuity;
  - the kit: bounce, restitution, pierce, homing and its reverse, recall, thrust, gravity scale;
  - jitter repeating under one seed and differing under another;
  - Rapier bouncing and piercing;
  - the wand lexicon's `wave` and `orbit`.
- **`test/shapes.test.ts`** (new):
  - the declaration rules;
  - projection and validation;
  - the Performer passing a shape only to a world that declares it;
  - a line in the kinematic world pushing only what lies on it.
- **`test/codec.test.ts`:** a carrier with six modifiers and two shaped regions survives the tensor
  round trip, and is a fixed point of the token codec.
- **Wand and staged tests** run on the kit. A "bounce" is a contact the carrier carried on from.
- **Vectors** are regenerated. All of them change, because the format strings, the root lexicon's hash
  and the codec layouts changed.

## 6. What remains open

- **Shapes have no relations.** A world that lacks `wall` cannot fall back to a related shape, only
  to the sphere or cone. A `refines` for shapes would be the declared way to add that.
- **Shapes do not change over time.** `growth` scales only the sphere or cone.
- **Parameter ranges are fixed SI ranges** (0.05–30 m, at most 300 m/s, at most 60 s, at most 64
  instances). A lexicon-declared scale would let micro- and planet-scale uses fit. It is the next
  candidate for the same review.
- **A carrier modifier's strength does not depend on its energy:** a small weight buys any strength,
  as for every carrier modifier since 0005. Whether physics should be priced by strength is a design
  question.
- **From the list in 0009 §5:**
  - randomness (2) and shapes (3) are done, the thin way;
  - bit-exact determinism (4), hard runtime limits (5), the smaller codec points (6) and exact
    canonical labelling (7) remain open.
