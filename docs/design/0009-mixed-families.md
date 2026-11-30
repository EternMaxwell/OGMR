# 0009 — Magic from several lexicon families

- **Status:** accepted (2026-11-30). Takes item 1 of the open list in
  [0008](0008-living-blends.md) §4.
- **Versions:** `ogmr/0.6`. A spell may name its own lexicon. `ogmr-lexicon/0.4`,
  `ogmr-bridge/0.1`, `ogmr-tensor/0.6` and `ogmr-tokens/0.5` are unchanged. The spec is now
  edition 7.

## 1. The gap

A magic named one lexicon, and projection dropped every concept not visible from it. Spells from
different lexicon families therefore could not be composed into one magic, even with bridges
between the families. That happened although:
- composition is first-class (0006, 0007);
- the codecs already treat a spell together with its lexicon (`encode(spell, lexicon)`);
- the Performer never used the magic's lexicon. It resolves every fully qualified concept through
  the registry, bridges included.

The restriction lived only in projection and validation. A game that wanted a physical bolt to
release a voxel-family burst could not write it.

Making the composition possible exposed a second gap. **Probes didn't cross bridges:**
- **Sensing** (§4.3) followed only refines chains. A voxel-family ward sensing `thermal` was
  insensible in every physical world, though `thermal` bridges to `heat` and those worlds sense
  `heat`.
- **`seek`** passed the concept to the world's `locate` as written, so a voxel seek found nothing in
  a physical world.

Delivery crossed families but reading the world didn't. A mixed-family magic would have run, but
its cross-family wards would never fire.

## 2. The design

**A lexicon per spell** (spec §5.1–5.5):
- **The field.** A spell has an optional `lexicon`, present only where it differs from the magic's.
  The magic's `lexicon` is the default for its spells.
- **Projection, validation and macros.** Each spell reads concepts and macros from its own
  lexicon's lineage. So a `demo.frostfire` spell can call frostfire macros inside a physical magic.
- **Spells on their own** carry no `lexicon`. Their lexicon travels beside them, as it already did
  for the codecs.
- **Composition.** `superpose` and `attach` keep every spell's lexicon. The result takes the first
  argument's lexicon as its default.

**The canonical form** (§6):
- **Spell identity includes the lexicon.** Colour 0 reads each spell with its effective lexicon.
  The same tree read against two lexicons is two different spells.
- **The default lexicon is the least of the spells'** (as a string), and spells name theirs only
  where it differs. The default therefore depends on the graph, not on which magic came first.
  `superpose(a, b, α) ≡ superpose(b, a, 1 − α)` holds across families.
- **One lexicon throughout changes nothing.** Every key gains the same field, so no rank moves.
  Every existing vector kept its canonical form; only the format string, and with it the hash,
  changed.

**Probes cross bridges** (§4.3, §9.7):
- **Two new sensing rules** follow resolution's order:
  - rule 4 reads through the concept's bridges, trying targets by descending weight;
  - rule 5 recurses to the refines parent, which reaches bridges declared on ancestors.

  A frostfire concept is read in a voxel world through `heat → thermal`.
- **Readings are converted by cost.** An amount of the target is worth
  `cost(target) / cost(concept)` of the concept, exactly as for refines. Weights are delivery
  losses, not exchange rates, so they don't scale readings.
- **A carrier looks for its *seek target*:** what its seek concept's sense route reaches, or the
  concept as written when there is no route. The adapter contract already asks `locate` to work for
  every sensed concept, so a world is asked only for what it knows.

**Strict pins** (§5.1, §5.4, §6), decided by the user after the first version of this record:
- **Strict validity** requires `pins` to name exactly the lexicons a magic depends on: its own, each
  spell's, and all their ancestors. A missing pin, a pin nothing uses, and a stale pin are all
  errors. A mixed magic therefore always says which version of every family it means.
- **Composition pins.** `superpose`, `attach` and `wire` return pinned magic, as does `single`
  when given a registry. The new `pin(m, reg)` operator pins authored magic. The wand compiler and
  the gallery use it.
- **The canonical form fills in missing pins** with the current hashes, the version it has just read
  the magic against. It keeps the pins it was given, so the Performer still refuses a stale one, and
  it drops pins nothing uses.

## 3. Alternatives not taken

- **A list of lexicons on the magic,** with concepts visible from their union. Spells would stop
  being self-describing. Macro calls would be ambiguous where two lexicons in the list declare the
  same name. And a codec decoding one spell would not know which lexicon it belongs to.
- **Rewriting a spell into the magic's family through bridges when composing.** That is lossy
  (bridge weights are below 1) and irreversible. It would also decide at authoring time what each
  world should decide at performance time.
- **Requiring a common root lexicon.** It would exclude exactly the case bridges exist for:
  families that were never related.

## 4. Validation

- **`test/mixed.test.ts`** (14 tests):
  - per-spell visibility, and per-spell macros;
  - strict-validity errors;
  - `superpose` commuting across families, and idempotence;
  - the same tree in two lexicons hashing differently;
  - single-family magics naming no spell lexicon;
  - bridged sensing in both directions, with signs.
- **A control comparison for wards.** A voxel ward sensing `thermal` fires exactly as often as a
  physical ward sensing `heat` in every world, where both strike with damage. Before this change it
  never fired outside the voxel world.
- **A new composed example, `two-families`.** A physical heat bolt's impact throws six voxel-family
  shards. It is strictly valid and runs in all six worlds, conserving energy with no adapter errors:
  - the voxel world grounds `breakage` natively and gets `heat` through the bridge;
  - the physical worlds get `breakage` as negative `cohesion`.

  It appears in the viewer with the other composed examples.
- **New vectors:**
  - a projection case for a spell in another family;
  - a pair of canonical cases that number a two-family magic differently and MUST agree;
  - two new sensing sets (`thermal`/`force`, and `cohesion`).

  One existing sensing vector changed, as intended: `demo.voxel:force` used to be insensible with
  only `kinetic` sensed, and now reads it.
- **Strict pins** (3 tests): pins for a mixed magic and for ancestors; each kind of pin error; the
  canonical form filling pins and the Performer refusing a stale one.
- **No regressions.** The gallery and Noita coverage reports are byte-identical before and after.
  All 224 tests pass.

## 5. What remains open

From 0008 §4, with item 1 now done:

**The format:**
2. **Randomness:** a seeded generator carried by the cast.
3. **Shapes:** lines, walls and rings.
4. **Bit-exact determinism across platforms.**
5. **Hard runtime limits cut behaviour.**
6. **Smaller codec points:** `join` decodes ungated; a relay root has nothing for its gate to
   scale; unused emit channels have no default sign.
7. **Exact canonical labelling** for regular structures.

New here:
- **Sensing picks one route.** For a bridge entry with several targets, sensing reads only the
  heaviest that can be sensed. A reading that sums all targets would be more faithful for split
  bridges, but no fixture has one yet.

**The design and its validation:** items 8–11 of 0008 §4 are unchanged:
- no second implementation;
- worlds without creatures and unrealised effects;
- the learned codec's smoothness;
- the graph panel's size limit.
