# 0001 — OGMR foundations

- **Status:** accepted for Phase 1 prototyping (2026-11-26). Phase 2 changes are recorded in
  [0002](0002-phase-2.md): soft event edges, macros, modifier emulation and a Rapier world.
- **Format version:** `ogmr/0.1` (now `ogmr/0.2`; see 0002)
- **Scope:** the core model of the representation, the Performer and the Adapter port, plus the
  rules that make spells safe to generate, blend and decode with neural models.

## 1. What OGMR ships

OGMR ships exactly two things:

1. **The format.** It is made of:
   - the rules for declaring lexicons;
   - the spell and magic structures;
   - the canonicalizer;
   - the tensor and token codecs and the projection that makes every decoded value valid.
2. **One `Performer`.** It is independent of any target engine and runs any valid magic against any
   `Adapter`. It also does not depend on what a game's concepts mean: it reads only the declared
   *structure* of each concept.

A host game or simulation writes only an **Adapter**, and optionally its own lexicon and bridges
(which are data, not code). It never writes control flow for spells.

The repository also hosts things that are **not** deliverables:

- the root lexicon `ogmr.physical`, an optional companion package and the seed of a shared set of
  concepts;
- the test worlds and their adapters;
- fixture lexicons and spells;
- the adapter conformance checks, which ship alongside the Performer.

## 2. Three layers

```
Lexicon   (declared per use)  concepts that are instances of a closed set of kinds, plus relations
  └─ Spell  (bounded)           a fixed-shape slot tree: depth 3, branching 4, so 21 slots
       └─ Magic (bounded)       a DAG of at most 8 spells, connected by Relay slots
```

> **Corrected in [0006](0006-unbounded-magic.md):** only the spell is bounded. A magic is a graph of
> spells with no structural limits, wired by links between relay ports, and the codecs encode one
> spell, not a magic.

The core is **concept-free**. It fixes the *grammar* of concepts, not a dictionary of them.

## 3. Lexicon rules

| # | Rule |
|---|---|
| R1 | Every concept is an instance of one closed **kind**: `quantity`, `modifier`, `substance` or `predicate`. A lexicon can add concepts but never kinds. Adding a kind takes a new spec version. |
| R2 | **Discreteness lives in the world.** Spells only deliver or sense continuous magnitudes. A discrete state is a `predicate`: a threshold on a quantity, which the world realises. |
| R3 | Each concept declares an **algebra** from a closed set. Quantities are `additive` or `saturating` (saturating needs `bounds`). Modifiers are `multiplicative` (neutral > 0, bounds > 0) or `offset`. |
| R4 | Each concept declares a **dimension**: exponents over the base dimensions L, T, M and A (abstract amount). Energy is M·L²·T⁻². |
| R5 | Each concept declares a **cost**: essence (the universal budget unit) per unit of the concept, or per unit·m³·s for modifiers. A spell never states a magnitude directly. Magnitudes are derived from routed energy as `amount = energy / cost`. |
| R6 | **Relations** are expressed in budget terms and must be acyclic. `refines {parent, sign}` means is-a, at efficiency 1. `degrade [{to, weight, sign}]` requires Σweight ≤ 1. Targets must be the same kind, except that a substance may degrade to a quantity. |
| R7 | **Names are labels.** A lexicon is pinned by a content hash of its canonical JSON. Neural forms never use names (see §9). |
| R8 | Macros must be non-recursive, with typed and bounded parameters, and they expand before canonicalization. *(Specified and built in [0002](0002-phase-2.md) §4.)* |
| R9 | Lexicons compose through `extends`, forming a DAG. A magic pins the hash of every lexicon it uses. |

**Bridges** are declared data, `{from, to, map: concept → [{to, weight, sign}]}`, with Σweight ≤ 1
for each concept. Because no bridge has an efficiency above 1, no chain of bridges can create energy.

**Resolving a concept against a world, for delivery.** The Performer tries these steps in order and
uses the first that succeeds:

1. The Adapter grounds the concept natively.
2. The Adapter grounds a *descendant* of it (a concept whose `refines` chain reaches it). The first
   one in the Adapter's grounding order wins.
3. The concept's explicit `degrade` list.
4. A bridge from the concept.
5. The concept's `refines` parent, resolved recursively.
6. `dissipate`: the energy is refunded to the ledger and the plan reports it.

Weights and signs multiply along the route. The resolved routes together make the **binding plan**,
which is computed once per cast and can be inspected.

## 4. Spells

A spell is a complete 4-ary tree of **slots**, 3 levels deep, giving 21 slots. Child `k` of slot `s`
is slot `s·4 + 1 + k`. Every slot has exactly one **role**:

| Role | Has children? | Meaning |
|---|---|---|
| `null` | — | An empty slot |
| `emit` | no | Delivers energy into up to 3 concept channels, over a region, with a falloff and a direction mix. Instant if `duration` is 0, otherwise continuous over `duration`. |
| `modify` | no | Applies a reversible field modifier with a strength in [-1, 1] for `duration`. The cost rate is cost·\|strength\|·volume. Revocation is guaranteed on end, cancel and abort. |
| `carrier` | yes | `count` moving frames (a fractional count gives the last one a fractional weight). The Performer simulates them and asks the Adapter for contacts. A child with `when < 0.5` activates at spawn in the *moving* frame, as with trails. A child with `when ≥ 0.5` activates at the end, on contact or expiry, in the end frame. |
| `react` | yes | Watches a trigger (`periodic` or `sense` a quantity against a threshold, above or below it) for `duration`, with a `cooldown`. Each fire spends `perFire` of its initial energy on its children. |
| `relay` | no | Exports its frame and energy to later spells in the magic. |

**Energy routing.** A node's children split its payload by their `share` values, with Σshare ≤ 1; the
remainder dissipates. This gives *conservation by construction*. Every activation must carry at least
the quantum ε = budget·10⁻⁶. Every lifetime is bounded. Together these give *termination by
construction*.

**Parameters and ranges.** These are spec constants, defined in `src/format/spec.ts`:

| Parameter | Range |
|---|---|
| onset | 0–10 s |
| duration / lifetime | 0–60 s |
| radius | 0.05–30 m |
| cone cosine | -1 to 1 (-1 = full sphere) |
| falloff exponent | 0–4 |
| direction mix (radial / forward / vortex) | each -1 to 1 |
| speed | 0–300 m/s |
| yaw | ±π |
| pitch | ±π/2 |
| spread | 0–π |
| count | 1–64 |
| gravity scale | 0–2 |
| carrier radius | 0.02–2 m |
| threshold | 10⁻²–10⁶ |
| cooldown | 0.05–30 s |
| perFire | 0.01–1 |

## 5. Magic: a bounded DAG of spells

- Spells are listed in topological order. A relay in spell *i* may only target spells *j > i*.
  This makes the DAG **acyclic by construction**.
- `entry[i]` is spell *i*'s share of the cast budget at t = 0 (Σ ≤ 1).
- **Joins** are chosen per spell:
  - `each`: every arrival casts its own instance of the spell in the arriving frame.
  - `all`: the spell waits for one arrival per *incoming edge* (an edge is a source spell plus a relay
    slot), within `window` seconds of the first arrival. It then fires once with the pooled energy,
    in the energy-weighted mean frame. If the window expires, the pooled energy dissipates
    (`join-timeout`).

## 6. Space, time and units

- All values are in canonical SI units. Adapters declare `metersPerUnit`.
- A frame is `{pos, vel, forward, normal}`. `yaw` rotates about `normal`, within the *primary plane*.
  `pitch` tilts out of that plane.
  - 2D worlds set `normal` to the plane's normal and drop the out-of-plane components.
  - 3D worlds set `normal` to world up.
- The host drives time: it calls `performer.tick(dt)` alongside `world.step(dt)`. Adapter calls are
  synchronous.
- The Performer uses no randomness, so the same inputs always give the same results. 64-bit floats
  are deterministic on one platform.

## 7. The Performer

- `perform(magic, cast)` does the following:
  1. projects the magic and checks the lexicon pins;
  2. builds the binding plan;
  3. opens an energy ledger;
  4. schedules the entry spells.
- Each `tick(dt)` runs these steps in order:
  1. due activations;
  2. carrier integration and probes;
  3. emitters;
  4. modifiers;
  5. reacts;
  6. join timeouts.
- **The ledger invariant:** `budget = delivered + dissipated + held`, checked at every tick.
- **Safety limits** are a configuration value with defaults: maximum live carriers, activations per
  tick, deliveries per tick, node lifetime, total magic duration, and budget. Anything over a limit
  dissipates and is reported, so no limit ever throws an error.
- `cancel(handle)` revokes every modifier and ends every process. The energy they still hold
  dissipates (`cancelled`).

## 8. The Adapter port

```ts
interface Adapter {
  capabilities(): WorldCapabilities;   // dims, metersPerUnit, gravity, grounded concepts (ordered), sensed concepts, modifiers?
  deliver(d: Delivery): Receipt;       // grounded concept, signed amount, region, falloff, direction mix, frame, source → amount absorbed
  sense(q: SenseQuery): number;        // total amount of a concept present in a region
  probe(from, to, radius, source): Hit | null;
  applyModifier?(m): ModifierHandle;   // only if the world supports modifiers
  revokeModifier?(h): void;
}
```

OGMR also ships an *adapter kit* (falloff weights, direction fields, region tests, unit conversion) so
that adapters stay thin. Conformance checks verify that `0 ≤ absorbed ≤ |amount|`, that probes are
sane, and that sensed values are finite.

## 9. Codec and projection

**Continuity principle:** *every discrete choice is an argmax plus a confidence gate on energy.* For a
role, `when`, trigger, polarity, join mode, sensor or channel sign, the decoded energy is multiplied by
`gate = smoothstep(0, 0.5, p₁ − p₂)`, where p₁ and p₂ are the top two probabilities. Crossing a
decision boundary therefore passes through zero energy. Every effect is monotone and continuous in
energy, so behaviour stays continuous even where the structure flips.

The encoder writes decisions at ±3 logits. Canonical round trips stay exact, because the encoded
margin is above 0.9, and an interpolation path has a transition band about 18 % of the path wide
instead of a cliff. With ±8 logits and a 0.2 margin the band was about 2.5 %, which looked like a
step function at practical sampling rates (§11). The Performer also spreads carrier directions as a
function of the *real* `count`, so directions move continuously as `count` crosses an integer.

- **Tensor layout.** Each spell is 21 slots × F features plus 4 per-spell features. A magic is 8 spells
  plus 1 global. (Since [0006](0006-unbounded-magic.md) a tensor is one spell.) Each slot holds:
  - role logits;
  - share and sink logits;
  - every parameter, as a real number mapped through sigmoid or tanh onto its range (log-scaled where
    noted);
  - 3 channels, each a concept descriptor plus a weight logit and a signed scalar;
  - a sensor descriptor;
  - relay target logits over the forward offsets 1–7, plus a sink.
- **Concept descriptors** do not use names:
  - kind, one-hot, scaled by 2;
  - an **anchor vector**: the signed, budget-weighted resolution of the concept onto the codec's
    *root basis*, which is the root lexicon's concepts;
  - an 8-dimensional identity embedding derived from a hash, scaled by 0.5, which separates
    concepts that resolve to the same anchors.

  Decoding finds the nearest pairs of (concept, sign) among the concepts visible in the decode
  lexicon whose kind the role allows. It takes a softmax over squared distance and applies a soft
  threshold of θ = 0.1, which is continuous. Because decoding depends only on the descriptor, a tensor
  encoded under one lexicon decodes under another lexicon of the same root family. *(This was
  unreliable: across lexicons the identity hash could outweigh meaning. Fixed in
  [0003](0003-phase-3.md) §3.)*
- **Projection** is total. `decode(any real tensor)` always yields a valid magic: NaN and Inf become
  defaults, parameters are clamped by construction, and relays point forward only.
  `projectMagic(any JSON)` does the same for symbolic input.
- **The canonicalizer** clamps and normalizes values, prunes energy below ε and inert nodes, sorts
  siblings by a structural key, and orders spells topologically with ties broken by spell key. It
  remaps relay targets to match. It orders channels by *concept identity*, not by weight: tensor
  slots then align concept to concept, and the order never flips on numeric noise. It is idempotent.
- **Token stream.** A fixed vocabulary: structural tokens, 256 quantization bins, concept-index tokens
  local to the lexicon, signs and relay offsets. The decoding parser always succeeds.
- **Fusion operators:** `lerp`, `slerp`, slot-subtree `crossover`, `mutate` (Gaussian), `sample`, and
  symbolic `superpose(A, B, α)` (merging two magics into one DAG).

## 10. What Phase 1 must prove

1. Lexicon validation and resolution routes (native, descendant, degrade, bridge, refines, dissipate)
   are deterministic.
2. The **same magic** runs on the **same Performer** across four worlds, each with only its Adapter
   swapped:
   - an RPG with entities, stats and tags;
   - 2D rigid bodies;
   - falling sand with a heat field and gravity;
   - minimal 3D kinematics.

   Degradation is reported in the binding plan.
3. Stress spells behave as intended:
   - a heat-shedding projectile, then an explosion that damages terrain, emits heat, spawns fragments
     and applies a radial impulse;
   - a reactive ward with a threshold, cooldown and budget;
   - timed multi-phase effects with reversible and cancellable gravity.
4. The ledger is conserved and every magic terminates.
5. Codec checks:
   - round trips hold within tolerance, and token streams are a fixed point after one round trip;
   - **100 %** of Gaussian samples, interpolations, crossovers and mutations decode, validate and run
     on all four worlds without errors;
   - a blend benchmark reports how smooth behaviour is with gates and without them.

## 11. Phase 1 results (measured with `npm run check` and `npm run bench`)

- **Tests:** 66 tests pass, covering lexicon rules, resolution, the Performer, cross-world runs, the
  codec and continuity. Typechecked with `tsc` 7 in strict mode.
- **Same payload in four worlds:**
  - The firebolt magic runs unchanged on the same Performer in the RPG, rigid2d, sand and
    kinematic3d worlds.
  - Every run ends with a ledger imbalance below 10⁻⁹ and zero adapter errors.
  - The binding plan reports how each world degrades a concept. In the RPG, heat goes to the
    `burn` descendant. In kinematic3d, heat and cohesion dissipate. Voxel concepts run everywhere
    through the bridge.
- **Adapters are thin:** 57–145 lines of code each, against a 700-line shared Performer.
- **Generative safety:**
  - All 150 sampled, interpolated, crossed and mutated latents decode, validate, terminate and
    conserve energy on all 4 worlds.
  - So do 2,000 random latents (decode only).
  - So do uniformly random token streams.
  - Corrupted token streams always decode to valid magic. At 2 % corruption about 77 % still
    decode to runnable magic.
- **Continuity (step refinement 40 → 160 along latent lerps, in a contact-free reference world):**
  - Gated decoding gives refine ratios of about 3.7–3.9. About 4 means continuous.
  - Hard argmax gives about 1.0–1.15, meaning the jumps survive refinement.
- **Discontinuities that remain.** Items 1, 3 and 4 are resolved in [0002](0002-phase-2.md) §2–3. These do not come from the representation; they come from
  event semantics or physics:
  1. **Join-window expiry.** An arrival 1.05 s after its partner, with a 1 s window, discards the
     whole pooled energy. *Proposal:* soft windows, where pooled energy leaks at rate 1/window while
     waiting (continuous in arrival time), with a hard cap for termination.
  2. **Hit or miss in physical worlds.** In rigid2d the refine ratio is about 1, because the
     impact point jumps when a projectile stops reaching its target. This belongs to the world and
     is out of OGMR's scope.
  3. **Integer event counts.** One more react fire appears when `duration / cooldown` crosses an
     integer, and react thresholds trip on world state.
  4. **The 3-channel cap.** It drops the lightest concept when a blend produces four.

## 12. Deferred

- ~~Macros (R8).~~ Done in 0002 §4.
- Carriers moved natively by the world.
- ~~Emulating modifiers through repeated deliveries.~~ Done in 0002 §5 (R10).
- Magics that mix lexicon families.
- ~~A wrapped third-party physics engine.~~ Done in 0002 §6 (Rapier 3D).
- Fixed-point cross-platform determinism.
- Trained encoders.

## 13. Decision log

| Decision | Choice |
|---|---|
| What the core contains | Concept-free; it constrains how each use declares concepts (lexicons) |
| How lexicons become compatible | Shared root lexicons plus explicit bridges |
| What games can extend | Concepts and macros only; kinds and roles belong to the spec |
| Discrete states | Continuous-only spells; states are lexicon predicates |
| Size | Bounded spell trees; bigger magic is a bounded DAG of spells |
| Joins | Both `each` and `all`, chosen per spell |
| First root lexicon | Optional companion package in this repo |
| Units, determinism, time, test worlds, codec placement | SI units; seeded float64; host-driven `tick`; hand-rolled worlds; codec inside the format |
