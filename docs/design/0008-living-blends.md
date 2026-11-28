# 0008 — Blends that stay alive

- **Status:** accepted (2026-11-28). Follows [0007](0007-magic-graphs.md), which listed this as open.
- **Versions:** `ogmr-tensor/0.6`. The layout is unchanged; the encoding of empty fields and of
  parameters, and the decoding, change. `ogmr/0.5`, `ogmr-lexicon/0.4`, `ogmr-bridge/0.1` and
  `ogmr-tokens/0.5` are unchanged. The spec is now edition 6.

## 1. The gap

The kickoff asked that lerp, crossover and fusion of encoded spells decode to valid, executable,
*behaviourally smooth* spells. They were valid, executable and continuous, but continuous partly
by passing through nothing. A new benchmark, `npm run fusion`, decodes points along
`lerp(encode(A), encode(B), t)` and performs them in the ideal world:

| Blend | What changes | Dead before (delivers < 10 %) |
|---|---|---|
| heat burst → liquid burst | concept and kind | 58 % |
| heat burst → heat bolt | root role only: both deliver heat | 42 % |
| heat burst → slow field | role (emit → modify) | 69 % |
| ward → pulse | react trigger | 48 %, and a jump (refine ratio 1.00) |

The continuity benchmark had never shown this, because it measures whether blends are continuous,
not whether they stay alive. There were four causes.

1. **A concept's presence lived in the size of its descriptor.** Blending a channel with an empty
   one shrinks its descriptor. At 0.7 × heat it was "far from every concept", and decoding faded it
   to zero. This is why heat burst → heat bolt died at t = 0.3.
2. **A blend of two concepts matched neither.** The midpoint of heat and liquid was far from both.
3. **The root's gates did nothing.** Projection always sets the root's share to 1, so the
   confidence gates at the root were silently dropped: role, trigger, polarity and sensor. A
   trigger switch at the root was a genuine jump (ward → pulse). Role switches at the root looked
   continuous only because cause 1 had already faded both sides to nothing.
4. **Unused fields encoded the middle of their range,** and range ends encoded to an extreme. A burst
   blended toward a bolt flew at 18.9 m/s for 0.04 s at t = 0.75, when the bolt flies at 8 m/s for
   0.4 s. The extreme logit at the range ends (±13.8) pinned blends to their start.

## 2. The design

**A descriptor is an amount of concepts** (spec §7.1):
- **What the field holds.** A field reads only the kinds it holds and the basis concepts of those
  kinds. To an emit channel, heat blended with a slowing modifier is simply less heat.
- **Meaning fit.** The descriptor's meaning (its anchor on the root basis) is fitted by a unique
  non-negative ridge least-squares fit over the candidates' signed meanings.
  - A scaled descriptor reads as that concept at that presence.
  - A blend of two reads as both, crossfading.
  - Using both signs of one concept never helps the fit, so nothing cancels: half heating and half
    cooling is no concept.
- **Kind presence** splits each meaning among candidates of the same meaning, then by identity.
  Kind presence left over goes to concepts with no root meaning. So frostfire's `fear` crossfades
  with heat in its own lexicon, and it is still dropped where it has no counterpart.
- **Fading.** What no mixture explains fades: the larger of the anchor's and the kind's relative
  residuals. Cross-lexicon transfer keeps its meaning.

**Every gate takes effect, the root's too.** The root's gate scales what the root passes on: its
channels, its children and its carrier modifiers.

**Empty fields hold defaults,** and parameters use a stretched logit, `logit(0.01 + 0.98u)`, with a
clamp on decoding. A burst reads as a carrier that does not fly. Blends move evenly away from the
range ends, which still decode exactly.

**How it got there.** Each version was measured:

| Version | What it got right | What measuring found |
|---|---|---|
| Fit kind and anchor together, each concept with one sign chosen by the sign of its dot product | Element blends: 0 % dead | 2 of 6 learned-latent blends became jumps. The sign rule switches where a candidate may still carry weight, because the kind part pulls it in. |
| Fit the anchor only, with every sign as a candidate; kinds split afterwards; no discrete rule anywhere | All learned blends continuous | — |
| Root gate set on the root's share | — | No effect: projection resets the root's share. |
| Root gate applied to what the root passes on | Fixed the jump at a root role or trigger switch | — |
| Ridge μ = 1e-2 | — | Exact matches came back at 0.992, from spill onto same-kind concepts. |
| Ridge μ = 1e-4 | Exact matches at 0.9999. Firebolt's middle burst decoded into frostfire reads its true weights (cohesion 0.20, heat 0.45, kinetic 0.35); the old decoder read 0.10, 0.41, 0.31 plus a spurious vigor channel | — |
| Unused fields at their defaults | — | Exposed the extreme logit: the blended speed was 0.64 m/s, not about 6. |
| Stretched logit | 5.0 m/s at t = 0.75 | — |

Watching the blends in the viewer also found two old display bugs. A number formatter turned
"180" into "18", and a full sphere decoded as −0.999998 was drawn as a cone.

## 3. Results

**Fusion benchmark** (`npm run fusion`, ideal world, refine ratio 40 → 160):

| Blend | Dead before | Dead now | Least alive now | Refine ratio now |
|---|---|---|---|---|
| heat burst → liquid burst | 58 % | **0 %** | 97 % | 2.91 |
| heat bolt → kinetic bolt | 8 % | **0 %** | 97 % | 2.91 |
| heat burst → heat bolt | 42 % | **8 %** | 0 % | 3.47 |
| kinetic burst → heat bolt | 42 % | **8 %** | 0 % | 3.47 |
| heat burst → slow field | 69 % | **30 %** | 0 % | 3.73 |
| heat burst → cooling burst | 2 % | 2 % | 0 % | 3.64 |
| firebolt → phased | 0 % | 0 % | 20 % | 2.58 |
| firebolt → ward | 52 % | 50 % | 0 % | 3.83 |
| ward → pulse | 48 %, ratio **1.00** | 50 % | 0 % | **3.88** |

- **The remaining dead stretches are the world, not the decoder.**
  - A ward has nothing to sense in the ideal world, so whatever takes its structure delivers
    nothing there.
  - A slowing field acts, but delivers almost nothing.
  - Heating into cooling should pass through zero, and it does: 2 %, at the crossing.
  - A change of role passes through zero only where the role itself is in doubt: about 8 % of the
    way.
- **Continuity costs some steepness.** A blend now stays alive until a choice is in doubt, so the
  same change happens over a shorter stretch. Refine ratios at 40 → 160 are lower for three blends.
  At 160 → 640 they approach 4: firebolt → phased 3.51, heat → liquid 3.93, heat → kinetic 3.63.
  The continuity test now compares 160 with 640 steps.

**The learned codec** (`npm run train`):

| | Before | Now |
|---|---|---|
| Held-out structure preserved through 8 numbers | 91.5 % | **93.5 %** |
| Varying tensor dimensions | 437 | 393 (unused fields are now constant) |
| Random latents valid; runs safe | 1000/1000; 300/300 | 1000/1000; 300/300 |
| Latent blends continuous (160 → 640, 30 s runs) | 6 of 6 | 6 of 6 (ratios 2.33–3.96) |

Measuring the learned blends found one more jump, also present with the old decoder. The test
harness stopped runs at 10 s, and a flight ending just after that lost its payload. That is a jump in
the run's time limit, not in the codec: with a 30 s limit it falls from 0.895 to 0.003. The training
benchmark now runs for 30 s.

**Decoding speed** is unchanged, at about 2,200 spells per second, because the fit only runs for
channels that are present. **210 tests pass**, including 9 new ones in `test/fusion.test.ts`.

**In the viewer**, the new "Blends in tensor space" group shows points along three blends.
- At t = 0.5, fire into water is one emit of heat × 0.5 and liquid × 0.5. In the sand world it heats
  and floods.
- At t = 0.75, burst into bolt is a short hop at 5 m/s that bursts heat × 0.75.

## 4. What remains open

Taken together from all records, as of this one.

**The format:**
1. **Mixed-family magic.** A magic names one lexicon, so spells from different lexicon families
   cannot be composed into one magic, even with bridges between them. Composition is now
   first-class, so this is its most natural next need: a lexicon per spell.
2. **Randomness.** The Performer is deterministic, so random spreads, critical chances and chaotic
   paths become fixed or expected values. A seeded, specified generator carried by the cast would
   keep runs reproducible. Of Noita's 32 approximate spells, 18 involve randomness, but every one of
   them also needs another change, mostly shape.
3. **Shapes.** Regions are spheres and cones. Lines, walls and rings would close most of Noita's
   other approximations (15 involve shape).
4. **Bit-exact determinism across platforms.** Vectors match within 1e-9, because transcendental
   functions differ between engines. Lockstep multiplayer and replays would need specified
   implementations of those functions and exact vectors.
5. **Hard runtime limits cut behaviour.** `maxDuration` aborts a run, so a flight that ends just past
   the limit loses its payload: a jump, found here. A limit that fades out would keep behaviour
   continuous near it.
6. **Smaller codec points:**
   - the `join` mode decodes ungated, which matters only once a decoded spell is wired into a
     fan-in;
   - a relay root has nothing for its gate to scale;
   - unused emit channels have no default sign.
7. **Exact canonical labelling** for regular structures that colour refinement cannot split (0007).

**The design and its validation:**
8. **No second implementation** of the spec exists yet. It is the real test of the spec's
   precision.
9. **Worlds:**
   - four of the six test worlds have no creatures;
   - no world realises caster-following effects, conversions of projectiles in flight, or
     conditions on a carrier's own motion.
10. **The learned codec** has no smoothness objective. Its blends are continuous, but steep in
    places.
11. **The viewer's graph panel** is readable to about a hundred spells.
