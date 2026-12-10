# 0013 — Information-flow core: dimension-agnostic, 3-kind lexicons and two-layer DAGs

- **Status:** implemented and validated (2026-12-10; refined with Route 2 Single-Stage Atomic `Spell`). Follows
  [0010](0010-thin-format.md), [0011](0011-adapters-decide.md) and
  [0012](0012-performer-calls-adapters.md).
- **Scope:** push the "grammar in core, dictionary in lexicons & worlds" test to its logical limit:
  1. remove all 2D/3D spatial assumptions from the format, codecs and Performer;
  2. generalise physical "energy" into a dimensionless conserved flow measure (`flux`);
  3. collapse dead lexicon metadata from 5 physical kinds to 3 operational information-flow kinds;
  4. move parameter ranges out of core spec constants into lexicons;
  5. enforce a strictly non-collapsible two-layer boundary between single-stage atomic `Spell`s
     (at most 1 driver + 4 leaves) and multi-stage `Magic` DAGs.

---

## 1. Motivation: what a code audit of edition 10 revealed

`0010`–`0012` stripped carrier physics, modifier emulation and carrier simulation from the core.
Auditing `src/format/` and `src/performer/` against the goal of a truly domain- and
dimension-agnostic representation exposed four remaining physical couplings:

1. **Hardcoded 2D/3D Euclidean space in the core.**
   - `WorldCapabilities` fixes `dims: 2 | 3`, `metersPerUnit`, and `up?: Vec3`.
   - `Frame` and `Cast` fix `pos`, `vel`, `forward`, `normal` (`Vec3`), and the Performer flattens
     2D vectors (`flatP`, `flatV`), rotates headings (`directions`, `sweep`), and grows radii
     (`grownRadius`).
   - Node roles hardcode spatial fields (`radius`, `coneCos`, `falloff`, `dir[3]`, `growth`,
     `sweep`, `speed`, `yaw`, `pitch`, `spread`, `fan`, `bodyRadius`).
   - `startModify` prices every modifier by **3D spherical cone volume** `(4/3)πr³(1 - coneCos)/2`
     even in 2D worlds (`rpg-grid`, `rigid2d`, `sand`).
2. **Dead physical metadata in the 5 lexicon kinds.**
   - `predicate` is never executed, routed, sensed, delivered or token-encoded anywhere in the core.
   - `substance` and `quantity` follow the exact same code path everywhere in `magic.ts`,
     `macro.ts`, `descriptor.ts`, `binding.ts` and `performer.ts`; the only operational difference
     is that `quantity` carries `signed: boolean` while `substance` is implicitly unsigned.
   - `dim` (`L/T/M/A`), `measure`, `phase`, `vector`, `support`, `decay` and `quantity.algebra` are
     validated on registration and then **never read** by the Performer or codecs.
3. **Hardcoded SI parameter ranges (`src/format/spec.ts`).**
   - `0.05–30 m`, `0–300 m/s`, `0–60 s`, `1–64` count and a single global `threshold` (`1e-2–1e6`)
     do not fit micro-scale, planetary-scale, turn-based or normalised `[0, 1]` social/occult
     domains.
4. **Misplaced `join` and awkward `shape`.**
   - `join` and `window` live on `Spell` even though a lone spell has no incoming links, leaving the
     ungated `join` codec defect noted in [0008](0008-living-blends.md) §4.
   - `shape` has no `refines` chain and no root-basis anchor in `ConceptSpace`, so it cannot degrade
     to a parent shape or crossfade in tensor space.

---

## 2. Core model: dimension-agnostic information flow `(Locus, Flux)`

What flows along every edge of an OGMR graph is a pair `(Locus, Flux)`:

- **`Locus` (opaque context handle).** Created, evolved and interpreted exclusively by the Adapter.
  - In a 3D physics world: `{ pos, vel, forward, normal, subject? }`.
  - In a 2D grid world: `{ x, y, dir, entityId? }`.
  - In a 0D social / information / occult graph: `{ actorId, topicId?, edgeFrom?, ritualSlot? }`.
  - The core never reads inside `Locus`; `run.view()` simply exposes each active process's current
    `Locus` for host presentation.
- **`Flux` (dimensionless conserved flow measure).**
  - Replaces physical "energy / essence / Joules" in the core.
  - Plays the four domain-neutral mathematical roles the runtime and codecs need:
    1. **Termination / anti-explosion measure** on unbounded DAGs ($\sum w_i \le 1$, quantum
       cutoff $\varepsilon$).
    2. **Continuous gating amplitude** so discrete choices fade smoothly to zero across neural
       decision boundaries (`gate(margin) * flux`).
    3. **Arbitrage-free exchange medium** across `refines`, `degrade` and `bridge` relations
       (`amount = flux / cost`).
    4. **Auditable ledger** (`budget = delivered + dissipated + held`).
  - Interpreted by each lexicon according to its domain: physical energy in `ogmr.physical`,
    attention / credibility / influence in a social lexicon, spirituality / causality weight in an
    occult lexicon. Worlds that do not need variable magnitude simply cast with `budget = 1`.
- **Strict monotonicity (decided).** Inside a single `perform`, `Flux` is strictly non-increasing
  (no `extract` port call in core). Mid-world replenishment, siphoning or viral amplification is
  expressed cleanly by world state triggering a subsequent `perform`.
- **No structural fallback branches (decided).** Lexicons are expected to be valid for the worlds
  that use them; unsupported or unabsorbed deliveries do not introduce fallback control-flow edges
  in the graph, and simply dissipate into the ledger.

---

## 3. Simplified lexicon grammar: 3 operational kinds + declared ranges

### 3.1 Three kinds (replacing five)

| Kind | Replaces | Core operational fields | Domain examples |
|---|---|---|---|
| **`signal`** | `quantity` + `substance` (`predicate` removed) | `cost > 0`, `signed?` (default `false`), `senseRange?`, `refines?`, `degrade?`, `meta?` | heat, kinetic, liquid, creature / trust, fear, rumor / sanity, karma |
| **`modulation`** | `modifier` | `cost > 0`, `algebra` (`offset` \| `multiplicative`), `neutral`, `bounds`, `refines?`, `degrade?`, `meta?` | gravity, drag, bounce, homing, speed, spread, growth, sweep / viral, stealth, silence |
| **`scope`** | `shape` + hardcoded sphere/cone | `params?` (bounded parameter specs, inherited along `refines`), `refines?`, `meta?` | sphere, cone, line, wall, shell / direct, k-hop, faction / true-name, bloodline |

- Physical metadata (`dim`, `phase`, `measure`, `unit`, `support`, `decay`) moves into optional
  free-form `meta` (still included in the lexicon content hash, never interpreted by the core).
- **`scope` participates in `refines` and `ConceptSpace` anchors.** A world lacking `wall` resolves
  along `wall -> sphere`; a social world lacking `2-hop` resolves along `2-hop -> 1-hop -> direct`.
  A child `scope` inherits its parent's parameter slots in order so tensor interpolation keeps
  shared parameters aligned.

### 3.2 Lexicon-declared parameter ranges

- Pure dimensionless ratios (`share`, `weight`, `perContact`, `perFire`, `entry`) remain fixed in
  `[0, 1]` as grammar invariants.
- Time and multiplicity parameters (`onset`, `duration`, `cooldown`, `window`, `count`) move to an
  optional lexicon-level `ranges` block (inherited via `extends`, with spec defaults when omitted).
  Codecs encode all bounded parameters in normalised `[0, 1]` unit space so meaning scales naturally
  across lexicons (e.g. seconds vs. turns).
- `gate.threshold` (formerly `react.threshold`) uses the sensed `signal`'s own `senseRange` (with
  lexicon default fallback), avoiding a single global `1e-2–1e6` range that wastes precision on
  `[0, 1]` signals.

---

## 4. Non-collapsible two-layer topology: `Spell` vs. `Magic`

Making `Spell` itself a bounded information-flow DAG risks collapsing the two layers into a
redundant nesting if both layers do the same job. To keep the layers **strictly non-collapsible**,
each layer owns responsibilities the other layer does not have:

| Responsibility | **`Spell` (bounded generative atom / definition)** | **`Magic` (unbounded orchestration / instance graph)** |
|---|---|---|
| **Control depth** | **Single-stage atomic** (`<= 1` driver + `<= 4` leaves; zero control-to-control chaining) | **Arbitrary multi-stage control DAG** (chaining carriers, gates, timers, mines, throwers, crit-checks via `port -> instance` links) |
| **Identity & reuse** | Pure content-addressed **definition** (`spellHash`), zero global wiring | Holds `defs: Spell[]` and `instances: Instance[]`; one `Spell` definition can be instantiated arbitrarily many times and swapped in-place |
| **Synchronisation** | Local single-stage fan-out / fan-in (`start`/`contact`/`end`/`expire`, per-leaf `onset` stagger; **`each`-only**) | Exclusively owns **`join: 'each' \| 'all'`**, **`window`**, and `mergeLoci` synchronisation barriers |
| **Lexicon scope** | **Single lexicon** (self-contained, single-family codec unit) | **Multi-lexicon orchestrator** wiring spells from unrelated families, locked by `pins` |
| **Generation vs. composition** | Fixed typed-slot unit encoded by tensor & token codecs (`1 Driver + 4 Leaves`, `encode/decode/lerp/crossover/mutate`) | Symbolic composition only (`single`, `superpose`, `attach`, `wire`); never encoded into one tensor |

Moving `join` and `window` off `Spell` and onto `Magic` instances also eliminates the ungated-`join`
codec defect recorded in [0008](0008-living-blends.md) §4.

### 4.1 Single-Stage Atomic `Spell` layout (`1 Driver + 4 Leaves`, `SPELL_NODES = 5`)

Empirically, allowing arbitrary control-to-control chaining inside an 8-node `Spell` pulled multi-stage mechanics (timer bolts, proximity mines, throwers, crit-on-wet) inside single `Spell`s, weakening latent regularity (3,905 floats, 120 edge logits, role collisions across generic slots) and leaving the `Magic` DAG layer under-utilised.

Accordingly, `ogmr/0.8` enforces a **Single-Stage Atomic `Spell`** rule (Route 2):

- **Bounded typed topology (`SPELL_DRIVERS = 1`, `SPELL_LEAVES = 4`, `SPELL_NODES = 5`):**
  - At most **1 control driver** (`propagate` or `gate`). Canonical form always pins the driver at node `0`.
  - At most **4 leaf nodes** (`emit`, `modulate`, or `port`), preserving per-leaf `onset` time staggering (e.g. telegraph + delayed aftershocks).
  - **Edges are strictly `driver -> leaf`** (`from = driver`, `to = leaf`): zero `driver -> driver` or `leaf -> *` edges inside a `Spell`. Same-driver multi-event branching (`start` trail + `contact` hit + `end` blast + `expire` fizzle) and multi-event fan-in (e.g. `contact` + `end` -> same `emit`) are preserved.
  - All multi-stage control flows (`propagate -> propagate`, `propagate -> gate`, `gate -> propagate`, `gate -> gate`) live exclusively in the enclosing **`Magic` DAG** via `port -> instance` links, making every stage reusable and swappable.
- **Roles (5 pure information-flow operators):**
  - *Drivers (<= 1):*
    - `propagate` (formerly `carrier`): hands `count` instances to the world with `scope`/`modifiers`; forwards child `(Locus, Flux)` flows on `start`, `contact`, `end` and `expire` events, rationing contact flux by `perContact`.
    - `gate` (formerly `react`): watches `periodic` time or observes a `signal` at `(locus, scope)` over `duration` with `cooldown` and `perFire`, emitting `start` event flows on fire.
  - *Leaves (<= 4):*
    - `emit`: injects weighted `signal` channels into the world over `duration` (instant if `≤ INSTANT`), passing `{ locus, scope, aspects, progress }`.
    - `modulate`: binds reversible `modulation` channels for `duration`; guaranteed `revoke` on end, exhaustion or cancel.
    - `port` (formerly `relay`): open output port exposing `(Locus, Flux)` to the enclosing `Magic`.
- **Entry & edges:**
  - `entry[0..N-1]` ($\sum \le 1$): splits arriving flux to starting nodes of the Spell (e.g. a 0-driver spell feeds leaves directly; a 1-driver spell feeds the driver and optionally direct-entry leaves).
  - `edges`: directed tuples `{ from, event, to, weight }` where `nodes[from]` is the single driver and `nodes[to]` is a leaf. Per-driver outgoing weight sums to $\le 1$ (budget conservation).
- **Typed `TensorCodec` (`1 Driver + 4 Leaves`):**
  - Dedicated Driver slot (`driverSize`: `null | propagate | gate`, no signal channels) + 4 Leaf slots (`leafSize`: `null | emit | modulate | port`, no carrier/gate fields) + 6 entry logits + 17 `driver -> leaf` edge logits (`4 leaves × 4 events + null`).
  - Shrinks `ogmr.physical` tensor size from **3,905 -> 2,060 floats (1.9× smaller)** and edge logits from **120 -> 17 (7× fewer)**, while aligning `0-driver` and `1-driver` `emit` payloads in the exact same Leaf slots (`heat burst -> heat bolt` fusion: **0% dead, 42% minLive, 3.69 refine ratio**; `firebolt -> phased`: **0% dead, 100% minLive, 3.87 refine ratio**).
- **Domain parameter attachment (dual track):**
  - Each active node carries up to **1 primary `scope`** (`{ concept, args }`) plus continuous
    **`modulation` aspect slots** (so discrete topologies degrade via `scope.refines`, while
    continuous attributes like `speed`, `yaw`, `spread`, `bounce`, `homing`, `growth`, `sweep`,
    `viral`, `stealth` interpolate smoothly in tensor space).

---

## 5. Minimal `Adapter<L>` port and package boundaries

```ts
export interface Adapter<L = unknown> {
  capabilities(): WorldCapabilities; // name, groundings, senses, scopes?, aspects? (no dims/up/metersPerUnit)
  deliver(d: Delivery<L>): Receipt;  // concept, amount, locus, scope?, aspects, progress, elapsed, source?
  sense(q: SenseQuery<L>): number;   // concept, locus, scope?, aspects, elapsed, source?
  applyModifier?(m: ModifierApplication<L>): ModifierHandle | { handle: ModifierHandle; costScale?: number } | null;
  moveModifier?(h: ModifierHandle, locus: L): void; // optional live carrier locus tracking
  revokeModifier?(h: ModifierHandle): void;
  launchCarrier?(l: CarrierLaunch<L>): CarrierHandle | null; // locus, index, count, scope?, modifiers, source?
  trackCarrier?(h: CarrierHandle): CarrierState<L> | null;   // { locus, contacts: CarrierContact<L>[], stopped }
  releaseCarrier?(h: CarrierHandle): void;
  mergeLoci?(entries: ReadonlyArray<{ locus: L; weight: number }>): L; // optional for Magic join:'all'
  evolveLocus?(locus: L, aspects: readonly ResolvedAspect[], elapsed: number): L; // optional gate sweep
}
```

Package boundaries (realised):
1. **Core Format** (`src/format/`): lexicon rules, resolution, projection, canonicaliser, codecs (zero spatial imports).
2. **Core Performer** (`src/performer/`): Performer, `Run<L>`, `Adapter<L>` port, binding plan, ledger, conformance (zero `Vec3`, zero `ReferenceCarriers`, zero geometry helpers).
3. **Lexicons** (`lexicons/`): pure data declarations (`ogmr.physical`, `ogmr.social`, `ogmr.occult`).
4. **World Kits** (`kits/`): optional world helpers (`vec`, `spatial`, `physical-carriers`, `physical-shapes`, `reference`).

---

## 6. Pricing candidates (evaluated empirically -> M2 + P3 selected)

Pricing rules are intentionally kept open until tested across worlds and budget scales:

- **`modulate` (`modify`) rate:**
  - **M1 (pure time):** `rate = cost * |strength|`.
  - **M2 (adapter `costScale`):** `rate = cost * |strength| * costScale` (3D volume in 3D, 2D area in 2D, target count in 0D/RPG, default `1`).
  - **M3 (legacy 0.7):** hardcoded 3D sphere volume in all worlds (baseline only; known 2D leak).
- **`propagate` (`carrier`) modifier pricing:**
  - **P1 (current 0.7 — config share):** modifier strength stays as authored; channel weight sets budget fraction spent over carrier lifetime.
  - **P2 (hard burn — unified with `modulate`):** `rate = cost * |strength|`; modifier shuts off mid-flight when its allocated flux is exhausted.
  - **P3 (budget-scaled strength):** `effectiveStrength = strength * min(1, allocated / (cost * |strength| * duration))` — smooth attenuation when underfunded, never cuts abruptly mid-flight.

---

## 7. Prototype experiments

Two standalone benchmarks validate the highest-risk assumptions of this proposal against the
unmodified edition-10 Performer and test worlds:

### 7.1 Experiment A: 8-node Flow DAG vs. 21-slot Tree codec ([bench/exp-0013-flow-dag.ts](../../bench/exp-0013-flow-dag.ts))

Every spell is mapped in BFS slot order onto an 8-node upper-triangular Flow DAG (`EDGE_NEG = -15`,
per-node confidence gates applied uniformly to incoming `entry` and `edges` — which also fixes the
ungated root/relay gate corner cases). Decoded DAGs are losslessly lowered to `ogmr/0.7` magics
(inlining live-frame `start` children of carriers) and run on the exact same `Performer` and
`idealScene`.

- **Dimension & capacity:**
  - `21-slot Tree (ogmr-tensor/0.7)`: **8,193** floats (`21 × 390 + 3`).
  - `8-node Flow DAG` (identical node fields): **3,201** floats (`8 × 384 + 129` wiring, **2.56× smaller**); ~2,329 floats (**3.52× smaller**) with de-spatialised fields and channel/mod slot union.
  - Across **380 random wand spells**, max node count is **6** (`0 / 380` truncated).
- **Round-trip equivalence:** `L2_diff <= 9.3e-6` across all fixture spells (`1e-12` on bursts).
- **Direct tensor fusion (all 9 `bench/fusion.ts` pairs + DAG-native pairs):**

| Pair | Tree dead / minLive / ratio | DAG dead / minLive / ratio |
|---|---|---|
| `heat burst -> liquid burst` | 0% / 97% / 2.91 | 0% / 97% / 2.91 |
| `heat bolt -> kinetic bolt` | 0% / 97% / 2.91 | 0% / 97% / 2.91 |
| `heat burst -> heat bolt` | 8% / 0% / 3.47 | **7% / 0% / 3.76** |
| `kinetic burst -> heat bolt` | 8% / 0% / 3.47 | **7% / 0% / 3.76** |
| `heat burst -> slow field` | 30% / 0% / 3.73 | 30% / 0% / 3.73 |
| `heat burst -> cooling burst` | 2% / 0% / 3.64 | 2% / 0% / 3.64 |
| `firebolt -> phased` | 0% / 20% / 2.58 | **0% / 97% / 2.77** |
| `firebolt -> ward` | 50% / 0% / 3.83 | 50% / 0% / 3.83 |
| `ward -> pulse` | 50% / 0% / 3.88 | 50% / 0% / 3.88 |
| `trail(start) -> blast(end)` *(event crossfade)* | 3% / 0% / 3.86 | **0% / 95% / 3.88** |
| `5-stage chain -> internal diamond` *(DAG-only)* | N/A (exceeds 3 levels / non-tree) | **7% / 0% / 3.76** |

- **Learned autoencoder** (300 train / 80 held-out random wand spells, 32 PCA components, 8D latent):
  - `21-slot Tree`: `varyingDims = 347`, loss `0.99 -> 0.10`, held-out structure **74/80 (92.5%)**, random valid `200/200`.
  - `8-node Flow DAG`: `varyingDims = 339`, loss `0.99 -> 0.09`, held-out structure **75/80 (93.8%)**, random valid `200/200`.
  - *Key engineering takeaway:* setting absent edge logits to `EDGE_NEG = -15` rather than `-30`
    avoided PCA/MLP variance spikes on the 112 edge logits (which had dropped held-out structure to
    83.8% at `-30`) while keeping round-trip drift below `1e-5`.

### 7.2 Experiment B: Billing strategies ([bench/exp-0013-billing.ts](../../bench/exp-0013-billing.ts))

Tested across 0D/2D/3D footprints and normal / low-budget / `w = 0.001` exploit carriers:

- **`modulate` (`modify`) billing (gravity `cost=0.05, s=0.5, dur=4s`):**
  - **M1 (pure time, `costScale = 1`)**: rate is `0.025/s` regardless of radius (`r=1.5m` and
    `r=8.0m` cost the same — removes all area/volume balance pressure).
  - **M3 (legacy hardcoded 3D volume)**: in a 2D world at `r=4m`, `B=5` cuts a 4s modifier down to
    `0.75s` because it bills `268 m³` instead of `50 m²`.
  - **M2 (adapter `costScale`)**: 2D `r=4m` bills `50 m²` (`3.98s` at `B=5`), 3D `r=4m` bills
    `268 m³` (`0.75s` at `B=5`), 0D 5-actor social scope bills `5` (`4.00s` at `B=5`), and any
    world that prefers pure time simply returns `costScale = 1`.
- **`propagate` (`carrier`) modifier billing (`homing`, `bouncy`, `pierce`):**
  - **P1 (current config share)**: normal wands are budget-invariant, *but* the `w = 0.001` exploit
    buys full `bounce=16, homing=6, pierce=16` for 3s even at `B = 5`.
  - **P2 (hard continuous burn)**: closes the exploit (`0.02–0.25s` active at `B = 5`), *but* shuts
    modifiers off abruptly mid-flight (`active=0.49s/1.8s` on low-budget homing), creating a
    trajectory kink and requiring worlds to support mid-flight modifier revocation on carriers.
  - **P3 (smooth budget-scaled strength)**: closes the exploit cleanly (`w = 0.001` at `B = 5`
    attenuates to `1–8%` strength, `bounce=16 -> 0..1`), keeps normal wands (`w = 0.01`, `B >= 25`)
    at `100%`, requires **zero** mid-flight carrier revocation protocol in adapters, and remains
    smooth in `budget` and `weight` for neural blends.

---

## 8. Finalised decisions (implemented in `ogmr/0.8`)

1. **Billing:** **M2** (adapter `costScale` on `modulate`) + **P3** (smooth budget-scaled strength on `propagate` modifiers).
2. **Spell/Magic boundary (Route 2):** Single-stage atomic `Spell` (`<= 1` driver + `<= 4` leaves, `SPELL_NODES = 5`, edges strictly `driver -> leaf`), preserving per-leaf `onset` staggering and same-driver multi-event branching, lifting all multi-stage control flows into `Magic` DAGs.
3. **Validation across full arsenal:** 389 Noita presets (364/364 = 100% expressible coverage), 491 total Studio presets, linked Noita Magic DAGs more than doubled (`41 -> 86`, `22.1%`), 100% passing test suite across 6 spatial + 2 0D worlds with zero structural or conservation errors.
