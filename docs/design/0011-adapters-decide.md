# 0011 — Adapters decide how closely a world matches

- **Status:** implemented and accepted (2026-11-30). Requested by the user after 0010: review the
  cross-world machinery "with the same test".
- **Versions:** `ogmr-lexicon/0.6`, and the spec is now edition 9. `ogmr/0.7`, `ogmr-bridge/0.1`,
  `ogmr-tensor/0.7` and `ogmr-tokens/0.6` are unchanged. The root lexicon is version 0.3.0.

## 1. The test

The test from 0010: grammar stays in the format, and dictionary moves out. On accepting 0010, the
user added three points:
- The format and the representation are "just for organizing and structuring and limiting how magic
  or spells is formed, so we can have a unified view of them".
- That "is also not necessarily mean a spell or magic should work in all world as expected".
- "Whether it behaves similarly should depend on the adapter."

**The rule that follows.** Resolution may reroute energy only along relations that a lexicon or a
bridge declares. It never makes up a behaviour. How closely a world realises what it grounds is
its adapter's choice.

## 2. What the review found

| # | Machinery | Verdict | Why |
|---|---|---|---|
| 1 | **Modifier emulation (R10).** The Performer turned a modifier the world could not apply into continuous deliveries of a quantity along `[radial, forward, vortex, down]`, using the world's gravity. | **Removed** | It was the Performer imitating a concept the world does not have, with a fixed menu of directions in the lexicon format. It was not even faithful: 0002 noted that emulated low gravity floats resting bodies up. |
| 2 | **`Delivery.bias`**, the world-space push direction | **Removed** | It existed only for emulation. |
| 3 | **A grounding's `fidelity`** (`native` or `approx`) | **Kept, now reported** | The adapter's own statement of how closely it realises a concept. Adapters declared it, but nothing read it. The binding plan now lists `approx` targets. |
| 4 | **Delivery routing:** native, descendant, refines and bridges | **Kept** | Roots and bridges are the compatibility mechanism the user chose (2026-11-26). They say which grounded concept receives the energy; they shape no behaviour. |
| 5 | **`degrade`** | **Kept** | A lexicon's own declared fallback, and pure energy routing. An adapter that grounds the concept is never degraded. |
| 6 | **Sensing through relations,** split bridges included | **Kept** | The reading side of the same declared relations. The split-bridge reading is the user's choice (0009 §6). |
| 7 | **The sphere/cone standing in for an unknown shape** | **Kept** | Nothing is imitated: the Performer passes no shape, and the sphere/cone is the region's own bound. |
| 8 | **The simulated carrier** in a world without native carriers | **Kept** | Frames are the Performer's, and a carrier has to move for its children to have a place. It uses only what the world declares: its gravity and its `probe`. A world that wants more moves carriers itself (§5). |
| 9 | **Plan modes and ledger reasons** | **Kept** | They report what happened; they decide nothing. |

## 3. What changed

**The format:**
- **Lexicons.** A modifier no longer takes `emulate`, and a lexicon that declares it is rejected as
  having an unknown field. R10 is retired; its number is not reused.
- **Resolution.** `resolveDelivery(ref, grounded)` has no options, and the route step `emulate` is
  gone. The spec's §4.2 now states what resolution does not do.

**The Performer and the port:**
- **Emulation is gone.** A modifier with no route dissipates as `unsupported`, like any concept.
- **The port.** `Delivery` loses `bias`, and the kit's `directionAt` loses its bias argument.
- **The plan.** An entry lists as `approx` the targets the world grounds with `fidelity: 'approx'`.
  The report adds "approximated by the world: …".
- **Removed with it:** `RunStats.modifiersEmulated` and the `emulated` flag of an emitter in the
  run view.

**The worlds.** The kinematic adapter now chooses to realise `gravity` itself: within a modifier's
region, gravity is `g × (1 + value)`. It used to get kinetic pushes from the Performer. Under low
gravity its resting bodies now stay down and falling ones fall slowly.

**The root lexicon** (0.3.0). `gravity` loses its emulation and the sentence describing it.

## 4. Consequences

- **A world either realises a concept, or the energy dissipates and the plan says so.** No
  third path exists in which the Performer approximates for it.
- **Kinematic3d plans gravity as `native`.** The field wand delivers 11% as gravity there, as in the
  other worlds that change gravity. The top-down RPG still dissipates it.
- **Vectors.** All of them change, because the root lexicon's hash changes. The resolution vectors
  lose the gravity column and the world that differed from another only in gravity.

## 5. Validation and what remains open

- **`npm run check`:** 230 tests pass. The two lexicon tests and three Performer tests on emulation
  became two tests:
  - resolution never imitates, and a lexicon cannot ask it to;
  - an adapter decides. Rigid2d and kinematic3d realise gravity, the RPG dissipates it, the plan
    repeats the RPG's `approx` claims, and kinematic3d's gravity field is applied and revoked like
    any modifier.
- **Open:**
  - **The simulated carrier still falls under the world's gravity.** Flying straight would assume
    even less about a world. It would also change how every Performer-moved carrier in the tests
    behaves. *Answered by the user: the Performer moves no carriers at all (0012).*
  - **`fidelity` has only two values.** A finer statement, if a host needs one, would come from the
    adapter, not from the format.
