# 0012 — The Performer calls adapters, and nothing more

- **Status:** implemented (2026-11-30) and accepted (2026-12-01). It answers the open item of 0011:
  should a carrier the Performer moves fall under world gravity, or fly straight?
- **Versions:** the spec is now edition 10. The formats are unchanged: `ogmr/0.7`,
  `ogmr-lexicon/0.6`, `ogmr-bridge/0.1`, `ogmr-tensor/0.7` and `ogmr-tokens/0.6`. The Adapter port
  changes (§3).

## 1. The answer

The user's answer to the open item:

> the format and representation only organize and structuring, only the real adapter tells how it
> interact with world, and also performer is more likely an adapter caller, it only controls when
> and how the representation is going to invoke those adapter

**The rule that follows.** The Performer decides *when* and *how* a magic calls its world:
- what each call carries, in which frame;
- when it happens;
- what the energy does.

It never acts in the world itself. The port holds only the calls the Performer makes. So neither
answer to the open item fits: no carrier is moved by the Performer, under gravity or straight.

## 2. What the review found

Everything in the Performer and the port, read against the rule:

| # | Machinery | Verdict | Why |
|---|---|---|---|
| 1 | **The simulated carrier:** in a world without carriers, the Performer moved each instance under world gravity and probed for its first contact | **Removed** | The Performer was the world's physics. A world that moves no carriers now lets them dissipate as `unsupported`, and the plan says `carriers -> dissipate`. |
| 2 | **`probe`** in the port | **Removed from the port** | Only the simulation called it. Worlds keep their own probes: the root's carrier kit needs one, and states that itself. |
| 3 | **`locate` and `LocateQuery`** in the port | **Removed from the port** | The Performer has not called it since 0010 removed `seek`. Homing in the carrier kit uses it, so the type moved to the kit. |
| 4 | **`gravity`** in the capabilities | **Replaced by an optional `up`** | It served the simulation, and in 2D it told pitch which way is up. `up` keeps the frame fact the Performer needs, without a physical quantity. |
| 5 | **"Native" carriers:** the run view's `native` flag, the spawn event's `native` detail and the viewer's dashed trail | **Removed** | Every carrier is the world's, so the distinction is gone. |
| 6 | **Conformance checks** of `probe` and `locate` | **Moved to the kit** | `checkCarrierWorld` checks what the kit relies on. The port's checks now launch, track and release one carrier, and check `up`. |
| 7 | **Launch directions and speed** (yaw, pitch, spread, fan, count) | **Kept** | They are how the Performer calls `launchCarrier`: placement in its frames. |
| 8 | **Lifetimes, contact shares, child timing** | **Kept** | When things happen, and what the energy does. |
| 9 | **Regions, growth, sweep, falloff and direction mix** | **Kept** | How the Performer calls `deliver`, `sense` and `applyModifier`. The world interprets them. |
| 10 | **Modifier rates, sense ramps, the ledger** | **Kept** | Energy and timing. |
| 11 | **Flattening in 2D** | **Kept** | Frames are the Performer's. It flattens its own frames and the positions a world reports, not the world. |
| 12 | **The adapter kit** (`regionDistance`, `falloffWeight`, `directionAt`, `distribute`) | **Kept** | Optional helpers an adapter may call. The adapter still decides. The Performer itself uses only `regionVolume`, to price modifiers. |

## 3. What changed

**The port** (spec §10):
- `capabilities()` loses `gravity` and gains an optional `up` (2D only).
- `probe` and `locate?` are gone. `Hit` stays, as what a world reports in `trackCarrier`.
- `launchCarrier`, `trackCarrier` and `releaseCarrier` are the only way a carrier moves. They stay
  optional: without them, carriers dissipate.
- The rule that a world skip ignored bodies moved from probes to carriers: a world SHOULD NOT let a
  carrier strike the bodies in its launch's `ignore`.

**The Performer** (spec §9.7):
- **No world moves carriers:** the activation's whole energy dissipates as `unsupported`.
- **The world refuses an instance:** a null handle or an exception dissipates that instance's energy
  as `unabsorbed`, as a refused modifier does.
- **A carrier modifier with no route** dissipates as `unsupported`. Otherwise, as before, the world
  tracks the carrier, and the Performer fires contacts and ends the carrier at its lifetime.
- **The binding plan** reports `carriers -> dissipate (the world moves none)`.

**The worlds:**
- **The reference world** (Appendix B) moves its own carriers, with what the Performer used to do:
  under its gravity, to the first contact. That is now the world's choice, and the vectors pin it
  down. `ReferenceCarriers` is that mover. With `carriers: false` the world has none.
- **The ideal world's carriers** fly straight until they expire. The ideal world uses them for the
  codec continuity measurements.
- **The six scene worlds** already moved their own carriers. They only swap `gravity` for `up`:
  rigid2d and sand declare it, the top-down RPG does not.

**The viewer** drops the dashed "native" trail, and flags a world that moves no carriers.

## 4. Consequences

- **The port is smaller,** and every call in it is one the Performer makes.
- **What a host gives up.** A world without carriers used to get gravity-only carriers for free.
  Now it has to move them: with the root's kit, with `ReferenceCarriers`, or with its own engine.
  Otherwise its carriers dissipate, and the plan says so.
- **The gallery is unchanged:** all six worlds already moved their own carriers.
- **Vectors.** Only `performer.json` changes.
  - **The same timing.** The reference world is stepped before each tick, so its carriers keep the
    Performer's old timing. Every scenario that kept its name delivers the same energy in the same
    number of ticks.
  - **What changes.** The call log gains `launch` and `release`. A contact now sits at the hit point
    itself: the Performer used to back it off the surface by the body radius plus 1 mm.
  - **Renamed scenarios.** The carrier scenarios now say what they show: the reference world never
    realised bounce, pierce, homing, recall or thrust.
  - **New.** A scenario covers a world without carriers.

## 5. Validation and what remains open

- **`npm run check`:** 238 tests pass.
  - **New:** a world without carriers dissipates the carrier and reports it; a refused carrier is
    unabsorbed; the kit's own checks run on the six scene worlds.
  - **Updated:** the test mock and the reference world move their own carriers.
- **Open:**
  - **The carrier kit lives with the root lexicon** (`lexicons/`), while `ReferenceCarriers` lives
    with the reference world in the Performer package. Both are world code. If more of them appear,
    a separate package of world helpers would be cleaner.
  - **`home`** in `CarrierLaunch` is still the cast origin, for worlds that cannot locate the caster.
    It is a frame fact, so it stays, but only a recall-style modifier uses it.
