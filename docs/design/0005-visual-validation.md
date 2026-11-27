# 0005 — Phase 5: validating by sight, and what it found

- **Status:** accepted for Phase 5 prototyping (2026-11-27). Builds on [0001](0001-foundations.md)
  to [0004](0004-phase-4.md).
- **Versions:** `ogmr/0.4`, `ogmr-lexicon/0.4`, `ogmr-tensor/0.4` and `ogmr-tokens/0.4`. The bridge
  format is unchanged at `ogmr-bridge/0.1`. The spec is now edition 3.
- **Scope:** the user's direction after Phase 4: reports and logs are not enough to validate the
  design; the examples have to be seen working, in real scenes.

## 1. The viewer

`npm run viz` starts a local viewer at http://localhost:5178 ([viz/](../../viz/server.ts), no
dependencies). It runs any example, or a card list you type, in any of the six worlds and replays it.

- **What it records.** Every frame holds the world's own state, drawn in metres, and what the
  Performer has in flight. That comes from the new `run.view()`, the same call a game would use.
- **The detail page** has:
  - a timeline to scrub and play;
  - a film strip of six moments side by side;
  - the energy split (delivered, by concept and sign; in flight; dissipated, by reason);
  - the event log;
  - the canonical spell tree.
- **The overview** (`/overview?id=…`) shows one example on all six worlds at once. In each panel:
  - the starting world is faint and the final world solid;
  - every carrier path, burst and lasting area is drawn, and each area's swept path;
  - every contact is marked.

  Every example was checked this way, with screenshots of each sheet.

## 2. What watching found

Every one of these passed the Phase 4 tests and reports.

| Seen | Cause | Fix |
|---|---|---|
| A host has nothing to draw a projectile with: only its spawn and end are reported | No presentation API | `run.view()` (§9.14). Events carry `slot`, `id` and the frame's `forward` (§9.13) |
| "Freeze" reads as 98 % heat | The ledger and view kept no sign | Signed `ledger.net`, and signed parts in the view |
| A placed charge never explodes in Rapier | The adapter reported "stopped" when the projectile came to rest, so the Performer ended it on contact and dropped its expiry payload | `stopped` means absorbed or destroyed only; a resting carrier waits for its lifetime |
| The Rapier wave path flies off sideways | A drift of amplitude × 4π m/s, and a reference direction turned by the wave itself | The sideways velocity is a cosine about a heading that excludes the wave |
| Wards and mines never fire in the RPG world | Its kinetic sense ignored walking | Walking velocity is counted |
| Homing missiles could seek, and strike, the caster's wounded ally | No allegiance in `locate` or `probe` | The world's own policy: the caster's team is skipped. The spec allows it (§10) |
| Thrown spells can't aim up in side-view worlds | `pitch` was 3D-only | Pitch turns against in-plane gravity; top-down maps have no up (§9.7) |
| A token round trip makes a zero `yaw` or `pitch` 0.006–0.012 rad | 256 bins have no centre bin | Quantisation is piecewise linear around each default, so defaults survive exactly (§8.2) |
| A boomerang never comes back | Worlds without a caster body locate no caster; a target dead behind has no turn axis | `seek: null` falls back to the cast origin (`home` for native carriers); a parallel target gives a level turn |
| rigid2d "repairs" undamaged bodies | Its integrity had no cap | Repair mends only what is missing |
| A rock wall is a cone in 3D | The format had no 3D fan | **`fan`** on carriers (below) |
| A meteor storm lands every rock in one spot | Every fire of a react is identical | **`sweep`** on reacts (below) |

**The examples needed staging, too.** Healing showed nothing because nobody was hurt. Crit-on-wet
had no wet target, homing aimed straight at its target, and bouncing hit a body first. Casts also
started inside the caster's body, which burned the caster with their own trail.

`SceneOptions.stage` adds what the examples act on:
- the cast leaves from the caster's hand;
- a wounded ally, cracked crates and a wounded mob stand beside the caster;
- a goblin stands in a puddle, which the RPG world now models as wetness;
- the RPG map is larger.

Scenes also take named aims: `ahead`, `open` (open space), `floor` (bounce first) and `off-target`
(seekers have to turn). Each example states which aim shows its mechanic. The plain scenes stay the
regression baseline.

## 3. Format 0.4

- **`fan` ∈ [0, 1] on carriers.** In 3D it blends the cone spread into the level fan about the frame
  normal; it has no effect in 2D. At 1, five rocks form a wall across the path; at 0, they form a
  cone. It is continuous: fan 0.30 → 0.31 moves the impacts by under 5 cm.
- **`sweep` ∈ [−6, 6] rad/s on reacts.** Each fire's aim is turned about the frame normal by
  `sweep × (t − start)`. The meteor storm sweeps from −0.6 to +0.6 rad over its 3 s, so its rocks
  land across the field. Without sweep, every fire lands in the same spot. It is continuous in time
  and in sweep.
- **Codecs.** Each adds the two fields: the tensor slot is 241 values (tensor 40,521), and tokens
  write `fan` after `range` and `sweep` last in a react.

## 4. Results

- **Tests: 170 pass** (153 before). The 17 new ones are in
  [test/staged.test.ts](../../test/staged.test.ts) and pin what the viewer showed:
  - healing mends the ally, the crate and the mob;
  - repair is capped;
  - the ward and the mine fire on walking goblins;
  - crit-on-wet fires only on the wet goblin;
  - homing never ends on the ally;
  - bounce and expiry fire under their aims;
  - the delayed blast explodes in Rapier;
  - the wave does not drift;
  - pitch rises in a side view and does nothing top-down;
  - the boomerang returns;
  - token defaults are exact;
  - fan levels the wall, and is continuous;
  - sweep spreads the fires.
- **Vectors.** All were regenerated for 0.4. Beyond the version strings and the new fields, the only
  Performer change is that `modifier-revoke` now names its spell.
- **Noita coverage is unchanged.** Noita is a 2D game, and its random spreads remain approximations;
  `fan` and `sweep` matter for 3D worlds and repeated fires.

## 5. Still open

- **Worlds without creatures.** rigid2d, sand, kinematic3d and Rapier have none, so creature-seeking
  examples fly straight there. That is honest, but it shows nothing.
- **Still deferred:** mixed-family magic and fixed-point determinism, as in 0004.
- **Not realised by any world:** caster-following effects, conversions of other projectiles in
  flight, and conditions on a carrier's own motion.
- **The learned codec** has no smoothness objective yet.
- **No second implementation** of the spec exists.
