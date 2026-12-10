# OGMR

Stands for **"Open Game Magic Representation"** — a public, open-source, **dimension-agnostic information-flow format and runtime** for dynamic game worlds and abstract domains.

OGMR ships exactly two lean core deliverables under `src/`:

1. **The format (`ogmr/0.8`, `ogmr-lexicon/0.7`, `ogmr-tensor/0.8`, `ogmr-tokens/0.7`).**
   - **Zero spatial assumptions in core:** no coordinates, vectors, `dims`, `radius`, `coneCos`, or SI units. Worlds communicate via opaque `Locus` handles and conserved dimensionless **Flux**.
   - **Three closed operational lexicon kinds:** `signal` (conserved payloads & sensors), `modulation` (reversible fields & continuous aspects), and `scope` (domain-defined targeting/extent/propagation concepts with `refines` inheritance and cross-family bridges). Lexicons declare domain-scale parameter `ranges` and per-signal `senseRange`.
   - **Two non-collapsible DAG layers:**
     - **`Spell`**: bounded 8-node upper-triangular Flow DAG (`emit`, `modulate`, `propagate`, `gate`, `port`), single lexicon, local `each`-only flow — the sole unit of the total tensor (`3,905` floats for `ogmr.physical`) and token (`352` vocab) codecs.
     - **`Magic`**: unbounded orchestration graph (`defs`, `instances`, `entry`, `links`) owning `SpellDef` sharing/deduplication, multi-lexicon `pins`, and `join: 'all'` synchronisation barriers via `single`, `superpose`, `attach`, `instantiateDef`, and `wire`.
   - **Canonicaliser & projection:** total projection plus numbering-independent WL canonicalisation with automatic `SpellDef` deduplication running in near-linear time.
2. **One target-independent `Performer<L>`.**
   - Executes any valid `Magic` against any world — 3D physics, 2D grids, falling sand, or **0D non-spatial graph worlds** (social rumour networks, occult sympathetic causality) — through a tiny synchronous `Adapter<L>` port.
   - Enforces exact flux conservation (`budget = delivered + dissipated + held`, imbalance `< 1e-9`) under **M2 + P3 billing** (`costScale` reported by the adapter on `modulate`, smooth budget-scaled effective strength on `propagate` modifiers and `emit`/`gate` aspects).

Design records live in `docs/design/` — start with **[docs/design/0013-information-flow.md](docs/design/0013-information-flow.md)** (and `0001`–`0012` for historical evolution). The normative specification is **[spec/ogmr.md](spec/ogmr.md)** (Edition 11), with JSON Schemas in `spec/schemas/` and conformance vectors in `spec/vectors/`.

---

## Layout

| Path | What it is |
|---|---|
| `src/format/` | **Deliverable 1:** `ogmr/0.8` core — spec constants, types, 3-kind lexicon validator, flow-fragment macros, resolution (delivery/sensing/scopes), projection, WL canonicaliser + def deduplication, composition operators, and `codec/` (`descriptor`, `tensor`, `tokens`, `fusion`) |
| `src/performer/` | **Deliverable 2:** Dimension-agnostic `Performer<L>`, `Adapter<L>` port, `BindingPlan`, flux `Ledger`, and `checkAdapter` conformance checks |
| `lexicons/` | Optional companion root lexicons & cross-family bridges: `physical.ts` (`ogmr.physical`), `social.ts` (`ogmr.social`), `occult.ts` (`ogmr.occult` + `occult <-> social`, `occult <-> physical`) |
| `kits/` | Optional world helper kits decoupled from core: `spatial.ts` (`SpatialLocus`, cone/fan launch, `evolveSpatialLocus`), `physical-carriers.ts`, `physical-shapes.ts`, `reference.ts` |
| `harness/` | Reusable, design-decoupled scenario & exploratory verification framework (`DomainScenario`, `SpellVariant`, deterministic matrix runner, random Flow-DAG/Magic/codec/cancel/invariance fuzzer) |
| `worlds/` | 8 complete interactive worlds + `ideal`: 6 spatial (`rpg`, `rigid2d`, `sand`, `kinematic3d`, `rapier3d`, `voxel3d`) and **2 native 0D graph worlds (`social`, `occult`)** with presets, interactive world actions, and live metrics |
| `fixtures/` | Test lexicons (`demo.frostfire`, `demo.voxel`, `demo.mixture`), bridges, and stress magics (`firebolt`, `ward`, `phased`, `converge`, `frostNova`, `voxelBlast`, `frostVolley`, `rumorWave`, `bloodlineHex`, `threeWorldChain`) |
| `examples/` | 32 gallery use cases (spatial + 0013 shaped/DAG + 0D social + 0D occult), 28 deck wands (`wand/`, zero slot overflow on 8-node Flow DAGs), 7 composed magics (`composed.ts`), unified 77-variant catalogue (`variants.ts`), and a trained PCA+autoencoder codec (`learned/`) |
| `viz/` | Interactive HTTP viewer supporting all 8 spatial & 0D graph worlds: live budget slider, per-world presets, interactive world actions, click-to-cast/aim, before/after metrics, and `instances -> defs` Magic graph inspection |
| `spec/` | Normative Edition 11 specification (`ogmr.md`), JSON Schemas (`schemas/`), and generated conformance test vectors (`vectors/`) |
| `scripts/` | `vectors.ts` (regenerates `spec/vectors/`) and `explore.ts` (runs the automated exploratory & fuzz verification CLI) |
| `test/`, `bench/` | `node:test` suites (256+ tests), fusion/continuity benchmark, and 100k-instance linear-scale benchmark |

---

## Running

Requires **Node.js 24+** (native TypeScript stripping). The Rapier test world uses `@dimforge/rapier3d-compat` and schema tests use `ajv`; the core deliverables in `src/` have **zero runtime dependencies**.

```sh
npm install
npm run check    # strict tsc + all 256 tests (including vectors, schemas, 8 worlds, explore & viz API)
npm run explore  # full automated exploratory & fuzz verification across all 8 worlds × 77 variants
npm run viz      # interactive viewer: http://localhost:5178 (all-worlds overview: /overview)
npm run gallery  # run every gallery use case & wand across all 8 worlds
npm run fusion   # measure tensor-space blend continuity & survival
npm run scale    # benchmark projection, validation & canonicalisation up to 100,000 instances
npm run vectors  # regenerate spec/vectors/*.json from the reference implementation
npm run train    # train and evaluate the PCA + autoencoder learned codec
```
