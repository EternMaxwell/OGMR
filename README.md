# OGMR

Stands for "Open Game Magic Representation"

A public open source format/representation of magic for dynamic game worlds usage.

OGMR ships exactly two things:

1. **The format** (`ogmr/0.4`). It covers:
   - the rules that constrain how each game declares its own magic concepts and macros (lexicons);
   - bounded spell trees, composed into DAG-shaped magic;
   - a canonicaliser;
   - total tensor and token codecs built for generative models.
2. **One target-independent `Performer`.** It runs any magic against any world through a small
   `Adapter` port.

A host game or simulation writes only an Adapter.

The core is concept-free: it fixes the grammar of concepts, not a dictionary of them.

Design records:

- [docs/design/0001-foundations.md](docs/design/0001-foundations.md): the core design, the decisions
  behind it and the Phase 1 results.
- [docs/design/0002-phase-2.md](docs/design/0002-phase-2.md): continuous event edges, macros,
  modifier emulation and a world built on a real physics engine.
- [docs/design/0003-phase-3.md](docs/design/0003-phase-3.md): concept tokens that transfer across
  lexicons, and the normative specification.
- [docs/design/0004-phase-4.md](docs/design/0004-phase-4.md): carriers that bounce, pierce, steer
  and fly natively in the world; a Noita coverage study; a voxel world; a trained codec model.
- [docs/design/0005-visual-validation.md](docs/design/0005-visual-validation.md): a viewer that
  shows every example in every world, what watching them found and fixed, and format 0.4 (`fan`,
  `sweep`).

The normative specification is [spec/ogmr.md](spec/ogmr.md), with JSON Schemas in `spec/schemas/`
and conformance test vectors in `spec/vectors/`.

## Layout

| Path | What it is |
|---|---|
| `src/format/` | Deliverable 1: types, spec constants, lexicon rules, macros, resolution, projection, canonicaliser, `codec/` |
| `src/performer/` | Deliverable 2: the Performer, the Adapter port, binding plans, ledger, adapter kit, conformance checks |
| `lexicons/physical.ts` | `ogmr.physical`, the first shared root lexicon (an optional companion, not core) |
| `worlds/` | Headless test worlds and their thin adapters: RPG grid, 2D rigid bodies, falling sand + heat, 3D kinematics, Rapier 3D (a real third-party engine, with native carriers), voxel sandbox, ideal |
| `fixtures/` | Test lexicons and stress magics. `demo.frostfire` extends the root and declares macros; `demo.voxel` comes with bridges in both directions. |
| `examples/` | A deck-wand compiler with 28 wands (`wand/`), a gallery of 16 use cases, and a trained codec model (`learned/`) |
| `studies/noita/` | How much of Noita's spell system OGMR can express: all 422 spells classified |
| `viz/` | The viewer: records runs (world state plus `run.view()`) and replays them in a browser page |
| `spec/` | The normative specification, JSON Schemas and test vectors |
| `scripts/vectors.ts` | Regenerates `spec/vectors/` from the reference implementation |
| `test/`, `bench/` | `node:test` suites and the continuity benchmark |

## Running

Requires Node.js 24 or later, which runs TypeScript directly. The Rapier test world needs the
`@dimforge/rapier3d-compat` dev dependency and the schema tests use `ajv`; the deliverables themselves
have no runtime dependencies.

```sh
npm install
npm run check   # tsc (strict) + all tests
npm run bench   # continuity, event-edge, adapter-size and throughput report
npm run vectors  # regenerate spec/vectors (the tests check they match the code)
npm run coverage # the Noita coverage tables
npm run gallery  # how each world realised each use case and wand
npm run viz      # the viewer: http://localhost:5178 (overview of every example: /overview)
npm run train    # train and measure the learned codec (about 15 s)
```
