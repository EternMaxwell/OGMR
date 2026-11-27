# OGMR

Stands for "Open Game Magic Representation"

A public open source format/representation of magic for dynamic game worlds usage.

OGMR ships exactly two things:

1. **The format.** This covers rules that constrain how each game declares its own magic concepts
   (lexicons), bounded spell trees composed into DAG-shaped magic, a canonicaliser, and total
   tensor/token codecs built for generative models.
2. **One target-independent `Performer`.** It runs any magic against any world through a small
   `Adapter` port.

A host game or simulation writes only an Adapter.

The core is concept-free: it fixes the grammar of concepts, not a dictionary of them. See
[docs/design/0001-foundations.md](docs/design/0001-foundations.md) for the design, the decisions
behind it and the measured Phase 1 results.

## Layout

| Path | What it is |
|---|---|
| `src/format/` | Deliverable 1: types, spec constants, lexicon rules, resolution, projection, canonicaliser, `codec/` |
| `src/performer/` | Deliverable 2: the Performer, the Adapter port, binding plans, ledger, adapter kit, conformance checks |
| `lexicons/physical.ts` | `ogmr.physical`, the first shared root lexicon (an optional companion, not core) |
| `worlds/` | Headless test worlds and their thin adapters: RPG grid, 2D rigid bodies, falling sand + heat, 3D kinematics, ideal |
| `fixtures/` | Test lexicons (`demo.frostfire` extends the root; `demo.voxel` plus a bridge) and stress magics |
| `test/`, `bench/` | `node:test` suites and the blend-continuity benchmark |

## Running

Requires Node.js 24 or later, which runs TypeScript directly.

```sh
npm install
npm run check   # tsc (strict) + all tests
npm run bench   # continuity, adapter-size and throughput report
```
