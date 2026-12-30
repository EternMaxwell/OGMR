# OGMR — Open Graph Measure Runtime (v1.0.0)

OGMR is a domain-agnostic runtime for conserved scalar measures flowing across directed graphs into an external host world. Core makes no built-in spatial, physics, or domain assumptions: host worlds interpret Concepts, supply and consume Measures, and own opaque Locus payloads. The acronym originally stood for *Open Game Magic Representation* before the design generalized into the domain-agnostic *Open Graph Measure Runtime*.

## Overview

- **Conserved Measure Kernel**: Continuous-to-discrete transport and boundary semantics for conserved scalar measures, leaving spatial, physical, and domain rules to the host world.
- **Modular Authoring & JSON Interchange**: Composable lexicons and reusable nested graphs with Draft 2020-12 JSON schemas (`spec/schemas/`) and cross-language conformance vectors (`spec/vectors/`).
- **Abstract Interface & C11 ABI**: Language-agnostic object and callback interface ([spec/interface.md](spec/interface.md)) projected onto a 64-bit C11 ABI ([spec/c-api.md](spec/c-api.md)), implemented in C++23 with custom allocator routing and a standalone zero-dependency Node-API TypeScript binding ([bindings/node/](bindings/node/)).
- **Formal Model & Verification**: Pairs a Lean 4 formal model and generated bilingual specifications with C11 compile-time ABI checks and native/binding conformance suites (see [spec/verification.md](spec/verification.md)).
- **Blueprint Studio & Multi-World Examples**: Self-contained TypeScript showcase under [examples/ts/](examples/ts/) featuring an interactive browser workbench ([examples/ts/viz/](examples/ts/viz/)) and multi-world preset catalog ([examples/ts/presets/](examples/ts/presets/)) across 2D, 3D, voxel, and non-spatial host worlds ([examples/ts/worlds/](examples/ts/worlds/)).

## Specification

Start from the specification index in English ([spec/README.md](spec/README.md)) or Simplified Chinese ([spec/README.zh-CN.md](spec/README.zh-CN.md)). Normative documents are generated from `formal/` in bilingual pairs:

| Layer | Document | Scope |
|---|---|---|
| Tier 0 | [spec/theory.md](spec/theory.md) | Continuous measure-flow algebra, Skorokhod reflection, LIF dynamics, and discretization bounds |
| Tier 1 | [spec/runtime.md](spec/runtime.md) | Flow graphs, Core IR, boundary channels, and four-stage stepping |
| Tier 2 | [spec/interface.md](spec/interface.md) | Language-agnostic API, modular authoring, JSON interchange, and callback permissions |
| Tier 3 | [spec/c-api.md](spec/c-api.md) | C11 header (`ogmr.h`) and 64-bit standard-layout ABI |
| Appendix | [spec/verification.md](spec/verification.md) | Lean 4 proof index, verification summary, and TCB inventory |

## Repository Layout

| Path | Description |
|---|---|
| [`spec/`](spec/) | Four-tier bilingual specification, Draft 2020-12 JSON schemas (`spec/schemas/`), and conformance vectors (`spec/vectors/`) |
| [`formal/`](formal/) | Lean 4 formalization, executable reference oracle (`ogmr_verify`), and spec/header generator (`ogmr_spec_gen`) |
| [`native/`](native/) | C++23 runtime (`src/`), generated C11 header (`include/ogmr/ogmr.h`), vendored cold-path `yyjson`, and GTest / C11 ABI / Lean differential test suites |
| [`bindings/node/`](bindings/node/) | Standalone zero-dependency C++23 Node-API addon and TypeScript wrapper (`package.json`, `src/index.ts`, `test/binding.test.ts`) |
| [`examples/ts/`](examples/ts/) | Self-contained TypeScript showcase project: world-authoring helpers (`kits/`), 8 host worlds (`worlds/`), multi-world preset catalog, Noita wand compiler & behavioral audit (`presets/`), and Blueprint Studio (`viz/`) |

## Prerequisites

- **Native runtime (`native/`)**: CMake `>= 3.20` and a C11/C++23 compiler (any CMake generator, e.g. Ninja, Make, or Visual Studio).
- **Node-API binding (`bindings/node/`)**: Node.js `>= 24` (zero npm dependencies required to run the standalone binding test suite).
- **TypeScript examples, audits & Studio (`examples/ts/`)**: Node.js `>= 24` and `npm --prefix examples/ts install`.
- **Formal suite (`formal/`)**: Lean 4 toolchain matching `formal/lean-toolchain` (`leanprover/lean4:v4.36.0`).

## Build, Test & Verify

### Native C++23 Runtime (`native/`)

```sh
# Configure, build, and test (pass -G <generator> and any build directory you prefer)
cmake -S native -B native/build -DCMAKE_BUILD_TYPE=Release
cmake --build native/build --config Release
ctest --test-dir native/build -C Release --output-on-failure
```

Available CMake options in `native/CMakeLists.txt`:

- `-DOGMR_BUILD_SHARED=ON` — build `ogmr` as a shared library (`.dll` / `.so` / `.dylib`) instead of a static archive
- `-DOGMR_BUILD_TESTS=OFF` — skip building the GTest conformance suites
- `-DOGMR_CHECK_SPECGEN_FRESHNESS=ON` — verify generated specs, `ogmr.h`, and `ogmr_abi_check.c` against Lean 4
- `-DOGMR_STRICT_RELEASE_GATES=ON` — enable warnings-as-errors, freshness checks, and mandatory Lean oracle differential tests

### Node-API Binding, TypeScript Examples & Blueprint Studio

```sh
# Build the native Node-API addon and run standalone zero-dependency binding tests
# (set OGMR_NODE_ADDON to point to a custom build directory outside bindings/node/build)
cmake -S bindings/node -B bindings/node/build -DCMAKE_BUILD_TYPE=Release
cmake --build bindings/node/build --config Release
npm --prefix bindings/node test

# Install TypeScript showcase dependencies, run strict typecheck, and execute binding + Studio + 4-tier behavioral audits
npm --prefix examples/ts install
npm --prefix examples/ts run typecheck
npm --prefix examples/ts test

# Launch the interactive Blueprint Studio at http://localhost:5178 (and /overview)
npm --prefix examples/ts run viz
```

### Formal Verification & Spec Generation

Run from `formal/`:

```sh
# Build Lean 4 proofs, verify generated specs/ogmr.h/ogmr_abi_check.c freshness, and run oracle verification
lake build
lake exe ogmr_spec_gen --check
lake exe ogmr_verify
```
