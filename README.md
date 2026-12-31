# OGMR — Open Graph Measure Runtime (v1.0.0)

OGMR is a domain-agnostic runtime for conserved scalar measures flowing across directed graphs into an external host world. Core makes no built-in spatial, physics, or domain assumptions: host worlds interpret Concepts, supply and consume Measures, and own opaque Locus payloads. The acronym originally stood for *Open Game Magic Representation* before the design generalized into the domain-agnostic *Open Graph Measure Runtime*.

## Overview

- **Conserved Measure Kernel**: Continuous-to-discrete transport and boundary semantics for conserved scalar measures, leaving spatial, physical, and domain rules to the host world.
- **Modular Authoring & JSON Interchange**: Composable lexicons and reusable nested graphs with Draft 2020-12 JSON schemas ([`spec/schemas/`](spec/schemas/)) and cross-language conformance vectors ([`spec/vectors/`](spec/vectors/)).
- **Abstract Interface & C11 ABI**: Language-agnostic object and callback interface ([`spec/interface.md`](spec/interface.md)) projected onto a 64-bit C11 ABI (89 exported functions, 33 structs, 11 enums, 15 callback typedefs; [`spec/c-api.md`](spec/c-api.md)), implemented in C++23 with custom allocator routing and a Node-API v8 TypeScript package (`@ogmr/node`, [`bindings/node/`](bindings/node/)) with zero runtime npm dependencies.
- **Adapter Specialization**: Stateless `Adapter` dispatch combines optional global fallbacks with specialized `(locusTag, measureId, conceptId)` handlers, configurable `OgmrAdapterStrictFlags`, optional `classifyLocus`, `UnhandledLocusPolicy`, and read-only pre-flight graph validation via `ogmrAdapterValidateGraph`.
- **Formal Model & Verification**: Pairs a Lean 4 formal model and generated bilingual specifications with C11 compile-time ABI checks and native/binding conformance suites (see [`spec/verification.md`](spec/verification.md)).
- **Blueprint Studio & Multi-World Examples**: TypeScript showcase under [`examples/ts/`](examples/ts/) featuring an interactive browser workbench ([`examples/ts/viz/`](examples/ts/viz/)) and multi-world preset catalog ([`examples/ts/presets/`](examples/ts/presets/)) across 2D, 3D, voxel, and non-spatial host worlds ([`examples/ts/worlds/`](examples/ts/worlds/)).

## Specification

Start from the specification index in English ([`spec/README.md`](spec/README.md)) or Simplified Chinese ([`spec/README.zh-CN.md`](spec/README.zh-CN.md)). Normative documents are generated from `formal/` in bilingual pairs:

| Layer | Document | Scope |
| --- | --- | --- |
| Tier 0 | [`spec/theory.md`](spec/theory.md) | Continuous measure-flow algebra, Skorokhod reflection, LIF dynamics, and discretization bounds |
| Tier 1 | [`spec/runtime.md`](spec/runtime.md) | Flow graphs, Core IR, boundary channels, and four-stage stepping |
| Tier 2 | [`spec/interface.md`](spec/interface.md) | Language-agnostic API, adapter specialization, modular authoring, JSON interchange, and callback permissions |
| Tier 3 | [`spec/c-api.md`](spec/c-api.md) | C11 header (`ogmr.h`) and 64-bit standard-layout ABI (89 functions, 33 structs, 11 enums, 15 callbacks) |
| Appendix | [`spec/verification.md`](spec/verification.md) | Lean 4 proof index, verification summary, and TCB inventory |

## Repository Layout

| Path | Guide | Description |
| --- | --- | --- |
| [`spec/`](spec/) | [`spec/README.md`](spec/README.md) | Four-tier bilingual specification, Draft 2020-12 JSON schemas (`spec/schemas/`), and conformance vectors (`spec/vectors/`) |
| [`formal/`](formal/) | [`formal/README.md`](formal/README.md) | Lean 4 formalization (`OGMR`), executable differential reference oracle (`ogmr_verify`), and spec/header generator (`ogmr_spec_gen`) |
| [`native/`](native/) | [`native/README.md`](native/README.md) | C++23 runtime (`src/`), generated C11 header (`include/ogmr/ogmr.h`), vendored `yyjson`, installable CMake SDK (`OGMR::ogmr`), and optional ABI / GTest / oracle suites |
| [`bindings/node/`](bindings/node/) | [`bindings/node/README.md`](bindings/node/README.md) | `@ogmr/node` Node-API v8 C++23 addon and compiled ESM/TypeScript package (`dist/index.js`, `dist/index.d.ts`) with zero runtime npm dependencies |
| [`examples/ts/`](examples/ts/) | [`examples/ts/README.md`](examples/ts/README.md) | TypeScript showcase (`kits/`, 8 host worlds in `worlds/`, multi-world `presets/`, schema/behavior audits, and Blueprint Studio in `viz/`) consuming `@ogmr/node` |

## Subprojects & Integration Contracts

| Goal | Subproject README | Toolchain & Contract Boundary |
| --- | --- | --- |
| Formal model, spec generation & differential oracle | [`formal/README.md`](formal/README.md) | Lean 4 ([`formal/lean-toolchain`](formal/lean-toolchain)), `lake` (`ogmr_spec_gen`, `ogmr_verify`, `lake query ogmr_verify`) |
| Native C11/C++23 runtime & CMake SDK | [`native/README.md`](native/README.md) | CMake `>= 3.20`, 64-bit C11/C++23 compiler (`OGMR::ogmr`, `cmake --install`, `find_package(OGMR 1.0 CONFIG REQUIRED)`) |
| Node-API TypeScript package (`@ogmr/node`) | [`bindings/node/README.md`](bindings/node/README.md) | Node.js `>= 24`, CMake `>= 3.20` + C++23 compiler (`MODULE` addon staged to `prebuilds/<platform-tag>/`, compiled ESM `dist/` + `.d.ts`, zero runtime npm dependencies) |
| Multi-world examples & Blueprint Studio | [`examples/ts/README.md`](examples/ts/README.md) | Node.js `>= 24`, `@ogmr/node` + `npm ci` (`audit:schemas`, `audit:studio`, `audit:examples`, `viz`) |

### Integration Contracts

- **No root orchestration script or CMake presets**: Each subproject builds independently with its own native toolchain, any CMake generator, and any build directory.
- **How `@ogmr/node` loads native binaries**: `bindings/node` resolves Node-API v8 symbols dynamically from the host `node` process (`native/napi_min.h`, without `node-gyp` or `node.lib`). Running `cmake --install` stages `ogmr_node.node` into `prebuilds/<platform-tag>/`, alongside the companion shared runtime (`ogmr.dll`, `libogmr.so` / `libogmr.so.1`, or `libogmr.dylib` / `libogmr.1.dylib`) in shared builds. At runtime, the loader resolves addons in fixed order without probing build folders: `OGMR_NODE_ADDON` (exact `.node` file) → `OGMR_NODE_MANIFEST` (`ogmr-node-<Config>.json`) → `prebuilds/<platform-tag>/ogmr_node.node`. In shared builds, the OS loader resolves the co-located runtime library via `LOAD_WITH_ALTERED_SEARCH_PATH` on Windows, `$ORIGIN` RPATH on Linux, and `@loader_path` RPATH on macOS. Pass `-DOGMR_NODE_LINKAGE=STATIC` to embed `ogmr` into a single `.node` binary.
- **How `examples/ts` consumes `@ogmr/node`**: `examples/ts` consumes `"@ogmr/node"` through `package.json` (`"file:../../bindings/node"` in-repo, or a packed `.tgz` tarball outside the repo) using compiled `dist/index.js` and `dist/index.d.ts`, never importing raw sibling `.ts` sources.
- **How `formal/` (`ogmr_spec_gen`, `ogmr_verify`) and `native/` connect**: `ogmr_verify` is self-contained, running verified scenario checks by default or the `ogmr-oracle/1` stdin/stdout batch oracle under `--eval`. `native/` discovers it via `lake query ogmr_verify`, `-DOGMR_VERIFY_EXE`, or the `OGMR_VERIFY_EXE` runtime variable. `ogmr_spec_gen` defaults symmetrically from `--formal-dir`, overridable via `--spec-dir`, `--native-dir`, `--output-root`, `--ogmr-h`, `--abi-c-out`, and environment variables (`OGMR_FORMAL_DIR`, `OGMR_SPEC_DIR`, `OGMR_NATIVE_DIR`, `OGMR_HEADER_OUT`, `OGMR_ABI_CHECK_OUT`). In `native/`, `OGMR_BUILD_TESTS` defaults to `OFF` so a bare `cmake -S native -B <dir>` builds the static library offline with zero external dependencies, while tests, spec freshness, oracle mode, and export checks are configured independently.

## Quick Start

All CMake commands below pass `-DCMAKE_BUILD_TYPE=Release` together with `--config Release` / `-C Release`, so they work identically with single-config (Ninja, Makefiles) and multi-config (Visual Studio, Ninja Multi-Config) generators. Run from the repository root unless noted otherwise.

### Native C11/C++23 Runtime (`native/`)

```sh
# Default offline static library (zero external dependencies)
cmake -S native -B native/build -DCMAKE_BUILD_TYPE=Release
cmake --build native/build --config Release

# Build and run the C11 ABI, header, and GoogleTest conformance suites
cmake -S native -B native/build-test -DCMAKE_BUILD_TYPE=Release -DOGMR_BUILD_TESTS=ON
cmake --build native/build-test --config Release
ctest --test-dir native/build-test -C Release --output-on-failure
```

See [`native/README.md`](native/README.md) for shared builds, `cmake --install` SDK packaging, consumer examples, AddressSanitizer, offline GoogleTest, and strict Lean oracle checks.

### Node-API Package (`bindings/node/`, `@ogmr/node`)

```sh
# Build and stage the native addon into bindings/node/prebuilds/<platform-tag>/
cmake -S bindings/node -B bindings/node/build -DCMAKE_BUILD_TYPE=Release
cmake --build bindings/node/build --config Release
cmake --install bindings/node/build --config Release --prefix bindings/node

# Install dev dependencies, compile dist/, typecheck, and run binding + package tests
npm --prefix bindings/node ci
npm --prefix bindings/node run build
npm --prefix bindings/node run typecheck
npm --prefix bindings/node test
npm --prefix bindings/node run test:package
```

See [`bindings/node/README.md`](bindings/node/README.md) for `PACKAGE`/`EXISTING` providers, static linkage (`-DOGMR_NODE_LINKAGE=STATIC`), loader environment variables, and platform runtime notes.

### TypeScript Examples & Blueprint Studio (`examples/ts/`)

Stage and build `bindings/node` first (`cmake --install ... --prefix bindings/node` and `npm --prefix bindings/node run build`), then:

```sh
npm --prefix examples/ts ci
npm --prefix examples/ts run typecheck
npm --prefix examples/ts test

# Launch the interactive Blueprint Studio at http://127.0.0.1:5178/ (and /overview)
npm --prefix examples/ts run viz
```

See [`examples/ts/README.md`](examples/ts/README.md) for individual audit commands (`audit:schemas`, `audit:studio`, `audit:examples`), Studio host/port settings, and spec fixture overrides.

### Formal Model, Spec Compiler & Oracle (`formal/`)

Run from `formal/` using the Lean 4 toolchain in [`formal/lean-toolchain`](formal/lean-toolchain):

```sh
cd formal
lake build
lake exe ogmr_spec_gen --check
lake exe ogmr_verify
```

See [`formal/README.md`](formal/README.md) for `--eval` oracle framing (`ogmr-oracle/1`), `ogmr_spec_gen` path and staging flags, artifact ownership, and `leanchecker` replay.
