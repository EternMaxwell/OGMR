# @ogmr/node

Zero-runtime-dependency Node-API v8 binding for OGMR 1.1.0 with compiled ESM output, TypeScript declarations, and deterministic platform staging under `prebuilds/<platform-tag>/`.

- **Node.js**: `>= 24` (ABI-stable Node-API v8)
- **Module format**: ESM (`dist/index.js`) with TypeScript declarations (`dist/index.d.ts`)
- **Runtime dependencies**: none

## Quick Usage (Installed Package)

```ts
import {
  AdapterBuilder,
  Context,
  Execution,
  ExecutionState,
  ExitKind,
  GraphBuilder,
  LexiconBuilder,
  VERSION,
} from "@ogmr/node";

console.log(`OGMR ${VERSION.major}.${VERSION.minor}.${VERSION.patch}`);

using ctx = new Context();
using lb = new LexiconBuilder(ctx);
const mana = lb.addMeasure("mana");
const bolt = lb.addConcept({ name: "bolt", allowedMeasures: [mana] });
using lex = lb.build();

using gb = new GraphBuilder(lex);
const nIn = gb.addNode({ measureId: mana });
const nOut = gb.addNode({ measureId: mana, conceptId: bolt });
gb.addChannel({ fromNodeId: nIn, toNodeId: nOut, exitKind: ExitKind.NONE, weight: 1.0 });
using graph = gb.build();

using ab = new AdapterBuilder(ctx);
ab.setInChannelOpen(() => {})
  .setInChannelStep((_world, _info, stepCtx) => {
    stepCtx.supply(10.0);
    stepCtx.close();
  })
  .setInChannelClose(() => {})
  .setOutChannelOpen(() => {})
  .setOutChannelPulse((_world, info, outCtx) => outCtx?.consume(info.budget))
  .setOutChannelStream((_world, info, outCtx) => outCtx?.consume(info.budget))
  .setOutChannelClose(() => {});
using adapter = ab.build();

using exec = new Execution(graph, adapter);
while (exec.getState() === ExecutionState.ACTIVE) {
  exec.step(1.0);
}
```

## Adapter Specialization and Static Pre-Flight Validation

In addition to global fallback callbacks, `AdapterBuilder<W>` supports specialized dispatch keyed by `(locusTag, measureId, conceptId)`, configurable fallback strictness, locus classification, per-locus merge overrides, and read-only pre-flight graph validation:

- **`setStrictFlags(flags)`**: 5-bit `AdapterStrictFlags` mask (`NONE`, `IN`, `OUT_CONCEPT`, `OUT_CONCEPT_EXACT`, `OUT_NONE`, `LOCUS_TOTAL`, plus `DEFAULT = IN | OUT_CONCEPT` and `ALL = 31`).
- **`setUnhandledLocusPolicy(policy)`**: `UnhandledLocusPolicy.REST` (default; emit `DiagnosticCode.UNHANDLED_LOCUS` and route to `REST`) or `UnhandledLocusPolicy.OUT_NONE` (emit `DiagnosticCode.UNHANDLED_LOCUS` and dissipate directly to `OUT(NONE)`).
- **`setClassifyLocus(fn | null)`**: stateless `(world, locus) => LocusTag` classifier returning a 32-bit unsigned tag (`0` = `LOCUS_TAG_ANY`). Channels classify `inLocus` once at open and pin their resolved handler for their full lifetime.
- **`setInHandler(locusTag, measureId, handler | null)`**: registers `{ open?, step, close? }` for `measureId != 0`. Precedence: `(L, m)` > `(0, m)` > global `IN` (when `IN` strict bit is unset).
- **`setOutHandler(locusTag, measureId, conceptId, handler | null)`**: unified handler registration for both `OUT(concept)` (`conceptId != 0`, requires all four of `open`, `pulse`, `stream`, `close`) and `OUT(NONE)` (`conceptId === 0`, requires `pulse` and `stream` with `open`/`close` omitted or `null`; `(L !== 0, 0, 0)` is rejected).
- **`setMergeLociForLocus(locusTag, fn | null)`**: registers a per-locus `mergeLoci` override for `locusTag !== 0`, invoked when `classifyLocus` is set and all merge entries classify to the same non-zero tag.
- **`adapter.validateGraph(graph)`**: pure read-only pre-flight check running the same static coverage check as `new Execution(graph, adapter)`. Returns `null` when covered, returns a structured `ValidationError` (`EMPTY_GRAPH`, `UNHANDLED_IN_MEASURE`, `UNHANDLED_OUT_CONCEPT`, or `UNHANDLED_OUT_NONE`) on static failure, and throws `OgmrError` (`Status.INVALID_ARGUMENT`) on cross-`Context` or released handles.

## Building and Staging from Source

From the repository root, configure, build, and stage the native addon into `bindings/node/prebuilds/<platform-tag>/` via `cmake --install`:

```bash
cmake -S bindings/node -B bindings/node/build -DCMAKE_BUILD_TYPE=Release
cmake --build bindings/node/build --config Release
cmake --install bindings/node/build --config Release --prefix bindings/node
```

`cmake --install` stages only the `.node` addon (and its companion `ogmr` shared library when dynamically linked) into `bindings/node/prebuilds/<platform-tag>/`, leaving out object files, import libraries, and CMake metadata.

Then install dev dependencies, compile TypeScript to `dist/`, typecheck, and run the test suites:

```bash
npm --prefix bindings/node install
npm --prefix bindings/node run build
npm --prefix bindings/node run typecheck
npm --prefix bindings/node test
npm --prefix bindings/node run test:package
```

## CMake Provider Modes and Linkage Options

| CMake Option | Default | Description |
| --- | --- | --- |
| `OGMR_NODE_PROVIDER` | `AUTO` | `AUTO`, `SOURCE`, `PACKAGE`, or `EXISTING`. Explicit modes never silently fall back. |
| `OGMR_NATIVE_SOURCE_DIR` | *(empty)* | Path to OGMR `native/` source tree (defaults to `../../native` in `SOURCE`/`AUTO`). |
| `OGMR_NODE_LINKAGE` | `AUTO` | `AUTO`, `STATIC`, or `SHARED`. In `SOURCE` mode, `AUTO` builds `SHARED`. |
| `OGMR_NODE_WARNINGS_AS_ERRORS` | `OFF` | Enables `/WX` (MSVC) or `-Werror` (GCC/Clang) on `ogmr_node`. |
| `OGMR_NODE_PLATFORM_TAG` | *(auto)* | Staging tag under `prebuilds/<tag>` (for example `win32-x64`, `darwin-arm64`, `linux-x64-gnu`, `linux-x64-musl`). |

### Provider Modes

- **`AUTO`**: uses an already-defined `OGMR::ogmr`/`ogmr` target if present (`EXISTING`), then `OGMR_NATIVE_SOURCE_DIR` if set (`SOURCE`), then `find_package(OGMR 1.1 CONFIG QUIET)` if `OGMR_DIR` or `CMAKE_PREFIX_PATH` is set (`PACKAGE`), then `../../native` if present (`SOURCE`), and finally `find_package(OGMR 1.1 CONFIG REQUIRED)` (`PACKAGE`).
- **`SOURCE`**: builds the native library from source via `add_subdirectory(... EXCLUDE_FROM_ALL)` without modifying parent cache variables.
- **`PACKAGE`**: links against a pre-installed OGMR native SDK via `find_package(OGMR 1.1 CONFIG REQUIRED)`.
- **`EXISTING`**: links against an `OGMR::ogmr` (or `ogmr`) target already created by an enclosing CMake project.

### Building Against an Installed Native SDK (`PACKAGE` Mode)

```bash
cmake -S bindings/node -B bindings/node/build-pkg \
  -DOGMR_NODE_PROVIDER=PACKAGE \
  -DCMAKE_PREFIX_PATH=/path/to/ogmr-sdk \
  -DCMAKE_BUILD_TYPE=Release
cmake --build bindings/node/build-pkg --config Release
cmake --install bindings/node/build-pkg --config Release --prefix bindings/node
```

### Static vs. Shared Linkage

- **Shared (`-DOGMR_NODE_LINKAGE=SHARED`, default in `SOURCE` mode)**: stages `ogmr_node.node` next to the exact runtime OGMR shared library (`ogmr.dll` / `libogmr.dll` on Windows, `libogmr.so.1` on Linux, or `libogmr.1.dylib` on macOS). On Unix, `cmake --install` stages the SONAME library as a regular file (never a symlink) with no duplicate full-version copy so it packs cleanly into npm tarballs.
- **Static (`-DOGMR_NODE_LINKAGE=STATIC`)**: links `ogmr` statically into a single self-contained `ogmr_node.node` binary with no companion shared library.

Before cleaning and replacing `prebuilds/<platform-tag>/`, `cmake --install` validates the requested install configuration, `CMAKE_INSTALL_MODE=COPY`, and built artifact existence on disk; it then removes prior `ogmr_node.node`, `ogmr.dll`, `libogmr.dll`, `libogmr.so*`, and `libogmr*.dylib` files before staging the current build, so switching between `SHARED` and `STATIC` requires no manual cleanup.

## npm Scripts

| Script | Command | Purpose |
| --- | --- | --- |
| `npm run build` | `tsc -p tsconfig.build.json` | Emits compiled ESM (`dist/*.js`) and declarations (`dist/*.d.ts`). |
| `npm run typecheck` | `tsc -p tsconfig.json` | Strict typecheck across `src/` and `test/` (run after `npm run build`). |
| `npm test` | `node --expose-gc --test test/binding.test.ts` | Full binding, GC, lifecycle, and spec vector conformance suite against `@ogmr/node`. |
| `npm run test:package` | `node --test test/package.test.ts` | Packs a real tarball with `npm pack`, audits allowlisted files, installs into a temp `node_modules/`, runs a detached runtime check, verifies loader error paths, and compiles a detached TypeScript consumer against `dist/index.d.ts`. |

## Loader Resolution and Environment Variables

The loader resolves the native addon in a fixed order and never probes arbitrary build directories:

1. **`OGMR_NODE_ADDON`**: exact path to an `ogmr_node.node` file. Passing a directory, a missing path, or a non-`.node` file throws immediately without falling back.
2. **`OGMR_NODE_MANIFEST`**: path to a CMake-generated `ogmr-node-<Config>.json` manifest (`{"addon":"...","platform":"...","config":"..."}`). Invalid JSON, missing files, or invalid addon paths throw immediately without falling back. On Windows shared builds, `ogmr.dll` is co-located beside `ogmr_node.node` in the build output directory across all providers (`SOURCE`, `PACKAGE`, and `EXISTING`), so loading directly via `OGMR_NODE_MANIFEST` works without staging first.
3. **Staged prebuild**: `<package-root>/prebuilds/<platform-tag>/ogmr_node.node`.

Additional environment variables:

- **`OGMR_NODE_PLATFORM_TAG`**: overrides the auto-detected platform tag used for `prebuilds/<platform-tag>/`.
- **`OGMR_NODE_DEBUG=1`**: logs the resolved addon path, resolution source, and platform tag to `stderr`.
- **`OGMR_VECTORS_DIR`**: overrides the directory containing `lexicon.json` and `graph.json` when running `npm test` outside a standard repo checkout.
- **`OGMR_SPEC_DIR`**: alternative override pointing to the `spec/` directory containing `vectors/` (used if `OGMR_VECTORS_DIR` is unset).

## Platform Runtime Notes

- **Windows**: `ogmr_node.node` is built as a CMake `MODULE` library. MSVC may still emit `.lib` and `.exp` linker sidecars in the build directory for the exported `napi_register_module_v1` entry point, while `cmake --install` stages only `ogmr_node.node` (plus `ogmr.dll` for shared builds) into `prebuilds/<platform-tag>/`. Windows shared builds co-locate `ogmr.dll` beside `ogmr_node.node` in the build directory across all providers (`SOURCE`, `PACKAGE`, and `EXISTING`). Running shared builds on Windows also requires the Microsoft Visual C++ Redistributable matching the compiler toolset used to build the binaries.
- **Linux**: `ogmr_node.node` sets `BUILD_RPATH` and `INSTALL_RPATH` to `$ORIGIN` (`BUILD_RPATH_USE_ORIGIN=ON`). For shared builds, `cmake --install` stages the SONAME library (for example `libogmr.so.1`) as a regular file next to `ogmr_node.node` so it survives `npm pack` and loads without `LD_LIBRARY_PATH`. Libc is detected automatically (`linux-<arch>-gnu` vs `linux-<arch>-musl`).
- **macOS**: `ogmr_node.node` links with `-undefined dynamic_lookup` and sets `BUILD_RPATH` and `INSTALL_RPATH` to `@loader_path`. For shared builds, `cmake --install` stages the SONAME dylib (for example `libogmr.1.dylib`) as a regular file next to `ogmr_node.node`.

## Troubleshooting

| Symptom | Likely Cause | Fix |
| --- | --- | --- |
| `Could not locate staged @ogmr/node native addon` | Native addon has not been staged into `prebuilds/<platform-tag>/`. | Run `cmake --install bindings/node/build --config Release --prefix bindings/node`, or set `OGMR_NODE_ADDON` / `OGMR_NODE_MANIFEST`. |
| `Invalid OGMR_NODE_ADDON: expected an exact .node binary file path` | `OGMR_NODE_ADDON` points to a build folder or non-`.node` file. | Pass the full path to `ogmr_node.node`, or unset `OGMR_NODE_ADDON` to use `prebuilds/`. |
| `ERR_DLOPEN_FAILED` / missing module on Windows | Missing `ogmr.dll` next to `ogmr_node.node`, or missing VC++ Redistributable, or architecture mismatch. | Re-stage with `cmake --install`, verify both files are in `prebuilds/win32-<arch>/`, or build with `-DOGMR_NODE_LINKAGE=STATIC`. |
| `cannot open shared object file: libogmr.so.1` on Linux | Shared `libogmr` SONAME file was not staged alongside `ogmr_node.node`. | Re-stage with `cmake --install`, or verify `readelf -d ogmr_node.node` shows `RUNPATH=$ORIGIN`. |
| `Cannot find module '@ogmr/node'` during `npm run typecheck` or `npm test` | `dist/` has not been compiled yet. | Run `npm --prefix bindings/node run build` first. |
| `Could not locate OGMR spec/vectors directory` during `npm test` | Running tests outside a full repository checkout. | Set `OGMR_VECTORS_DIR=/path/to/spec/vectors` or `OGMR_SPEC_DIR=/path/to/spec`. |
