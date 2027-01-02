# OGMR TypeScript Examples & Blueprint Studio

Multi-world OGMR examples, reusable kits, layered lexicons, strict specialized world adapters, schema/specialization/behavior audits, and the interactive Blueprint Studio.

All shell commands below run from the **repository root** (omit `--prefix examples/ts` if your working directory is already `examples/ts/`).

## Prerequisites

- **Node.js `>= 24`** (uses native TypeScript stripping and ESM `nodenext` resolution).
- **`@ogmr/node` staged and built first**: `examples/ts/package.json` consumes `@ogmr/node` as a normal dependency (`"file:../../bindings/node"` in-repo, or a packaged `.tgz` tarball outside this repository). Stage the native addon into `bindings/node/prebuilds/<platform-tag>/` and compile `bindings/node/dist/` before installing this package:

```bash
cmake -S bindings/node -B bindings/node/build -DCMAKE_BUILD_TYPE=Release
cmake --build bindings/node/build --config Release
cmake --install bindings/node/build --config Release --prefix bindings/node

npm --prefix bindings/node ci
npm --prefix bindings/node run build
```

See [`bindings/node/README.md`](../../bindings/node/README.md) for CMake provider modes (`SOURCE`/`PACKAGE`/`EXISTING`), static linkage, and platform staging details.

- **Rapier3D WASM runtime**: `@dimforge/rapier3d-compat` is declared in runtime `dependencies` because the `rapier3d` spatial world loads its WASM physics module at runtime.

## Install

```bash
npm --prefix examples/ts ci
```

## Scripts

| Command | Description |
| --- | --- |
| `npm --prefix examples/ts run typecheck` | Strict TypeScript check (`tsc -p .`) resolving `@ogmr/node` via `node_modules/@ogmr/node`. |
| `npm --prefix examples/ts run audit:schemas` | Strict JSON Schema Draft 2020-12 audit registering all 3 OGMR schemas (`lexicon`, `graph`, `vectors`) and validating all 76 conformance vectors plus negative probes. |
| `npm --prefix examples/ts run audit:specialization` | Live-world adapter specialization audit (`AdapterStrictFlags`, `Adapter.validateGraph`, `setClassifyLocus`, `setInHandler`/`setOutHandler`, `setMergeLociForLocus`, and `UnhandledLocusPolicy` conservation). |
| `npm --prefix examples/ts run audit:studio` | Multi-lexicon Blueprint Studio, headless editor, native `adapter.validateGraph()` pre-flight, raw HTTP, SSE, and static-asset path-safety audit. |
| `npm --prefix examples/ts run audit:examples` | 4-tier behavioral audit across all 5 layered lexicons, 8 worlds (using strict specialized adapters with zero global IN/OUT callbacks), presets, cards, and wands. |
| `npm --prefix examples/ts test` | Runs `audit:schemas`, `audit:specialization`, `audit:studio`, and `audit:examples` in sequence. |
| `npm --prefix examples/ts run viz` | Launches the interactive Sandbox & Blueprint Studio server. |

## Blueprint Studio Server

Start the server from the repository root via npm:

```bash
npm --prefix examples/ts run viz
```

Or run the entrypoint directly:

```bash
node examples/ts/viz/server.ts
```

By default, the server binds strictly to loopback at `http://127.0.0.1:5178`:

- Interactive Sandbox & Blueprint Editor: `http://127.0.0.1:5178/`
- Overview Matrix: `http://127.0.0.1:5178/overview`

### Studio Environment Variables

| Variable | Default | Description |
| --- | --- | --- |
| `OGMR_STUDIO_HOST` | `127.0.0.1` | Network interface to bind. Override explicitly (for example `0.0.0.0`) only when external access is intended. |
| `OGMR_STUDIO_PORT` | `5178` | TCP listen port (`1`–`65535`). Falls back to `PORT` if unset. |
| `PORT` | `5178` | Fallback TCP listen port (`1`–`65535`) used when `OGMR_STUDIO_PORT` is unset. |

## Configurable Spec Fixture Paths

`audit:schemas` and `audit:examples` locate the repository's `spec/schemas` and `spec/vectors` directories by default (resolved relative to `examples/ts/test/spec-paths.ts`). When running `examples/ts` outside the monorepo layout, point to your spec directory with environment variables:

| Variable | Precedence | Description |
| --- | --- | --- |
| `OGMR_SCHEMAS_DIR` | Highest | Directory containing `lexicon.schema.json`, `graph.schema.json`, and `vectors.schema.json`. |
| `OGMR_VECTORS_DIR` | Highest | Directory containing `lexicon.json`, `graph.json`, and `runtime.json`. |
| `OGMR_SPEC_DIR` | Fallback | Root spec directory containing `schemas/` and `vectors/` subdirectories. |
