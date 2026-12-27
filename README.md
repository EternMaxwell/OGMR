# OGMR — Open Graph Measure Runtime (v1.0.0)

OGMR is a domain-agnostic runtime for conserved scalar measures flowing across directed graphs into an external host world. Core makes no built-in spatial, physics, or domain assumptions: worlds interpret Concepts, supply and consume Measures, and own opaque Locus payloads.

## Highlights (v1.0.0)

- **Four-Tier Lean 4 Formalization (`formal/` → `spec/`)**: Continuous laws, discrete runtime semantics, abstract interface rules, and the 64-bit C11 binary ABI are proved in Lean 4 (`0 sorry`, `0` custom axioms, checked with `leanchecker --fresh`) and compiled into 14 generated artifacts (12 bilingual spec documents including `verification.md`, pure 7-bit ASCII `ogmr.h`, and `ogmr_abi_check.c`).
- **Split 9-Callback Boundary, `FlowKind` & Locus Isolation (`x_in ⊥ x_out`)**: Stateless `OgmrAdapter` splits boundary dispatch into `inChannelOpen`/`inChannelStep`/`inChannelClose`, `outChannelOpen`/`outChannelPulse`/`outChannelStream`/`outChannelClose`, `mergeLoci`, and `diagnostic`, guarded by 4 stack-frame-scoped contexts (`OgmrChannelOpenContext`, `OgmrInChannelContext`, `OgmrOutChannelContext`, `OgmrLocusSink`). `outChannelOpen` receives graph-derived `OgmrFlowKind` (`CONTINUOUS` vs `PULSE`) and configures effective bandwidth `B_eff` (`+INFINITY` default; `0` = sealed hold); Core slices `dq = min(Q, B_eff * dTau)`, dispatches instantaneous pulses to `outChannelPulse` (no `dTau`) and streaming/throttled channels to `outChannelStream`, unseals `q_after` on close (`P = r_slice + q_after`), passes `NULL` context to read-only `OUT(NONE)` sinks, and keeps upstream `inLocus` isolated from persistent world-owned `outLocus`.
- **Static `allowedMeasures` and Stateless `OgmrAdapter`**: Concepts declare measure whitelists (`0` = any, `1` = single bound measure with auto-inherit, `>= 2` = explicit whitelist) and optional named parameter intervals. Stateless immutable `OgmrAdapter` handles receive per-call `void* userdata` on `ogmrExecutionStep` and `ogmrExecutionCancel`.
- **Native C++23 Runtime and Cold-Path JSON (`native/`)**: Implements the full C11 ABI (`ogmr.h`: 14 opaque handles, 5 value IDs, 8 enums, 29 structs, 13 callback typedefs, and 84 exported C11 functions), routes all allocations (including vendored `yyjson` `LoadJson`/`DumpJson`) through `OgmrAllocator`, and keeps hot-path execution free of bignum and JSON parser headers.
- **Zero-Dependency Node-API TypeScript Binding and Examples (`bindings/node/`, `examples/v1/`)**: Thin C++23 Node-API v8 addon linking `ogmr.dll` directly (covering all 84 exports), accompanied by 21 live TypeScript examples (8 gallery scenarios featuring same-concept Fireball vs Flamethrower `FlowKind` duality, 4 multi-instance compositions, and 9 Noita wand builds).

---

## Repository Layout

| Path | Description |
|---|---|
| `spec/` | Four-tier bilingual specification ([spec/README.md](spec/README.md), [spec/README.zh-CN.md](spec/README.zh-CN.md), `theory`, `runtime`, `interface`, `c-api`, and `verification`), Draft 2020-12 JSON Schemas (`spec/schemas/`), and 69 conformance vectors (`spec/vectors/`) |
| `formal/` | Lean 4 formalization (`Theory`, `Runtime`, `Interface`, `Bindings`), executable reference oracle (`ogmr_verify`), and attribute-reflected spec/ABI generator (`ogmr_spec_gen`) |
| `native/` | C++23 runtime (`src/`), generated pure-ASCII C11 header (`include/ogmr/ogmr.h`), vendored cold-path `yyjson` (`third_party/yyjson/`), and GTest + C11 ABI + Lean differential suites (`tests/`) |
| `bindings/node/` | Zero-dependency Node-API v8 C++23 addon (`native/`) and TypeScript wrapper (`src/index.ts`, `test/binding.test.ts`) linking `ogmr.dll` |
| `examples/v1/` | OGMR v1.0.0 TypeScript examples running on `ogmr.dll` (`gallery.ts`, `composed.ts`, `noita_wands.ts`, `world.ts`, `lexicon.ts`, `run_all.ts`) |
| `scripts/verify_release_gates.ps1` | Six-gate release verifier (Lean + `3× leanchecker`, CMake Static/Shared/Debug/ASan, C11/C++23 header matrix, 84/84 DLL export parity, Node-API binding + 21 examples, Ajv2020 4 schemas / 69 vectors, and hygiene checks) |

*(Pre-1.0 TypeScript prototype directories — `src/`, `lexicons/`, `kits/`, `harness/`, `worlds/`, `fixtures/`, `test/`, `viz/`, and root `examples/*.ts` — remain archived in the repository.)*

---

## Quick Verification

```powershell
# Full fail-closed v1.0.0 release verification (all 6 gates, including Debug & ASan)
pwsh -NoProfile -File scripts/verify_release_gates.ps1 -Full

# Run the TypeScript Node-API binding tests & 21 real-world v1.0.0 examples directly
node --expose-gc --test bindings/node/test/binding.test.ts
node examples/v1/run_all.ts
```
