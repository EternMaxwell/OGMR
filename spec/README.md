# OGMR Specification (v1.0)

> Open Graph Measure Runtime — Continuous Theory, Runtime Semantics, Abstract Interface, and C11 ABI

OGMR is a domain-agnostic kernel for conserved scalar measures flowing across directed graphs into an external host world. The specification is organized into four acyclic tiers (`Theory → Runtime → Interface → C11 ABI`), plus a formal verification appendix.

## Architecture

```text
┌── Tier 0: theory.md ────────────────────────────────── [Continuous Theory · Frozen at 1.0]
│   Measure Algebra, Skorokhod Reflection, Continuous LIF & Discretization Bounds
└─────────────────────────┬─────────────────────────────────────────────────────────────────
                          │  continuous → discrete bridge
                          ▼
┌── Tier 1: runtime.md ───────────────────────────────── [Runtime Semantics · Stable in 1.x]
│   Flow Graphs, Core IR, Boundary Channels & Four-Stage Stepping
└─────────────────────────┬─────────────────────────────────────────────────────────────────
                          │  language-agnostic interface
                          ▼
┌── Tier 2: interface.md ─────────────────────────────── [Abstract Interface · Stable in 1.x]
│   Object Model, Modular Authoring, JSON Interchange & Callback Permissions
└─────────────────────────┬─────────────────────────────────────────────────────────────────
                          │  C11 ABI projection
                          ▼
┌── Tier 3: c-api.md ─────────────────────────────────── [C11 ABI · ABI-Stable in 1.x]
│   Public Header (ogmr.h) & 64-Bit Standard-Layout ABI
└───────────────────────────────────────────────────────────────────────────────────────────

Appendix: verification.md — Lean 4 Proof Index, Verification Summary & TCB Inventory
```

## Documents

| Layer | Document | Scope | Stability |
|---|---|---|---|
| Tier 0 | [theory.md](theory.md) | Continuous measure-flow algebra, Skorokhod reflection, continuous LIF, and discretization bounds. | Frozen at 1.0 |
| Tier 1 | [runtime.md](runtime.md) | Surface flow graphs, Core IR, boundary channels, four-stage stepping, and walkthroughs. | Stable in 1.x |
| Tier 2 | [interface.md](interface.md) | Language-agnostic API, modular authoring, JSON interchange, and callback permissions. | Stable in 1.x (extensible) |
| Tier 3 | [c-api.md](c-api.md) | C11 header (`ogmr.h`) and 64-bit standard-layout ABI. | ABI-stable in 1.x |
| Appendix | [verification.md](verification.md) | Lean 4 proof index, verification summary, and TCB inventory. | Synced with formal suite |

## Versioning

All four tiers share one compatibility baseline (`MAJOR.MINOR`). Formal verification (`F`) and native implementation (`P`) advance on independent patch tracks:

| Track | Format | Increment Rules | Cross-Layer Coupling |
|---|---|---|---|
| **Protocol & Spec Baseline (`spec/*.md`, `spec/schemas/`)** | `MAJOR.MINOR` (e.g. `1.0`, `1.1`, `2.0`) | **`MAJOR`** increments on any breaking semantic or ABI change across Tiers 0–3. **`MINOR`** increments on backward-compatible Tier 1–3 additions or refinements while Tier 0 remains frozen. | Synchronizes all four tiers and resets both patch counters (`F = 0`, `P = 0`). |
| **Formal Verification Suite (`formal/` & spec prose errata)** | `MAJOR.MINOR.F` (currently `1.0.0`, tracked in `formal/lakefile.toml` and spec footers) | Increments on stronger Lean 4 proofs, toolchain or `SpecGen` updates, and prose errata without semantic or ABI changes. | Decoupled from `native/src/` and the `ogmr.h` ABI. Only generated header comments change when shared docstrings update. |
| **Native Runtime & C11 Surface (`native/` & `ogmr.h`)** | `MAJOR.MINOR.P` (`OGMR_VERSION_MAJOR` / `MINOR` / `PATCH`, 12-bit `P`) | Increments on bug fixes, performance improvements, compiler or allocator fixes, and header hygiene without semantic or ABI changes. | Advances `OGMR_VERSION_PATCH` in `ogmr.h` independently. Leaves `formalRev`, Tiers 0–2 proofs, and `spec/*.md` unchanged. |

> **v1.0.0 Baseline**: `Spec 1.0` (`formal 1.0.0`, `native 1.0.0`) freezes Tier 0 ([theory.md](theory.md)) and includes read-only inspection queries, `LoadJson`/`DumpJson` interchange, Draft 2020-12 schemas, and 69 conformance vectors.

## Core Scope and Extensions

- **v1.0.0 Core**: continuous theory, discrete runtime, abstract interface, C11 ABI (`ogmr.h`), read-only queries, and JSON interchange (`LoadJson` / `DumpJson`, with `spec/schemas/` and `spec/vectors/`).
- **Outside Core**: engine plugins, language bindings, visualizers, and authoring tools. Any new graph-lowering convenience added to Core must first prove `extension_lowering_soundness`.

## Formal Verification

All normative documents and `native/include/ogmr/ogmr.h` are generated from the Lean 4 formalization (`15` definitions, `15` theorem units, `101` property theorems; `991` verified user theorems; axioms: `propext`, `Classical.choice`, `Quot.sound`). Tiers 0–1 have zero explicit TCB obligations; Tiers 2–3 record `13` host-interface and `20` C11 ABI boundary obligations.

See [verification.md](verification.md) for the proof index, theorem signatures, and TCB inventory.

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`).*
