# OGMR Specification Suite Overview (v0.9)

> Open Graph Measure Runtime — 4-Tier Continuous-First Theory, Operational Runtime, Abstract Interface, and C11 ABI

OGMR separates its **pure continuous mathematical core**, **user-facing discrete operational runtime & world-adapter guide**, **language-agnostic abstract interface & extension rules**, and **concrete C11 binary ABI** into four strictly acyclic tiers (`Theory -> Runtime -> Interface -> Bindings`). Every document is generated directly from the compiled Lean 4 `Definition + Properties` formalization by `ogmr_spec_gen`.

## Four-Tier Architecture and Stability Boundaries

```text
┌── Tier 0: theory.md ────────────────────────────────── [Frozen at 1.0 · 0 TCB]
│   Pure Continuous Core Theory & Discretization Bridge
└─────────────────────────┬─────────────────────────────────────────────────────
                          │  continuous -> discrete bridge
                          ▼
┌── Tier 1: runtime.md ───────────────────────────────── [Highly Stable · 0 TCB]
│   Operational Runtime, Channel Roles & World-Adapter Guide
└─────────────────────────┬─────────────────────────────────────────────────────
                          │  language-agnostic interface contract
                          ▼
┌── Tier 2: interface.md ─────────────────────────────── [Core + Ext. · Audited TCB]
│   Abstract Interface, Pattern/Composition & Extension Soundness
└─────────────────────────┬─────────────────────────────────────────────────────
                          │  mechanical C11 ABI projection
                          ▼
┌── Tier 3: c-api.md ─────────────────────────────────── [Binding ABI · Audited TCB]
│   C11 Surface API (ogmr.h) & Verified 64-Bit Binary ABI
└───────────────────────────────────────────────────────────────────────────────
```

## Reading Guide by Role

| Stability Tier | Document | Target Audience | Scope & Evolution Policy |
|---|---|---|---|
| Tier 0 (Frozen at 1.0) | [theory.md](theory.md) | Theorists, formal verifiers, core engine architects | Pure continuous mathematical core and discretization bridge; zero TCB; frozen once formalization reaches 1.0. |
| Tier 1 (Highly Stable) | [runtime.md](runtime.md) | World designers, adapter authors, runtime users | Discrete operational model, channel roles, and world collaboration guide; zero TCB; universal example-independent proofs. |
| Tier 2 (Core + Ext.) | [interface.md](interface.md) | Language binding authors & extension designers | Language-agnostic minimal core interface + extensible authoring/sugar profiles with lowering proofs and explicit host TCB inventory. |
| Tier 3 (Binding ABI) | [c-api.md](c-api.md) | C11 / FFI integrators | Mechanical C11 projection of Tier 2 (`ogmr.h`, 64-bit ABI `_Static_assert`) with explicit ABI/host TCB inventory. |

## Versioning and Evolution Policy

OGMR anchors all four specification tiers to a single shared compatibility version (`MAJOR.MINOR`) while decoupling independent patch tracks for formal verification (`F`) and native implementation (`P`):

| Release Track | Version Format | Increment Rules | Cross-Layer Coupling |
|---|---|---|---|
| **Protocol & Spec Baseline (`spec/*.md`, `spec/schemas/`)** | `MAJOR.MINOR` (e.g. `0.9`, `1.0`, `1.1`, `2.0`) | **`MAJOR`**: any breaking semantic or ABI change in Tiers 0–3. **`MINOR`**: any backward-compatible semantic/property refinement in Tiers 0–1 affecting Tiers 2–3, or any backward-compatible additive API/extension/sugar in Tiers 2–3 (leaving Tier 0 frozen). | Synchronizes all 4 tiers and resets both independent patch counters (`F = 0`, `P = 0`). |
| **Formal Verification Suite (`formal/` & spec prose errata)** | `MAJOR.MINOR.F` (currently `0.9.0`, tracked in `formal/lakefile.toml` and spec footers) | Strengthened Lean 4 theorems, proof refactoring, Lean toolchain upgrades, `SpecGen` gate hardening, or documentation/translation errata with **zero** semantic or ABI change. | Decoupled from native implementation: does **not** touch `native/` or `ogmr.h`. |
| **Native Runtime & C11 Surface (`native/` & `ogmr.h`)** | `MAJOR.MINOR.P` (`OGMR_VERSION_MAJOR` / `MINOR` / `PATCH`, 12-bit `P`) | Implementation bug fixes, performance optimizations, allocator/compiler fixes, or non-ABI header comment/macro hygiene with **zero** semantic or ABI change. | Decoupled from formal suite: does **not** touch `formal/` or `spec/*.md` (Gate 3A locks `MAJOR` and `MINOR` only). |

> **1.0 Promotion Milestone**: `0.9` is the pre-1.0 formal specification and C11 ABI baseline. Promotion to `1.0` (`Spec 1.0`, `formal 1.0.0`, `native 1.0.0`) occurs once the native C++23 runtime implementation, real-world executable examples, and Gate 4 host conformance suite are complete, at which point Tier 0 (`theory.md`) freezes.

## Formal Verification Summary

| Verification Dimension | Kernel-Reflected Result |
|---|---|
| Normative Units & Proofs (`Def` / `Unit` / `Prop` / `Example`) | `13` defs + `16` theorem units + `100` property theorems (+ `7` non-normative examples) |
| Tier Breakdown (Theory / Runtime / Interface / Examples) | `31` / `79` / `19` / `7` |
| CompCert-Style Audited TCB Boundary (Tier 0-1 / Tier 2 / Tier 3) | Tier 0-1: `0` (strictly zero TCB) / Tier 2: `12` host boundary obligations / Tier 3: `16` ABI & host boundary obligations |
| Source-Ranged Theorems, Excluding Projections and Generated Names (Public / Total) | `677` / `1016` |
| Foundational Axioms Used | `propext`, `Classical.choice`, `Quot.sound` |
| C11 Binary ABI Conformance | `_Static_assert` checks macro values, the values and widths of 7 enum types, and 16 struct layouts on 64-bit targets. Under strict compiler diagnostics, typed function-pointer checks verify 36 exported signatures (`CheckFn_`) and 8 callback signatures (`CheckCb_`). |

## Audited Trusted Computing Base (CompCert-Style TCB Inventory)

> **Strict Zero-TCB Invariant in Tiers 0 & 1**: Tiers 0 and 1 contain zero explicit TCB obligations. The kernel checks the formal propositions of `@[ogmr_prop]` theorems under their stated hypotheses. The audit verifies references, tier provenance and axiom dependencies. It does not prove that every sentence or table covers all runtime behavior. Only the language-agnostic host interface (Tier 2) and concrete binding ABI (Tier 3) introduce the explicitly audited host/ABI obligations listed below.

| Affected Object / API | Host / ABI Boundary Obligation | Verification Gate |
|---|---|---|
| `Context`, `ABI.concurrency` | Host memory allocator & thread-safe immutable handle sharing | Gate 4 (Host Conformance Suite) |
| `Lexicon`, `Pattern` | Atomic refcount & lock-free concurrent read sharing | Gate 4 (Host Conformance Suite) |
| `Graph` | Internal reference retention across arbitrary release orders | Gate 4 (Host Conformance Suite) |
| `Run`, `REENTRANT_CALL`, `ogmrRunStep`, ... (6 total) | Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit | Gate 4 (Host Conformance Suite) |
| `Channel` | Raw handle arena memory validity until `Run.Release` and $O(1)$ direct owning-Run lookup | Gate 4 (Host Conformance Suite) |
| `OpenScope / StepScope / LocusSink` | Stack-frame host pointer/reference lifetime enforcement for scoped callback tokens | Gate 4 (Host Conformance Suite) |
| `INVALID_ARGUMENT` | NULL pointer & IEEE-754 `NaN`/`±INFINITY` input rejection | Gate 4 (Host Conformance Suite) |
| `OUT_OF_MEMORY` | Host allocator `malloc`/`realloc` failure returns `OUT_OF_MEMORY` cleanly | Gate 4 (Host Conformance Suite) |
| `StepScope.AddMatch`, `ogmrStepContextAddMatch` | IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT` | Gate 4 (Host Conformance Suite) |
| `BANDWIDTH_CLAMPED`, `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | IEEE-754 `NaN` bandwidth sanitized to `0` | Gate 4 (Host Conformance Suite) |
| `SUPPLIED_CLAMPED`, `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` supply sanitized to `0` | Gate 4 (Host Conformance Suite) |
| `CONSUMED_CLAMPED`, `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` consumption sanitized to `0` | Gate 4 (Host Conformance Suite) |
| `ABI.outputClearing` | Output-pointer clearing to NULL / 0 on function entry | Gate 4 (Host Conformance Suite) |
| `ABI.nullSafeRelease`, `ogmrContextRelease`, `ogmrLexiconBuilderRelease`, ... (9 total) | NULL-safe release no-ops and order-independent internal refcounting | Gate 4 (Host Conformance Suite) |
| `ABI.locusAlignment` | Alignment >= max(16, alignof(max_align_t)) bytes for non-empty OgmrBytesView locus slices | Gate 4 (Host Conformance Suite) |
| `ABI.countBeforePtr` | Count-before-pointer span validation (count == 0 \|\| ptr != NULL) | Gate 4 (Host Conformance Suite) |
| `OgmrAllocator.allThreeRequired`, `OgmrAllocator.powerOfTwoAlign`, `OgmrAllocator.nonZeroAndFailure`, ... (5 total) | Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime | Gate 4 (Host Conformance Suite) |
| `ogmrContextCreate`, `ogmrContextRelease`, `ogmrLexiconBuilderCreate`, ... (36 total) | C11 macro, enum and layout assertions plus typed export and callback signature checks | Gate 3A (C11 ABI checks) |
| `ogmrContextCreate`, `ogmrLexiconBuilderCreate`, `ogmrLexiconBuilderImport`, ... (23 total) | Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling | Gate 4 (Host Conformance Suite) |
| `ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConcept` | UTF-8 OgmrStringView length resolution (OGMR_STRLEN) and non-empty check | Gate 4 (Host Conformance Suite) |
| `ogmrOpenContextSetLocus`, `ogmrOpenContextClose`, `ogmrStepContextSetLocus`, ... (6 total) | Stack-frame C pointer lifetime enforcement for scoped callback contexts | Gate 4 (Host Conformance Suite) |
| `ogmrChannelGetRun`, `ogmrChannelWake` | Raw OgmrChannel arena memory validity until ogmrRunRelease and O(1) owning-Run pointer lookup | Gate 4 (Host Conformance Suite) |

## Deferred Non-Core Extensions

- **JSON Data Interchange (Schemas / Vectors / `ogmr_json.h`)** and **Read-Only Lexicon/Graph Inspection Queries** are explicitly outside the formal Core. Both are deferred until the Core stabilizes and will then be formalized and generated through Lean with equal rigor.
- Existing Draft 2020-12 JSON schemas (`spec/schemas/`) and 63 conformance vectors (`spec/vectors/`) remain validated for regression checking.

---

*Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v0.9.0`).*
