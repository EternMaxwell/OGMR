# OGMR Formal Verification Appendix (v1.0)

> Verification Appendix — Lean 4 Proof Index, Metrics, Theorem Signatures, and TCB Inventory

This appendix collects the machine-checked verification artifacts behind [theory.md](theory.md), [runtime.md](runtime.md), [interface.md](interface.md), and [c-api.md](c-api.md).

> **Scope & Zero-TCB Tiers**: Tiers 0 and 1 carry zero explicit TCB obligations. The Lean 4 kernel checks each formal theorem under its stated hypotheses, and `ogmr_spec_gen` verifies acyclic tier provenance, axiom purity, and generated-file sync. Only the abstract host interface (Tier 2) and concrete C11 ABI (Tier 3) introduce the audited boundary obligations below.

## Table of Contents

- [1. Verification Summary](#1-verification-summary)
- [2. Audited Trusted Computing Base (TCB)](#2-audited-trusted-computing-base-tcb)
- [3. Proof Index (Lean 4 Declarations & Theorems)](#3-proof-index-lean-4-declarations--theorems)
- [4. Table & C11 API Backing Matrix](#4-table--c11-api-backing-matrix)

---

## 1. Verification Summary

| Metric | Kernel-Reflected Value |
|---|---|
| Spec Units & Proofs (`Def` / `Unit` / `Prop` / `Example`) | `16` defs + `15` theorem units + `112` property theorems (+ `7` non-normative examples) |
| Entries by Tier (Theory / Runtime / Interface / Examples) | `31` / `80` / `32` / `7` |
| Audited TCB Obligations (Tier 0–1 / Tier 2 / Tier 3) | Tier 0–1: `0` / Tier 2: `13` host obligations / Tier 3: `21` ABI & host obligations |
| Verified User Theorems (Public / Total) | `651` / `1147` |
| Axioms Used | `propext`, `Classical.choice`, `Quot.sound` |
| C11 Binary ABI Checks | C11 `_Static_assert` checks version macros, 11 enum widths/values, and 33 struct 64-bit layouts (`sizeof`, `alignof`, field `offsetof`); typed function-pointer checks verify all 89 exports and 15 callback signatures. |

---

## 2. Audited Trusted Computing Base (TCB)

<a id="tcb-tier2"></a>
### 2.1 Tier 2 — Abstract Host Interface Obligations

| ID | Object / API | Host / ABI Boundary Obligation | Verification Evidence |
|---|---|---|---|
| `TCB-T2-01` | `Context` | Host memory allocator & thread-safe immutable handle sharing | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T2-02` | `Lexicon`, `Graph`, `Adapter` | Thread-safe shared ownership & lock-free concurrent reads | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T2-03` | `Graph`, `BindingProjection.ownershipAndBorrowing` | Internal reference retention across arbitrary release orders | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T2-04` | `Execution`, `REENTRANT_CALL` | Host runtime callback dispatch pushes/pops the owning Execution on the per-Execution active callback stack across every callback entry and exit | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T2-05` | `OpenScope / InScope / OutScope / LocusSink`, `BindingProjection.ownershipAndBorrowing` | Stack-frame host reference lifetime enforcement for scoped callback tokens | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T2-06` | `LexiconBuilder / GraphBuilder / AdapterBuilder`, `BindingProjection.jsonInterchange` | Host JSON syntax parsing & schema checking before typed AST lowering | JSON Schema, Vectors & Host Conformance (`spec/schemas/*.json`, `spec/vectors/*.json`, `native/tests/test_c_api_gtest.cpp`) |
| `TCB-T2-07` | `INVALID_ARGUMENT` | Absent required input reference & scalar-domain rejection (non-finite builder scalars, Δτ, and OutScope.AddMatch gains; negative threshold, leak, authored internal bandwidth, Δτ, or OutScope.AddMatch gains; channel weight outside [0, 1]; non-positive conversion rate; conversion loss outside [0, 1); invalid parameter-range ordering min > max; authored internal bandwidth permits +∞, parameter bounds permit -∞ lower / +∞ upper, and finite concept parameters outside [lo, hi] are accepted and clamped during compilation) | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T2-08` | `OUT_OF_MEMORY` | Host allocator allocation failure returns `OUT_OF_MEMORY` cleanly | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T2-09` | `OutScope.AddMatch` | IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT` | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T2-10` | `BANDWIDTH_CLAMPED` | IEEE-754 `NaN`/`-∞` open bandwidth clamped to `0` | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T2-11` | `SUPPLIED_CLAMPED` | IEEE-754 `NaN`/`±∞` supply clamped to `0` | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T2-12` | `CONSUMED_CLAMPED` | IEEE-754 `NaN`/`±∞` consumption clamped to `0` | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T2-13` | `BindingProjection.graphOrthogonality` | Concrete host-binding callback payloads omit subgraph instance IDs, node IDs, internal graph topology, and downstream exit weights | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |

<a id="tcb-tier3"></a>
### 2.2 Tier 3 — C11 Binary ABI & Runtime Obligations

| ID | Object / API | Host / ABI Boundary Obligation | Verification Evidence |
|---|---|---|---|
| `TCB-T3-01` | <details><summary>92 items: `ABI.header.versionMacros`, `ABI.header.linkageAndCallConv`, `ABI.header.scalarSentinels`, …</summary>`ABI.header.versionMacros`, `ABI.header.linkageAndCallConv`, `ABI.header.scalarSentinels`, `ogmrContextCreate`, `ogmrContextAddRef`, `ogmrContextRelease`, `ogmrLexiconBuilderCreate`, `ogmrLexiconBuilderImport`, `ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConversion`, `ogmrLexiconBuilderAddConcept`, `ogmrLexiconBuilderLoadJson`, `ogmrLexiconBuilderClear`, `ogmrLexiconBuilderBuild`, `ogmrLexiconBuilderGetLastError`, `ogmrLexiconBuilderRelease`, `ogmrLexiconAddRef`, `ogmrLexiconRelease`, `ogmrLexiconFindMeasure`, `ogmrLexiconFindConcept`, `ogmrLexiconGetMeasureCount`, `ogmrLexiconGetMeasureAt`, `ogmrLexiconGetMeasureInfo`, `ogmrLexiconGetConceptCount`, `ogmrLexiconGetConceptAt`, `ogmrLexiconGetConceptInfo`, `ogmrLexiconGetConversionCount`, `ogmrLexiconGetConversionAt`, `ogmrLexiconGetConversionRoute`, `ogmrLexiconDumpJson`, `ogmrGraphBuilderCreate`, `ogmrGraphBuilderAddNode`, `ogmrGraphBuilderAddInstance`, `ogmrGraphBuilderGetInstanceNode`, `ogmrGraphBuilderAddChannel`, `ogmrGraphBuilderLoadJson`, `ogmrGraphBuilderClear`, `ogmrGraphBuilderBuild`, `ogmrGraphBuilderGetLastError`, `ogmrGraphBuilderRelease`, `ogmrGraphAddRef`, `ogmrGraphRelease`, `ogmrGraphGetNodeCount`, `ogmrGraphGetNodeAt`, `ogmrGraphGetNodeInfo`, `ogmrGraphGetChannelCount`, `ogmrGraphGetChannelAt`, `ogmrGraphGetInstanceCount`, `ogmrGraphGetInstanceAt`, `ogmrGraphGetInstanceInfo`, `ogmrGraphGetEntryCount`, `ogmrGraphGetEntryAt`, `ogmrGraphDumpJson`, `ogmrAdapterBuilderCreate`, `ogmrAdapterBuilderSetInChannelOpen`, `ogmrAdapterBuilderSetInChannelStep`, `ogmrAdapterBuilderSetInChannelClose`, `ogmrAdapterBuilderSetOutChannelOpen`, `ogmrAdapterBuilderSetOutChannelPulse`, `ogmrAdapterBuilderSetOutChannelStream`, `ogmrAdapterBuilderSetOutChannelClose`, `ogmrAdapterBuilderSetMergeLoci`, `ogmrAdapterBuilderSetDiagnostic`, `ogmrAdapterBuilderSetCancelResidual`, `ogmrAdapterBuilderSetStrictFlags`, `ogmrAdapterBuilderSetUnhandledLocusPolicy`, `ogmrAdapterBuilderSetClassifyLocus`, `ogmrAdapterBuilderSetInHandler`, `ogmrAdapterBuilderSetOutHandler`, `ogmrAdapterBuilderSetMergeLociForLocus`, `ogmrAdapterBuilderClear`, `ogmrAdapterBuilderBuild`, `ogmrAdapterBuilderRelease`, `ogmrAdapterAddRef`, `ogmrAdapterValidateGraph`, `ogmrAdapterRelease`, `ogmrChannelOpenContextSetBandwidth`, `ogmrChannelOpenContextSetOutLocus`, `ogmrChannelOpenContextClose`, `ogmrInChannelContextSupply`, `ogmrInChannelContextSetOutLocus`, `ogmrInChannelContextClose`, `ogmrOutChannelContextConsume`, `ogmrOutChannelContextAddMatch`, `ogmrOutChannelContextSetOutLocus`, `ogmrOutChannelContextClose`, `ogmrLocusSinkWrite`, `ogmrExecutionCreate`, `ogmrExecutionStep`, `ogmrExecutionCancel`, `ogmrExecutionGetState`, `ogmrExecutionRelease`</details> | C11 macro, enum and layout assertions plus typed export and callback signature checks | C11 ABI Static Checks (`native/tests/ogmr_abi_check.c`) |
| `TCB-T3-02` | `ABI.outputClearing` | Output-pointer clearing to NULL / 0 / zero-initialized struct on function entry | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-03` | <details><summary>13 items: `ABI.nullSafeRelease`, `ogmrContextAddRef`, `ogmrContextRelease`, …</summary>`ABI.nullSafeRelease`, `ogmrContextAddRef`, `ogmrContextRelease`, `ogmrLexiconBuilderRelease`, `ogmrLexiconAddRef`, `ogmrLexiconRelease`, `ogmrGraphBuilderRelease`, `ogmrGraphAddRef`, `ogmrGraphRelease`, `ogmrAdapterBuilderRelease`, `ogmrAdapterAddRef`, `ogmrAdapterRelease`, `ogmrExecutionRelease`</details> | NULL-safe AddRef/Release no-ops and order-independent atomic reference counting | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T3-04` | `ABI.locusAlignment` | Alignment >= max(16, alignof(max_align_t)) bytes for non-empty OgmrBytesView locus slices | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T3-05` | `ABI.countBeforePtr` | Count-before-pointer span validation (count == 0 \|\| ptr != NULL) | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-06` | `ABI.concurrency` | Host memory allocator & thread-safe immutable handle sharing | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T3-07` | <details><summary>23 items: `ABI.borrowedViews`, `ogmrLexiconFindMeasure`, `ogmrLexiconFindConcept`, …</summary>`ABI.borrowedViews`, `ogmrLexiconFindMeasure`, `ogmrLexiconFindConcept`, `ogmrLexiconGetMeasureCount`, `ogmrLexiconGetMeasureAt`, `ogmrLexiconGetMeasureInfo`, `ogmrLexiconGetConceptCount`, `ogmrLexiconGetConceptAt`, `ogmrLexiconGetConceptInfo`, `ogmrLexiconGetConversionCount`, `ogmrLexiconGetConversionAt`, `ogmrLexiconGetConversionRoute`, `ogmrGraphGetNodeCount`, `ogmrGraphGetNodeAt`, `ogmrGraphGetNodeInfo`, `ogmrGraphGetChannelCount`, `ogmrGraphGetChannelAt`, `ogmrGraphGetInstanceCount`, `ogmrGraphGetInstanceAt`, `ogmrGraphGetInstanceInfo`, `ogmrGraphGetEntryCount`, `ogmrGraphGetEntryAt`, `ogmrAdapterValidateGraph`</details> | Read-only query bounds checks and borrowed view lifetime tied to owning immutable handle | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-08` | <details><summary>5 items: `ABI.borrowedViews`, `ogmrLexiconBuilderLoadJson`, `ogmrLexiconDumpJson`, …</summary>`ABI.borrowedViews`, `ogmrLexiconBuilderLoadJson`, `ogmrLexiconDumpJson`, `ogmrGraphBuilderLoadJson`, `ogmrGraphDumpJson`</details> | Host JSON syntax parsing, schema checking, and OgmrContext-allocated serialization via OgmrStringSinkFn | JSON Schema, Vectors & Host Conformance (`spec/schemas/*.json`, `spec/vectors/*.json`, `native/tests/test_c_api_gtest.cpp`) |
| `TCB-T3-09` | `ABI.compileTimeExactness` | Exact rational build-time validation, APSP, topology bandwidth solver, and single-rounding binary64 materialization | Host Conformance & Differential Fuzz (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `native/tests/test_differential_fuzz.cpp`) |
| `TCB-T3-10` | `ABI.runtimeBinary64Boundary`, `ogmrExecutionCancel` | Runtime binary64 ABI boundary: bounded termination, non-creation, downward-safe budget/dTau/cancelResidual projection, zero-allocation post-callback commit, <=16*DBL_MAX per-slot overflow saturation, <=1 ULP callback quantization, and sub-DBL_TRUE_MIN retained/omitted without zero-valued callbacks on continuous OUT(NONE) flushes and ogmrExecutionCancel slots (discrete spills project sub-DBL_TRUE_MIN downward to 0.0) | Host Conformance & Differential Fuzz (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `native/tests/test_differential_fuzz.cpp`) |
| `TCB-T3-11` | `ABI.runtimePrecisionAndDecay` | Fixed-width heap-free runtime arithmetic with pre-reserved fallible staging and zero-allocation post-callback commit, conservative remainder conservation, analytical exponential LIF decay vs rational Pade [0/3] reference, and out-of-domain conservative non-creation | Host Conformance & Differential Fuzz (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `native/tests/test_differential_fuzz.cpp`) |
| `TCB-T3-12` | <details><summary>5 items: `OgmrAllocator.allThreeRequired`, `OgmrAllocator.powerOfTwoAlign`, `OgmrAllocator.nonZeroAndFailure`, …</summary>`OgmrAllocator.allThreeRequired`, `OgmrAllocator.powerOfTwoAlign`, `OgmrAllocator.nonZeroAndFailure`, `OgmrAllocator.userdataLifetime`, `ogmrContextCreate`</details> | Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime | Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer) |
| `TCB-T3-13` | `ogmrOutChannelContextAddMatch` | IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT` | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-14` | `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | IEEE-754 `NaN`/`-∞` open bandwidth clamped to `0` | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-15` | `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | IEEE-754 `NaN`/`±∞` supply clamped to `0` | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-16` | `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | IEEE-754 `NaN`/`±∞` consumption clamped to `0` | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-17` | <details><summary>63 items: `ogmrContextCreate`, `ogmrLexiconBuilderCreate`, `ogmrLexiconBuilderImport`, …</summary>`ogmrContextCreate`, `ogmrLexiconBuilderCreate`, `ogmrLexiconBuilderImport`, `ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConversion`, `ogmrLexiconBuilderAddConcept`, `ogmrLexiconBuilderLoadJson`, `ogmrLexiconBuilderClear`, `ogmrLexiconBuilderBuild`, `ogmrLexiconBuilderGetLastError`, `ogmrLexiconFindMeasure`, `ogmrLexiconFindConcept`, `ogmrLexiconGetMeasureAt`, `ogmrLexiconGetMeasureInfo`, `ogmrLexiconGetConceptAt`, `ogmrLexiconGetConceptInfo`, `ogmrLexiconGetConversionAt`, `ogmrLexiconGetConversionRoute`, `ogmrLexiconDumpJson`, `ogmrGraphBuilderCreate`, `ogmrGraphBuilderAddNode`, `ogmrGraphBuilderAddInstance`, `ogmrGraphBuilderGetInstanceNode`, `ogmrGraphBuilderAddChannel`, `ogmrGraphBuilderLoadJson`, `ogmrGraphBuilderClear`, `ogmrGraphBuilderBuild`, `ogmrGraphBuilderGetLastError`, `ogmrGraphGetNodeAt`, `ogmrGraphGetNodeInfo`, `ogmrGraphGetChannelAt`, `ogmrGraphGetInstanceAt`, `ogmrGraphGetInstanceInfo`, `ogmrGraphGetEntryAt`, `ogmrGraphDumpJson`, `ogmrAdapterBuilderCreate`, `ogmrAdapterBuilderSetInChannelOpen`, `ogmrAdapterBuilderSetInChannelStep`, `ogmrAdapterBuilderSetInChannelClose`, `ogmrAdapterBuilderSetOutChannelOpen`, `ogmrAdapterBuilderSetOutChannelPulse`, `ogmrAdapterBuilderSetOutChannelStream`, `ogmrAdapterBuilderSetOutChannelClose`, `ogmrAdapterBuilderSetMergeLoci`, `ogmrAdapterBuilderSetDiagnostic`, `ogmrAdapterBuilderSetCancelResidual`, `ogmrAdapterBuilderSetStrictFlags`, `ogmrAdapterBuilderSetUnhandledLocusPolicy`, `ogmrAdapterBuilderSetClassifyLocus`, `ogmrAdapterBuilderSetInHandler`, `ogmrAdapterBuilderSetOutHandler`, `ogmrAdapterBuilderSetMergeLociForLocus`, `ogmrAdapterBuilderClear`, `ogmrAdapterBuilderBuild`, `ogmrAdapterValidateGraph`, `ogmrChannelOpenContextSetOutLocus`, `ogmrInChannelContextSetOutLocus`, `ogmrOutChannelContextAddMatch`, `ogmrOutChannelContextSetOutLocus`, `ogmrLocusSinkWrite`, `ogmrExecutionCreate`, `ogmrExecutionStep`, `ogmrExecutionCancel`</details> | Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-18` | <details><summary>6 items: `ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConcept`, `ogmrLexiconBuilderLoadJson`, …</summary>`ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConcept`, `ogmrLexiconBuilderLoadJson`, `ogmrLexiconFindMeasure`, `ogmrLexiconFindConcept`, `ogmrGraphBuilderLoadJson`</details> | UTF-8 OgmrStringView length resolution (OGMR_STRLEN) and non-empty check | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-19` | `ogmrAdapterBuilderBuild` | ogmrAdapterBuilderBuild validation of global fallback / specialized handler completeness (rejecting partial global IN or OUT callback sets) and stateless immutable OgmrAdapter compilation | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-20` | <details><summary>11 items: `ogmrChannelOpenContextSetBandwidth`, `ogmrChannelOpenContextSetOutLocus`, `ogmrChannelOpenContextClose`, …</summary>`ogmrChannelOpenContextSetBandwidth`, `ogmrChannelOpenContextSetOutLocus`, `ogmrChannelOpenContextClose`, `ogmrInChannelContextSupply`, `ogmrInChannelContextSetOutLocus`, `ogmrInChannelContextClose`, `ogmrOutChannelContextConsume`, `ogmrOutChannelContextAddMatch`, `ogmrOutChannelContextSetOutLocus`, `ogmrOutChannelContextClose`, `ogmrLocusSinkWrite`</details> | Stack-frame C pointer lifetime enforcement for scoped callback contexts | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |
| `TCB-T3-21` | `ogmrExecutionStep`, `ogmrExecutionCancel`, `ogmrExecutionRelease` | Host runtime callback dispatch pushes/pops the owning Execution on the per-Execution active callback stack across every callback entry and exit | Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`) |

---

## 3. Proof Index (Lean 4 Declarations & Theorems)

Sections 3.1–3.5 present the specification-facing theorem selection backing the normative units and tables in [theory.md](theory.md), [runtime.md](runtime.md), [interface.md](interface.md), and [c-api.md](c-api.md) (each `#proof-<anchor>` matches a proof link in Tiers 0–2). Section 3.6 lists the complete catalog of all `651` public verified user theorems (out of `1147` total verified user theorems including private helpers) across `formal/OGMR/`.

### 3.1 Tier 0 — Continuous Core Theory (`theory.md`)

<a id="proof-lexicon_vocab"></a>
#### Measure Set, Conversion Multigraph, and Closed Scalar Intervals

**Primary Lean 4 Declaration**: `OGMR.Lexicon` (structure)

| Property | Lean 4 Theorem |
|---|---|
| Lexicon Well-Formedness Soundness | `OGMR.validateLexicon_sound` |
| Closed Interval Projection Inclusion | `OGMR.ParamRange.clamp_contains` |
| In-Range Projection Identity | `OGMR.ParamRange.clamp_eq_of_contains` |
| Closed Interval Projection Idempotence | `OGMR.ParamRange.clamp_idempotent` |
| Conversion Edge Parameter Domain Decidability | `OGMR.validConvEdgeParams_iff` |

<details>
<summary>Lean 4 Signatures (structure <code>OGMR.Lexicon</code> + 5 property theorems)</summary>

```lean
structure OGMR.Lexicon (nM : Nat) (nC : Nat) where
  measureNames : Fin nM → String
  converts : List (OGMR.ConvEdge nM Rat)
  concepts : Fin nC → OGMR.ConceptDef nM
```

```lean
theorem OGMR.validateLexicon_sound :
  ∀ {nM nC : Nat} (lex : OGMR.Lexicon nM nC),
    OGMR.validateLexicon lex = true →
      (∀ (m : Fin nM), lex.measureNames m ≠ "") ∧
        Function.Injective lex.measureNames ∧
          (∀ (c : Fin nC), (lex.concepts c).name ≠ "") ∧
            (Function.Injective fun c => (lex.concepts c).name) ∧
              (∀ (c : Fin nC), (lex.concepts c).valid = true) ∧
                (∀ (c : Fin nC), (lex.concepts c).allowedMeasures.Nodup) ∧
                  (∀ (c : Fin nC) (r : OGMR.ParamRange),
                      r ∈ (lex.concepts c).params → r.valid = true) ∧
                    (∀ (c : Fin nC),
                        (List.filterMap
                            (fun p => if p.name.isEmpty = true then none else some p.name)
                            (lex.concepts c).params).Nodup) ∧
                      (∀ (e : OGMR.ConvEdge nM Rat),
                          e ∈ lex.converts → OGMR.ValidEdge e) ∧
                        OGMR.IsValidValuation lex.converts (OGMR.bf lex.converts nM)
```

```lean
theorem OGMR.ParamRange.clamp_contains :
  ∀ (r : OGMR.ParamRange) (v : Rat), r.valid = true → r.contains (r.clamp v)
```

```lean
theorem OGMR.ParamRange.clamp_eq_of_contains :
  ∀ (r : OGMR.ParamRange) (v : Rat), r.contains v → r.clamp v = v
```

```lean
theorem OGMR.ParamRange.clamp_idempotent :
  ∀ (r : OGMR.ParamRange) (v : Rat), r.valid = true → r.clamp (r.clamp v) = r.clamp v
```

```lean
theorem OGMR.validConvEdgeParams_iff :
  ∀ {nM : Nat} (e : OGMR.ConvEdge nM Rat),
    OGMR.validConvEdgeParams e.rate e.loss = true ↔ OGMR.ValidEdge e
```

</details>

<a id="proof-lexicon_no_arb"></a>
#### No-Arbitrage and Lyapunov Conversion Laws

**Primary Lean 4 Declaration**: `OGMR.theorem2_no_arbitrage_iff` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Bellman-Ford No-Arbitrage Decidability | `OGMR.validateConversions_iff` |
| Multi-Hop Lyapunov Monotonicity | `OGMR.theorem2_multihop_lyapunov_monotone` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.theorem2_no_arbitrage_iff</code> + 2 property theorems)</summary>

```lean
theorem OGMR.theorem2_no_arbitrage_iff :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {n : Nat}
    (edges : List (OGMR.ConvEdge n α)),
    (∀ (e : OGMR.ConvEdge n α), e ∈ edges → OGMR.ValidEdge e) →
      ((∃ val, OGMR.IsValidValuation edges val) ↔
        ∀ {s : Fin n} (c : OGMR.Walk edges s s),
          OGMR.LinearOrderedField.le (OGMR.walkGain c) OGMR.LinearOrderedField.one)
```

```lean
theorem OGMR.validateConversions_iff :
  ∀ {nM : Nat} (edges : List (OGMR.ConvEdge nM Rat)),
    OGMR.validateConversions edges = true ↔
      (∀ (e : OGMR.ConvEdge nM Rat), e ∈ edges → OGMR.ValidEdge e) ∧
        ∃ val, OGMR.IsValidValuation edges val
```

```lean
theorem OGMR.theorem2_multihop_lyapunov_monotone :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {n : Nat}
    {edges : List (OGMR.ConvEdge n α)} {val : Fin n → α},
    OGMR.IsValidValuation edges val →
      ∀ {s t : Fin n} (p : OGMR.Walk edges s t) (mu : α),
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero mu →
          (∀ (e : OGMR.ConvEdge n α), e ∈ edges → OGMR.ValidEdge e) →
            OGMR.LinearOrderedField.le
              (OGMR.LinearOrderedField.add (OGMR.hopWasteVal val p mu)
                (OGMR.LinearOrderedField.mul (val t) (OGMR.hopFinalMu p mu)))
              (OGMR.LinearOrderedField.mul (val s) mu)
```

</details>

<a id="proof-lexicon_apsp"></a>
#### Canonical Optimal All-Pairs Conversion Paths

**Primary Lean 4 Declaration**: `OGMR.compileApsp_canonical_optimal_and_invariant` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Zero-Hop Self-Conversion Identity | `OGMR.compileApsp_self_identity` |
| Positivity of Optimal Path Rates | `OGMR.CompiledLexicon.route_rateProd_pos` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.compileApsp_canonical_optimal_and_invariant</code> + 2 property theorems)</summary>

```lean
theorem OGMR.compileApsp_canonical_optimal_and_invariant :
  ∀ {nM : Nat} (edges : List (OGMR.ConvEdge nM Rat)),
    OGMR.validateConversions edges = true →
      (∀ (u v : Fin nM),
          ((OGMR.compileApsp edges u v).isSome = true ↔ Nonempty (OGMR.Walk edges u v)) ∧
            ∀ (w : OGMR.Walk edges u v),
              ∃ rt,
                OGMR.compileApsp edges u v = some rt ∧
                  OGMR.routeBetter (OGMR.routeOfWalk w) rt = false) ∧
        (∀ {u v : Fin nM} (w1 w2 : OGMR.Walk edges u v),
            (∀ (w : OGMR.Walk edges u v),
                OGMR.routeBetter (OGMR.routeOfWalk w) (OGMR.routeOfWalk w1) = false) →
              (∀ (w : OGMR.Walk edges u v),
                  OGMR.routeBetter (OGMR.routeOfWalk w) (OGMR.routeOfWalk w2) = false) →
                OGMR.routeOfWalk w1 = OGMR.routeOfWalk w2) ∧
          (∀ (u : Fin nM),
              OGMR.compileApsp edges u u =
                some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] }) ∧
            ∀ (edges2 : List (OGMR.ConvEdge nM Rat)),
              edges.Perm edges2 →
                OGMR.validateConversions edges2 = true ∧
                  OGMR.compileApsp edges = OGMR.compileApsp edges2
```

```lean
theorem OGMR.compileApsp_self_identity :
  ∀ {nM : Nat} (edges : List (OGMR.ConvEdge nM Rat)),
    OGMR.validateConversions edges = true →
      ∀ (u : Fin nM),
        OGMR.compileApsp edges u u =
          some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] }
```

```lean
theorem OGMR.CompiledLexicon.route_rateProd_pos :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC) (u v : Fin nM)
    (rt : OGMR.ConvRoute nM), clex.routes u v = some rt → 0 < rt.rateProd
```

</details>

<a id="proof-conduit_skorokhod"></a>
#### Continuous-Time Skorokhod Reflection Conduit

**Primary Lean 4 Declaration**: `OGMR.Theory.IsSkorokhodSolution` (structure)

| Property | Lean 4 Theorem |
|---|---|
| Uniqueness and Capacity Monotonicity | `OGMR.Theory.continuous_skorokhod_unique_and_monotone` |
| Closed-Form Constant-Inflow Trajectory | `OGMR.Theory.continuous_skorokhod_const_inflow_closed_form` |

<details>
<summary>Lean 4 Signatures (structure <code>OGMR.Theory.IsSkorokhodSolution</code> + 2 property theorems)</summary>

```lean
structure OGMR.Theory.IsSkorokhodSolution {α : Type} [F : OGMR.LinearOrderedField α] (Q0 : α) (Ain : OGMR.Theory.CumulativeFlux α) (B : OGMR.Bandwidth α) (Q : α → α) (Φ : OGMR.Theory.CumulativeFlux α) where
  conservation : ∀ {t : α},
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
        OGMR.LinearOrderedField.add (Q t) (Φ.val t) =
          OGMR.LinearOrderedField.add Q0 (Ain.val t)
  bufNonneg : ∀ {t : α},
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero (Q t)
  rateBound : OGMR.Theory.RateBounded Φ B
  maximal : ∀ (Ψ : OGMR.Theory.CumulativeFlux α),
      OGMR.Theory.RateBounded Ψ B →
        (∀ {t : α},
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
              OGMR.LinearOrderedField.le (Ψ.val t)
                (OGMR.LinearOrderedField.add Q0 (Ain.val t))) →
          ∀ {t : α},
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
              OGMR.LinearOrderedField.le (Ψ.val t) (Φ.val t)
```

```lean
theorem OGMR.Theory.continuous_skorokhod_unique_and_monotone :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 : α)
    (Ain : OGMR.Theory.CumulativeFlux α),
    (∀ (B : OGMR.Bandwidth α) (Q1 Q2 : α → α) (Φ1 Φ2 : OGMR.Theory.CumulativeFlux α),
        OGMR.Theory.IsSkorokhodSolution Q0 Ain B Q1 Φ1 →
          OGMR.Theory.IsSkorokhodSolution Q0 Ain B Q2 Φ2 →
            ∀ {t : α},
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
                Φ1.val t = Φ2.val t ∧ Q1 t = Q2 t) ∧
      ∀ (B1 B2 : OGMR.Bandwidth α) (Q1 Q2 : α → α) (Φ1 Φ2 : OGMR.Theory.CumulativeFlux α),
        B1.le B2 →
          OGMR.Theory.IsSkorokhodSolution Q0 Ain B1 Q1 Φ1 →
            OGMR.Theory.IsSkorokhodSolution Q0 Ain B2 Q2 Φ2 →
              ∀ {t : α},
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
                  OGMR.LinearOrderedField.le (Φ1.val t) (Φ2.val t) ∧
                    OGMR.LinearOrderedField.le (Q2 t) (Q1 t)
```

```lean
theorem OGMR.Theory.continuous_skorokhod_const_inflow_closed_form :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 I b : α)
    (hQ0 : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0)
    (hI : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I)
    (hb : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b),
    have Ain := OGMR.Theory.constInflowFlux I hI;
    have Φ := OGMR.Theory.constSkorokhodOut Q0 I b hQ0 hI hb;
    have Q := fun t =>
      OGMR.LinearOrderedField.sub
        (OGMR.LinearOrderedField.add Q0 (OGMR.LinearOrderedField.mul I t)) (Φ.val t);
    OGMR.Theory.IsSkorokhodSolution Q0 Ain (OGMR.Bandwidth.finite b) Q Φ
```

</details>

<a id="proof-lif_semigroup"></a>
#### Exponential Decay Semigroup and LIF Dynamics

**Primary Lean 4 Declaration**: `OGMR.ExpSemigroup` (class)

| Property | Lean 4 Theorem |
|---|---|
| LIF Conservation, Semigroup Law, and Ceiling | `OGMR.Theory.continuous_lif_properties` |
| First-Passage Uniqueness and Threshold Split | `OGMR.Theory.continuous_lif_threshold_split` |

<details>
<summary>Lean 4 Signatures (class <code>OGMR.ExpSemigroup</code> + 2 property theorems)</summary>

```lean
class OGMR.ExpSemigroup (α : Type) [F : OGMR.LinearOrderedField α] where
  decay : α → α
  decay_zero : OGMR.ExpSemigroup.decay OGMR.LinearOrderedField.zero =
      OGMR.LinearOrderedField.one
  decay_add : ∀ (x y : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero y →
          OGMR.ExpSemigroup.decay (OGMR.LinearOrderedField.add x y) =
            OGMR.LinearOrderedField.mul (OGMR.ExpSemigroup.decay x)
              (OGMR.ExpSemigroup.decay y)
  decay_pos : ∀ (x : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.flt OGMR.LinearOrderedField.zero (OGMR.ExpSemigroup.decay x)
  decay_mul_taylor3_le_one : ∀ (x : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.LinearOrderedField.le
          (OGMR.LinearOrderedField.mul (OGMR.ExpSemigroup.decay x)
            (OGMR.expTaylor3 x))
          OGMR.LinearOrderedField.one
  one_sub_decay_mul_taylor3 : ∀ (x : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.LinearOrderedField.le
          (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one
            (OGMR.LinearOrderedField.mul (OGMR.ExpSemigroup.decay x)
              (OGMR.expTaylor3 x)))
          (OGMR.fdiv
            (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.mul x x)
              (OGMR.LinearOrderedField.mul x x))
            (OGMR.natCast 24))
```

```lean
theorem OGMR.Theory.continuous_lif_properties :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α]
    (gamma I A0 t1 t2 : α),
    OGMR.flt OGMR.LinearOrderedField.zero gamma →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t1 →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t2 →
          OGMR.LinearOrderedField.add (OGMR.Theory.contLifState gamma I A0 t1)
                (OGMR.Theory.contLifLeak gamma I A0 t1) =
              OGMR.LinearOrderedField.add A0 (OGMR.LinearOrderedField.mul I t1) ∧
            OGMR.Theory.contLifState gamma I (OGMR.Theory.contLifState gamma I A0 t1) t2 =
                OGMR.Theory.contLifState gamma I A0 (OGMR.LinearOrderedField.add t1 t2) ∧
              OGMR.LinearOrderedField.add (OGMR.Theory.contLifLeak gamma I A0 t1)
                    (OGMR.Theory.contLifLeak gamma I
                      (OGMR.Theory.contLifState gamma I A0 t1) t2) =
                  OGMR.Theory.contLifLeak gamma I A0 (OGMR.LinearOrderedField.add t1 t2) ∧
                (OGMR.LinearOrderedField.le A0 (OGMR.fdiv I gamma) →
                  OGMR.LinearOrderedField.le (OGMR.Theory.contLifState gamma I A0 t1)
                    (OGMR.fdiv I gamma))
```

```lean
theorem OGMR.Theory.continuous_lif_threshold_split :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α]
    (gamma I A0 Theta tau0 delta : α),
    OGMR.Theory.contLifState gamma I A0 tau0 = Theta →
      have leak1 := OGMR.Theory.contLifLeak gamma I A0 tau0;
      have Aend := OGMR.Theory.contLifState gamma I OGMR.LinearOrderedField.zero delta;
      have leak2 := OGMR.Theory.contLifLeak gamma I OGMR.LinearOrderedField.zero delta;
      OGMR.LinearOrderedField.add
            (OGMR.LinearOrderedField.add (OGMR.LinearOrderedField.add leak1 Theta) leak2)
            Aend =
          OGMR.LinearOrderedField.add A0
            (OGMR.LinearOrderedField.mul I (OGMR.LinearOrderedField.add tau0 delta)) ∧
        (OGMR.flt OGMR.LinearOrderedField.zero gamma →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero A0 →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero tau0 →
                  OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero leak1 ∧
                    (OGMR.flt OGMR.LinearOrderedField.zero I →
                      OGMR.LinearOrderedField.le
                        (OGMR.fdiv (OGMR.LinearOrderedField.sub Theta A0) I) tau0)) ∧
          (OGMR.flt OGMR.LinearOrderedField.zero gamma →
            OGMR.flt A0 (OGMR.fdiv I gamma) →
              ∀ (tau1 tau2 : α),
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero tau1 →
                  OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero tau2 →
                    OGMR.Theory.contLifState gamma I A0 tau1 = Theta →
                      OGMR.Theory.contLifState gamma I A0 tau2 = Theta → tau1 = tau2)
```

</details>

<a id="proof-boundary_op"></a>
#### Control-Volume 3-Exit Boundary Operator

**Primary Lean 4 Declaration**: `OGMR.controlVolumeStep` (def)

| Property | Lean 4 Theorem |
|---|---|
| Control-Volume Conservation Identity | `OGMR.controlVolume_conservation` |
| Zero-Discharge Hold Sealing | `OGMR.controlVolume_hold_sealing` |
| Zero-Discharge Closure Unsealing | `OGMR.controlVolume_close_unsealing` |
| Feasible-Domain Projection of the Boundary Operator | `OGMR.controlVolume_adversarial_safety` |
| 1-Homogeneity Under Scalar Rescaling | `OGMR.controlVolume_scale_homogeneous` |
| Capacity Continuity and Lipschitz Stability | `OGMR.theorem1_capacity_continuity_and_lipschitz` |

<details>
<summary>Lean 4 Signatures (def <code>OGMR.controlVolumeStep</code> + 6 property theorems)</summary>

```lean
def OGMR.controlVolumeStep :
  {α : Type} →
    [F : OGMR.LinearOrderedField α] →
      α → α → α → α → List α → Bool → OGMR.ChannelStepOut α
```

```lean
theorem OGMR.controlVolume_conservation :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q w_flow dq consumed : α) (gains : List α)
    (closing : Bool),
    have out := OGMR.controlVolumeStep Q w_flow dq consumed gains closing;
    OGMR.LinearOrderedField.add
        (OGMR.LinearOrderedField.add
          (OGMR.LinearOrderedField.add (OGMR.LinearOrderedField.add out.mu_flow consumed)
            (OGMR.sumList out.mu_matches))
          out.mu_rest)
        out.q_next =
      Q
```

```lean
theorem OGMR.controlVolume_hold_sealing :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q w_flow : α) (gains : List α),
    have out :=
      OGMR.controlVolumeStep Q w_flow OGMR.LinearOrderedField.zero
        OGMR.LinearOrderedField.zero gains false;
    out.dq = OGMR.LinearOrderedField.zero ∧
      out.mu_flow = OGMR.LinearOrderedField.zero ∧
        out.budget = OGMR.LinearOrderedField.zero ∧
          out.r_slice = OGMR.LinearOrderedField.zero ∧
            out.q_after = Q ∧
              out.q_next = Q ∧
                OGMR.sumList out.mu_matches = OGMR.LinearOrderedField.zero ∧
                  out.mu_rest = OGMR.LinearOrderedField.zero
```

```lean
theorem OGMR.controlVolume_close_unsealing :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q w_flow : α) (gains : List α),
    have out :=
      OGMR.controlVolumeStep Q w_flow OGMR.LinearOrderedField.zero
        OGMR.LinearOrderedField.zero gains true;
    out.dq = OGMR.LinearOrderedField.zero ∧
      out.mu_flow = OGMR.LinearOrderedField.zero ∧
        out.budget = OGMR.LinearOrderedField.zero ∧
          out.r_slice = OGMR.LinearOrderedField.zero ∧
            out.q_after = Q ∧
              out.q_next = OGMR.LinearOrderedField.zero ∧
                OGMR.LinearOrderedField.add (OGMR.sumList out.mu_matches) out.mu_rest = Q
```

```lean
theorem OGMR.controlVolume_adversarial_safety :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q rawWFlow rawDq rawConsumed : α)
    (rawGains : List α) (closing : Bool),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q →
      have res :=
        OGMR.sanitizedControlVolumeStep Q rawWFlow rawDq rawConsumed rawGains closing;
      have out := res.fst;
      have dq' := res.snd.fst;
      have c' := res.snd.snd;
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dq' ∧
        OGMR.LinearOrderedField.le dq' Q ∧
          out.dq = dq' ∧
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_flow ∧
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero c' ∧
                OGMR.LinearOrderedField.le c' out.budget ∧
                  (∀ (m : α),
                      m ∈ out.mu_matches →
                        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero m) ∧
                    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_rest ∧
                      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.q_next ∧
                        OGMR.LinearOrderedField.add
                              (OGMR.LinearOrderedField.add
                                (OGMR.LinearOrderedField.add
                                  (OGMR.LinearOrderedField.add out.mu_flow c')
                                  (OGMR.sumList out.mu_matches))
                                out.mu_rest)
                              out.q_next =
                            Q ∧
                          (closing = false →
                              out.q_next = out.q_after ∧
                                OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add out.mu_flow c')
                                        (OGMR.sumList out.mu_matches))
                                      out.mu_rest =
                                    dq' ∧
                                  OGMR.LinearOrderedField.le
                                    (OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add out.mu_flow c')
                                        (OGMR.sumList out.mu_matches))
                                      out.mu_rest)
                                    Q) ∧
                            (closing = true → out.q_next = OGMR.LinearOrderedField.zero)
```

```lean
theorem OGMR.controlVolume_scale_homogeneous :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (lam Q w_flow dq consumed : α)
    (gains : List α) (closing : Bool),
    have out := OGMR.controlVolumeStep Q w_flow dq consumed gains closing;
    have outS :=
      OGMR.controlVolumeStep (OGMR.LinearOrderedField.mul lam Q) w_flow
        (OGMR.LinearOrderedField.mul lam dq) (OGMR.LinearOrderedField.mul lam consumed)
        gains closing;
    outS.dq = OGMR.LinearOrderedField.mul lam out.dq ∧
      outS.q_after = OGMR.LinearOrderedField.mul lam out.q_after ∧
        outS.mu_flow = OGMR.LinearOrderedField.mul lam out.mu_flow ∧
          outS.budget = OGMR.LinearOrderedField.mul lam out.budget ∧
            outS.r_slice = OGMR.LinearOrderedField.mul lam out.r_slice ∧
              outS.mu_matches =
                  List.map (fun x => OGMR.LinearOrderedField.mul lam x) out.mu_matches ∧
                outS.mu_rest = OGMR.LinearOrderedField.mul lam out.mu_rest ∧
                  outS.q_next = OGMR.LinearOrderedField.mul lam out.q_next
```

```lean
theorem OGMR.theorem1_capacity_continuity_and_lipschitz :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt w_flow consumed : α) (gains : List α)
    (b b₁ b₂ : α) (closing : Bool),
    (OGMR.LinearOrderedField.le Q (OGMR.LinearOrderedField.mul b dt) →
        OGMR.channelStep Q dt w_flow consumed gains (OGMR.Bandwidth.finite b) closing =
          OGMR.channelStep Q dt w_flow consumed gains OGMR.Bandwidth.infinite closing) ∧
      (OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
        OGMR.LinearOrderedField.le b₁ b₂ →
          OGMR.LinearOrderedField.le (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₁))
              (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₂)) ∧
            OGMR.LinearOrderedField.le
              (OGMR.LinearOrderedField.sub (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₂))
                (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₁)))
              (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.sub b₂ b₁) dt))
```

</details>

<a id="proof-boundary_thermo"></a>
#### Continuous Open-System Thermodynamic Law

**Primary Lean 4 Declaration**: `OGMR.Theory.continuous_global_lyapunov_bound` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Theory.continuous_global_lyapunov_bound</code>)</summary>

```lean
theorem OGMR.Theory.continuous_global_lyapunov_bound :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {nM : Nat}
    (bal : OGMR.Theory.ContinuousOpenBalance nM α) (V : Fin nM → α) (t : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
      OGMR.LinearOrderedField.le
          (OGMR.Theory.sumFin fun m => OGMR.LinearOrderedField.mul (V m) (bal.convIn m t))
          (OGMR.Theory.sumFin fun m =>
            OGMR.LinearOrderedField.mul (V m) (bal.convOut m t)) →
        OGMR.LinearOrderedField.le
          (OGMR.Theory.sumFin fun m =>
            OGMR.LinearOrderedField.mul (V m)
              (OGMR.LinearOrderedField.add
                (OGMR.LinearOrderedField.add (bal.absorbed m t) (bal.held m t))
                (bal.diss m t)))
          (OGMR.Theory.sumFin fun m => OGMR.LinearOrderedField.mul (V m) (bal.inflow m t))
```

</details>

<a id="proof-bridge_conduit"></a>
#### Exact Skorokhod Sampling and Inflow Convergence

**Primary Lean 4 Declaration**: `OGMR.Theory.bridge_skorokhod_refill_then_slice_exact` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Time-Varying Inflow Discretization Bound | `OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.Theory.bridge_skorokhod_refill_then_slice_exact</code> + 1 property theorem)</summary>

```lean
theorem OGMR.Theory.bridge_skorokhod_refill_then_slice_exact :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 I b dt₁ dt₂ : α)
    (hQ0 : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0)
    (hI : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I)
    (hb : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
        have Φc := OGMR.Theory.constSkorokhodOut Q0 I b hQ0 hI hb;
        have Q1in := OGMR.LinearOrderedField.add Q0 (OGMR.LinearOrderedField.mul I dt₁);
        have dq1 := OGMR.sliceQty Q1in dt₁ (OGMR.Bandwidth.finite b);
        have q1 := OGMR.LinearOrderedField.sub Q1in dq1;
        have Q2in := OGMR.LinearOrderedField.add q1 (OGMR.LinearOrderedField.mul I dt₂);
        have dq2 := OGMR.sliceQty Q2in dt₂ (OGMR.Bandwidth.finite b);
        have q2 := OGMR.LinearOrderedField.sub Q2in dq2;
        have QTin :=
          OGMR.LinearOrderedField.add Q0
            (OGMR.LinearOrderedField.mul I (OGMR.LinearOrderedField.add dt₁ dt₂));
        have dqTot :=
          OGMR.sliceQty QTin (OGMR.LinearOrderedField.add dt₁ dt₂)
            (OGMR.Bandwidth.finite b);
        have qTot := OGMR.LinearOrderedField.sub QTin dqTot;
        dq1 = Φc.val dt₁ ∧
          dqTot = Φc.val (OGMR.LinearOrderedField.add dt₁ dt₂) ∧
            OGMR.LinearOrderedField.add dq1 dq2 = dqTot ∧ q2 = qTot
```

```lean
theorem OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 b dt Imin Imax : α)
    (Ain : OGMR.Theory.CumulativeFlux α) (Q : α → α) (Φ : OGMR.Theory.CumulativeFlux α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Imin →
            (∀ {t : α},
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
                  OGMR.LinearOrderedField.le t dt →
                    OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.mul Imin t)
                        (Ain.val t) ∧
                      OGMR.LinearOrderedField.le (Ain.val t)
                        (OGMR.LinearOrderedField.mul Imax t)) →
              OGMR.Theory.IsSkorokhodSolution Q0 Ain (OGMR.Bandwidth.finite b) Q Φ →
                have Φdisc :=
                  OGMR.sliceQty (OGMR.LinearOrderedField.add Q0 (Ain.val dt)) dt
                    (OGMR.Bandwidth.finite b);
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero
                    (OGMR.LinearOrderedField.sub Φdisc (Φ.val dt)) ∧
                  OGMR.LinearOrderedField.le
                    (OGMR.LinearOrderedField.sub Φdisc (Φ.val dt))
                    (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.sub Imax Imin)
                      dt)
```

</details>

<a id="proof-bridge_lif"></a>
#### LIF Sampling and Padé [0/3] Error

**Primary Lean 4 Declaration**: `OGMR.Theory.bridge_lif_exact_semigroup` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Padé [0/3] Local Error and Damping | `OGMR.Theory.bridge_pade03_local_error_and_damping` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.Theory.bridge_lif_exact_semigroup</code> + 1 property theorem)</summary>

```lean
theorem OGMR.Theory.bridge_lif_exact_semigroup :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α]
    (gamma I A0 dt₁ dt₂ : α),
    OGMR.flt OGMR.LinearOrderedField.zero gamma →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
          have a1 := OGMR.ExpSemigroup.decay (OGMR.LinearOrderedField.mul gamma dt₁);
          have a2 := OGMR.ExpSemigroup.decay (OGMR.LinearOrderedField.mul gamma dt₂);
          have A1 := OGMR.Theory.lifNext gamma I A0 a1;
          have A2 := OGMR.Theory.lifNext gamma I A1 a2;
          have L1 := OGMR.Theory.lifLeak gamma I A0 dt₁ a1;
          have L2 := OGMR.Theory.lifLeak gamma I A1 dt₂ a2;
          A1 = OGMR.Theory.contLifState gamma I A0 dt₁ ∧
            A2 =
                OGMR.Theory.contLifState gamma I A0
                  (OGMR.LinearOrderedField.add dt₁ dt₂) ∧
              OGMR.LinearOrderedField.add L1 L2 =
                OGMR.Theory.contLifLeak gamma I A0 (OGMR.LinearOrderedField.add dt₁ dt₂)
```

```lean
theorem OGMR.Theory.bridge_pade03_local_error_and_damping :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α] (x : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero
          (OGMR.LinearOrderedField.sub (OGMR.Theory.pade03AlphaField x)
            (OGMR.ExpSemigroup.decay x)) ∧
        OGMR.LinearOrderedField.le
            (OGMR.LinearOrderedField.sub (OGMR.Theory.pade03AlphaField x)
              (OGMR.ExpSemigroup.decay x))
            (OGMR.fdiv
              (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.mul x x)
                (OGMR.LinearOrderedField.mul x x))
              (OGMR.natCast 24)) ∧
          (∀ (gamma dt I A0 d : α),
              OGMR.flt OGMR.LinearOrderedField.zero gamma →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
                  OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero d →
                    OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.neg d)
                        (OGMR.LinearOrderedField.sub A0 (OGMR.fdiv I gamma)) →
                      OGMR.LinearOrderedField.le
                          (OGMR.LinearOrderedField.sub A0 (OGMR.fdiv I gamma)) d →
                        have gdt := OGMR.LinearOrderedField.mul gamma dt;
                        have err :=
                          OGMR.LinearOrderedField.mul
                            (OGMR.fdiv
                              (OGMR.LinearOrderedField.mul
                                (OGMR.LinearOrderedField.mul gdt gdt)
                                (OGMR.LinearOrderedField.mul gdt gdt))
                              (OGMR.natCast 24))
                            d;
                        have diff :=
                          OGMR.LinearOrderedField.sub
                            (OGMR.Theory.lifNext gamma I A0
                              (OGMR.Theory.pade03AlphaField gdt))
                            (OGMR.Theory.contLifState gamma I A0 dt);
                        OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.neg err)
                            diff ∧
                          OGMR.LinearOrderedField.le diff err) ∧
            (OGMR.flt OGMR.LinearOrderedField.zero x →
              OGMR.flt OGMR.LinearOrderedField.zero (OGMR.Theory.pade03AlphaField x) ∧
                OGMR.flt (OGMR.Theory.pade03AlphaField x)
                    (OGMR.fdiv OGMR.LinearOrderedField.one
                      (OGMR.LinearOrderedField.add OGMR.LinearOrderedField.one x)) ∧
                  OGMR.Theory.pade03BetaField x =
                      OGMR.fdiv
                        (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one
                          (OGMR.Theory.pade03AlphaField x))
                        x ∧
                    OGMR.flt OGMR.LinearOrderedField.zero
                        (OGMR.Theory.pade03BetaField x) ∧
                      OGMR.LinearOrderedField.le (OGMR.Theory.pade03BetaField x)
                        OGMR.LinearOrderedField.one)
```

</details>

<a id="proof-bridge_collision"></a>
#### Collision-Close Discretization Bound

**Primary Lean 4 Declaration**: `OGMR.Theory.bridge_collision_close_discretization_bound` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Theory.bridge_collision_close_discretization_bound</code>)</summary>

```lean
theorem OGMR.Theory.bridge_collision_close_discretization_bound :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q b dt w_flow consumed : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
          OGMR.LinearOrderedField.le w_flow OGMR.LinearOrderedField.one →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero consumed →
              OGMR.LinearOrderedField.le consumed
                  (OGMR.LinearOrderedField.mul
                    (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one w_flow)
                    (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b))) →
                have out :=
                  OGMR.channelStep Q dt w_flow consumed [OGMR.LinearOrderedField.one]
                    (OGMR.Bandwidth.finite b) true;
                have P := OGMR.LinearOrderedField.add out.r_slice out.q_after;
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero
                    (OGMR.LinearOrderedField.sub P out.q_after) ∧
                  OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.sub P out.q_after)
                    (OGMR.LinearOrderedField.mul
                      (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one w_flow)
                      (OGMR.LinearOrderedField.mul b dt))
```

</details>

### 3.2 Tier 1 — Runtime Semantics (`runtime.md`)

<a id="proof-core_surface_graph"></a>
#### Surface Flow Graph and Static Validation

**Primary Lean 4 Declaration**: `OGMR.FlowGraph` (structure)

| Property | Lean 4 Theorem |
|---|---|
| Rejection of Non-Positive Internal Bandwidth | `OGMR.validatePattern_rejects_nonpos_bandwidth` |
| Parameter Arity and Measure Whitelists | `OGMR.validatePattern_node_contracts_sound` |
| Contractive Zero-Latency Subgraph | `OGMR.validateGraph_zeroLatencyCycles_contractive` |

<details>
<summary>Lean 4 Signatures (structure <code>OGMR.FlowGraph</code> + 3 property theorems)</summary>

```lean
structure OGMR.FlowGraph (nM : Nat) (nC : Nat) (nV : Nat) where
  nodes : Fin nV → OGMR.NodeDef nM nC
  edges : List (OGMR.EdgeDef nV)
```

```lean
theorem OGMR.validatePattern_rejects_nonpos_bandwidth :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (e : OGMR.EdgeDef nV),
    e ∈ g.edges →
      ∀ (b : Rat),
        e.bandwidth = OGMR.Bandwidth.finite b →
          b ≤ 0 → OGMR.validatePattern clex g = false ∧ OGMR.validateGraph clex g = false
```

```lean
theorem OGMR.validatePattern_node_contracts_sound :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validatePattern clex g = true →
      ∀ (v : Fin nV),
        0 ≤ (g.nodes v).threshold ∧
          0 ≤ (g.nodes v).leak ∧
            ((g.nodes v).conceptId = none → (g.nodes v).params = []) ∧
              ∀ (c : Fin nC),
                (g.nodes v).conceptId = some c →
                  (g.nodes v).params.length = (clex.lexicon.concepts c).params.length ∧
                    (clex.lexicon.concepts c).acceptsMeasure (g.nodes v).measure = true
```

```lean
theorem OGMR.validateGraph_zeroLatencyCycles_contractive :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    (OGMR.validateGraph clex g = true →
        ∀ {u : Fin nV} (c : OGMR.ZeroWalk clex g u u),
          1 ≤ OGMR.zeroWalkLen c → OGMR.zeroWalkGain c < 1) ∧
      ((∀ (u : Fin nV), OGMR.rule4Reach (OGMR.rule4ZeroEdges clex g) u u = false) →
        OGMR.validateRule4ZeroLatencyCycles clex g = true ∧
          ∀ (u v : Fin nV) (w : OGMR.DirWalk (OGMR.rule4ZeroEdges clex g) u v),
            OGMR.dirWalkLen w < nV)
```

</details>

<a id="proof-core_ir_lowering"></a>
#### Three-Variant Core IR and Lowering

**Primary Lean 4 Declaration**: `OGMR.CoreNode` (inductive)

| Property | Lean 4 Theorem |
|---|---|
| Well-Typed Lowering and Sub-Markovian Weights | `OGMR.lowerGraph_wellTyped` |
| Zero-Threshold Lowering to Stateless Router | `OGMR.lowerGraph_zero_threshold_is_router` |
| Isomorphism-Equivariant Automatic IN Entry Order | `OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant` |
| Lowering Under Parallel Infinite-Bandwidth Subdivision | `OGMR.lowerGraph_parallel_inf_merge` |

<details>
<summary>Lean 4 Signatures (inductive <code>OGMR.CoreNode</code> + 4 property theorems)</summary>

```lean
inductive OGMR.CoreNode (nM : Nat) (nC : Nat) : Type where
  | router : Fin nM → OGMR.CoreNode nM nC
  | lif : Fin nM → Rat → Rat → OGMR.CoreNode nM nC
  | worldOut : Fin nM → Fin nC → List Rat → OGMR.Bandwidth Rat → OGMR.CoreNode nM nC
```

```lean
theorem OGMR.lowerGraph_wellTyped :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      OGMR.CoreGraphWellTyped clex (OGMR.lowerGraph clex g)
```

```lean
theorem OGMR.lowerGraph_zero_threshold_is_router :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (v : Fin nV),
    (g.nodes v).conceptId = none →
      (g.nodes v).threshold = 0 →
        (OGMR.lowerGraph clex g).nodes ⟨↑v, ⋯⟩ = OGMR.CoreNode.router (g.nodes v).measure
```

```lean
theorem OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g1 g2 : OGMR.FlowGraph nM nC nV)
    (π : Fin nV → Fin nV),
    OGMR.FlowGraphIso g1 g2 π →
      (List.map (OGMR.topoSig clex g1 nV) (OGMR.autoInNodes g1)).Nodup →
        OGMR.canonicalAutoInNodes clex g2 =
            List.map π (OGMR.canonicalAutoInNodes clex g1) ∧
          List.map (fun x => x.measure) (OGMR.lowerGraph clex g2).inEntries =
              List.map (fun x => x.measure) (OGMR.lowerGraph clex g1).inEntries ∧
            ∀ {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w0 : W)
              (initLocus : Locus) (tag runId : Nat),
              List.map (fun x => x.measureId)
                    (OGMR.vrEnsureInEntriesOpened adp
                          (OGMR.createRunCore (OGMR.lowerGraph clex g2) w0 initLocus tag
                            runId)).run.inChannels =
                  List.map (fun x => x.measure) (OGMR.lowerGraph clex g2).inEntries ∧
                List.map (fun x => x.measureId)
                    (OGMR.vrEnsureInEntriesOpened adp
                          (OGMR.createRunCore (OGMR.lowerGraph clex g2) w0 initLocus tag
                            runId)).run.inChannels =
                  List.map (fun x => x.measureId)
                    (OGMR.vrEnsureInEntriesOpened adp
                          (OGMR.createRunCore (OGMR.lowerGraph clex g1) w0 initLocus tag
                            runId)).run.inChannels
```

```lean
theorem OGMR.lowerGraph_parallel_inf_merge :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (pre post : List (OGMR.EdgeDef nV)) (u v : Fin nV) (ex : Option OGMR.ExitKind)
    (w : Rat) (ws : List Rat),
    have edge := fun a => { fromNode := u, toNode := v, exit := ex, weight := a };
    have split :=
      { nodes := g.nodes, edges := pre ++ edge w :: (List.map edge ws ++ post) };
    have single := { nodes := g.nodes, edges := pre ++ edge (w + ws.sum) :: post };
    OGMR.lowerIntEdges split = OGMR.lowerIntEdges single ∧
      (OGMR.canonicalAutoInNodes clex split = OGMR.canonicalAutoInNodes clex single →
        OGMR.lowerGraph clex split = OGMR.lowerGraph clex single)
```

</details>

<a id="proof-core_topo_bw"></a>
#### Transitive Topological Bandwidth

**Primary Lean 4 Declaration**: `OGMR.topoInBandwidth` (def)

| Property | Lean 4 Theorem |
|---|---|
| Topological Bandwidth Bounds and Clamped Parameters | `OGMR.lowerGraph_topoBandwidth_and_clamped_params` |
| Fixed-Point Soundness and Router Splice Invariance | `OGMR.MetaTheorems.stateless_router_splice_topoB_invariant` |
| Parallel-Edge Linear Superposition | `OGMR.MetaTheorems.parallel_edge_superposition_equiv` |

<details>
<summary>Lean 4 Signatures (def <code>OGMR.topoInBandwidth</code> + 3 property theorems)</summary>

```lean
def OGMR.topoInBandwidth :
  {nM nC nV : Nat} →
    OGMR.CompiledLexicon nM nC → OGMR.FlowGraph nM nC nV → Fin nV → OGMR.Bandwidth Rat
```

```lean
theorem OGMR.lowerGraph_topoBandwidth_and_clamped_params :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      have cg := OGMR.lowerGraph clex g;
      (∀ (e : OGMR.InEntryDef nM (2 * nV)),
          e ∈ cg.inEntries → OGMR.validInternalBandwidth e.topoB = true) ∧
        ∀ (v : Fin (2 * nV)),
          match cg.nodes v with
          | OGMR.CoreNode.worldOut measure c ps tb =>
            OGMR.validTopoBandwidth tb = true ∧
              ps.length = (clex.lexicon.concepts c).params.length ∧
                ∀ (pr : Rat × OGMR.ParamRange),
                  pr ∈ ps.zip (clex.lexicon.concepts c).params → pr.snd.contains pr.fst
          | x => True
```

```lean
theorem OGMR.MetaTheorems.stateless_router_splice_topoB_invariant :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC),
    (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
        (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (OGMR.CoreEdge nCV)),
        (∀ (ce : OGMR.CoreEdge nCV), ce ∈ edges → ce.weight ≤ 1) →
          (∀ (ce : OGMR.CoreEdge nCV),
              ce ∈ edges → OGMR.validInternalBandwidth ce.bandwidth = true) →
            have D :=
              OGMR.coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges;
            (∀ (u : Fin nCV),
                OGMR.coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges D u =
                  D u) ∧
              (∀ (X : Fin nCV → OGMR.Bandwidth Rat),
                  (∀ (u : Fin nCV),
                      OGMR.bwLe (X u)
                        (OGMR.coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot
                          edges X u)) →
                    ∀ (u : Fin nCV), OGMR.bwLe (X u) (D u)) ∧
                ∀ (u : Fin nCV), OGMR.validInternalBandwidth (D u) = true) ∧
      (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
          (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (OGMR.CoreEdge nCV)),
          have activeRouters :=
            List.filter
              (fun u =>
                isRouter u && !isEntrySlot u &&
                  !(List.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))
                        edges).isEmpty)
              (List.finRange nCV);
          have S := OGMR.coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges;
          ((∀ (u : Fin nCV),
                u ∈ activeRouters →
                  OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u =
                    S u) →
              ∀ (u : Fin nCV),
                OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u =
                  S u) ∧
            (OGMR.activeRoutersAcyclic edges activeRouters = true ∧
                (activeRouters.all fun u =>
                    decide
                      (OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges
                          (OGMR.coreSupplyCap clex slotMeasure isRouter isEntrySlot edges
                            activeRouters.length)
                          u =
                        OGMR.coreSupplyCap clex slotMeasure isRouter isEntrySlot edges
                          activeRouters.length u)) =
                  true →
              (∀ (u : Fin nCV),
                  OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u =
                    S u) ∧
                ∀ (X : Fin nCV → OGMR.Bandwidth Rat),
                  (∀ (u : Fin nCV),
                      OGMR.bwLe (X u)
                        (OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot
                          edges X u)) →
                    ∀ (u : Fin nCV), OGMR.bwLe (X u) (S u))) ∧
        (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
            (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
            (edges : List (OGMR.CoreEdge nCV)) (u r v : Fin nCV)
            (e1 e2 : OGMR.CoreEdge nCV) (D S : Fin nCV → OGMR.Bandwidth Rat),
            (∀ (x : Fin nCV),
                OGMR.coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges D x =
                  D x) →
              (∀ (x : Fin nCV),
                  OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S x =
                    S x) →
                isRouter r = true →
                  isEntrySlot r = false →
                    slotMeasure u = slotMeasure r →
                      slotMeasure r = slotMeasure v →
                        e1.fromNode = u →
                          e1.weight = 1 →
                            e2.toNode = v →
                              e2.weight = 1 →
                                List.filter
                                      (fun ce =>
                                        decide (ce.fromNode = r ∧ 0 < ce.weight) &&
                                          if isWorldOutSlot r = true then
                                            decide (ce.exit = some OGMR.ExitKind.flow)
                                          else true)
                                      edges =
                                    [e2] →
                                  List.filter
                                        (fun ce => decide (ce.toNode = r ∧ 0 < ce.weight))
                                        edges =
                                      [e1] →
                                    have downV :=
                                      if isRouter v = true then D v
                                      else OGMR.Bandwidth.infinite;
                                    OGMR.bwMin e1.bandwidth (D r) =
                                        OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth)
                                          downV ∧
                                      OGMR.bwMin e2.bandwidth (S r) =
                                        OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth)
                                          (S u)) ∧
          (∀ {nV : Nat} (g : OGMR.FlowGraph nM nC nV) (v : Fin nV) (c : Fin nC),
              (g.nodes v).threshold > 0 →
                (g.nodes v).conceptId = some c →
                  have cg := OGMR.lowerGraph clex g;
                  have vLif := ⟨↑v, ⋯⟩;
                  have vOut := ⟨nV + ↑v, ⋯⟩;
                  cg.nodes vLif =
                      OGMR.CoreNode.lif (g.nodes v).measure (g.nodes v).threshold
                        (g.nodes v).leak ∧
                    (∃ tb,
                        cg.nodes vOut =
                          OGMR.CoreNode.worldOut (g.nodes v).measure c
                            (OGMR.clampParams (clex.lexicon.concepts c).params
                              (g.nodes v).params)
                            tb) ∧
                      ∃ eid,
                        List.filter (fun ce => decide (ce.toNode = vOut)) cg.edges =
                          [{ edgeId := eid, fromNode := vLif, toNode := vOut }]) ∧
            (∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (b1 b2 : OGMR.Bandwidth Rat),
                OGMR.validInternalBandwidth b1 = true →
                  OGMR.validInternalBandwidth b2 = true →
                    OGMR.topoInBandwidth clex
                          (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
                        OGMR.topoInBandwidth clex
                          (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2))
                          ⟨0, ⋯⟩ ∧
                      OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨2, ⋯⟩ =
                          OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.directBridgeGraph m c ps
                              (OGMR.bwMin b1 b2))
                            ⟨1, ⋯⟩ ∧
                        OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
                          OGMR.bwMin b1 b2) ∧
              (∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (theta gamma : Rat),
                  0 < theta →
                    ∀ (bIn : OGMR.Bandwidth Rat),
                      OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.combinedLifWorldOutGraph m c ps theta gamma
                              bIn)
                            ⟨0, ⋯⟩ =
                          OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.explicitLifWorldOutGraph m c ps theta gamma
                              bIn)
                            ⟨0, ⋯⟩ ∧
                        OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.combinedLifWorldOutGraph m c ps theta gamma
                              bIn)
                            ⟨1, ⋯⟩ =
                          OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.explicitLifWorldOutGraph m c ps theta gamma
                              bIn)
                            ⟨2, ⋯⟩) ∧
                OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                      (OGMR.MetaTheorems.cyclicSelfLoopGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ []) =
                    true ∧
                  OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                        (OGMR.MetaTheorems.cyclicSelfLoopSplicedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ []) =
                      true ∧
                    OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                          (OGMR.MetaTheorems.cyclicSelfLoopGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ [])
                          ⟨2, ⋯⟩ =
                        OGMR.Bandwidth.finite 1 ∧
                      OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                            (OGMR.MetaTheorems.cyclicSelfLoopSplicedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                              [])
                            ⟨3, ⋯⟩ =
                          OGMR.Bandwidth.finite 1 ∧
                        OGMR.topoInBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                              (OGMR.MetaTheorems.cyclicSelfLoopGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ [])
                              ⟨0, ⋯⟩ =
                            OGMR.Bandwidth.finite 1 ∧
                          OGMR.topoInBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                                (OGMR.MetaTheorems.cyclicSelfLoopSplicedGraph ⟨0, ⋯⟩
                                  ⟨0, ⋯⟩ [])
                                ⟨0, ⋯⟩ =
                              OGMR.Bandwidth.finite 1 ∧
                            OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                                  (OGMR.MetaTheorems.unfedCyclicRouterGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                    []) =
                                true ∧
                              OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                                    (OGMR.MetaTheorems.unfedCyclicRouterGraph ⟨0, ⋯⟩
                                      ⟨0, ⋯⟩ [])
                                    ⟨2, ⋯⟩ =
                                  OGMR.Bandwidth.finite 0 ∧
                                OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                                      (OGMR.MetaTheorems.infLoopUnfedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                        []) =
                                    true ∧
                                  OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                                        (OGMR.MetaTheorems.infLoopUnfedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                          [])
                                        ⟨2, ⋯⟩ =
                                      OGMR.Bandwidth.finite 0 ∧
                                    OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                                          (OGMR.MetaTheorems.infLoopFedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                            []) =
                                        true ∧
                                      OGMR.topoOutBandwidth
                                          OGMR.MetaTheorems.cyclicSpliceClex
                                          (OGMR.MetaTheorems.infLoopFedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                            [])
                                          ⟨2, ⋯⟩ =
                                        OGMR.Bandwidth.finite 1
```

```lean
theorem OGMR.MetaTheorems.parallel_edge_superposition_equiv :
  ∀ {nCV : Nat} (pre suf : List (OGMR.CoreEdge nCV)) (e1 e2 eMerged : OGMR.CoreEdge nCV)
    (w1 w2 dq : Rat),
    0 ≤ w1 →
      0 ≤ w2 →
        e1.weight = w1 →
          e2.weight = w2 →
            eMerged.weight = w1 + w2 →
              have es1 := pre ++ [e1, e2] ++ suf;
              have es2 := pre ++ [eMerged] ++ suf;
              List.foldl (fun acc p => acc + p.snd) 0 (OGMR.allocateEdges es1 dq).fst =
                  List.foldl (fun acc p => acc + p.snd) 0
                    (OGMR.allocateEdges es2 dq).fst ∧
                (OGMR.allocateEdges es1 dq).snd = (OGMR.allocateEdges es2 dq).snd ∧
                  List.foldl (fun acc p => acc + p.snd) 0 (OGMR.allocateFlow es1 dq) =
                      List.foldl (fun acc p => acc + p.snd) 0 (OGMR.allocateFlow es2 dq) ∧
                    ∃ preA sufA d1 d2,
                      (OGMR.allocateEdges es1 dq).fst =
                          preA ++ [(e1, d1), (e2, d2)] ++ sufA ∧
                        (OGMR.allocateEdges es2 dq).fst =
                          preA ++ [(eMerged, d1 + d2)] ++ sufA
```

</details>

<a id="proof-adapter_channel_handle"></a>
#### Channel Identity and Stream Correlation

**Primary Lean 4 Declaration**: `OGMR.ChannelId` (def)

| Property | Lean 4 Theorem |
|---|---|
| Non-Zero Pairwise-Distinct Channel IDs | `OGMR.channelId_allocSeq_valid_and_distinct` |
| StreamKey Channel Reuse and Match-Slot Isolation | `OGMR.engine_streamKey_reuse_and_matchSlot_isolation` |

<details>
<summary>Lean 4 Signatures (def <code>OGMR.ChannelId</code> + 2 property theorems)</summary>

```lean
def OGMR.ChannelId :
  Type
```

```lean
theorem OGMR.channelId_allocSeq_valid_and_distinct :
  ∀ (next count : Nat),
    1 ≤ next →
      have ids := OGMR.ChannelId.allocSeq next count;
      ids.length = count ∧
        (∀ (id : OGMR.ChannelId),
            id ∈ ids → id ≠ OGMR.ChannelId.none ∧ id.isValid = true) ∧
          ids.Nodup
```

```lean
theorem OGMR.engine_streamKey_reuse_and_matchSlot_isolation :
  ∀ {nM nC nCV : Nat} {W Locus : Type} [inst : DecidableEq Locus]
    (adp : OGMR.Adapter nM nC W Locus),
    (∀ (w : W) (tr : List (OGMR.CallbackEvent nM nC Locus)) (t : OGMR.Token nM nCV Locus)
        (tickDt : Rat) (c : OGMR.OutChState nM nC nCV Locus)
        (cs : List (OGMR.OutChState nM nC nCV Locus)),
        t.isContinuous = true →
          c.closed = false →
            c.nodeId = t.targetNode →
              c.measureId = t.measureId →
                c.streamKey = some t.streamKey →
                  ∃ w' tr' suf c',
                    OGMR.refillOutCh (OGMR.traceAdapter adp) (w, tr) t tickDt (c :: cs) =
                        some ((w', tr'), c' :: cs, c.channelId) ∧
                      tr' = tr ++ suf ∧
                        (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                            ev ∈ suf →
                              ev.isOpen = false ∧
                                ev.isStep = false ∧ ev.isClose = false) ∧
                          c'.channelId = c.channelId ∧
                            c'.q = c.q + t.amount ∧
                              c'.fedThisTick = true ∧
                                c'.closed = false ∧
                                  c'.outLocus = c.outLocus ∧
                                    c'.hasCustomOutLocus = c.hasCustomOutLocus ∧
                                      (c.hasCustomOutLocus = true →
                                        c'.effOutLocus = c.effOutLocus)) ∧
      (∀ (w : W) (t : OGMR.Token nM nCV Locus) (tickDt : Rat)
          (c : OGMR.OutChState nM nC nCV Locus)
          (cs : List (OGMR.OutChState nM nC nCV Locus)),
          c.closed = true ∨ c.streamKey ≠ some t.streamKey →
            OGMR.refillOutCh adp w t tickDt (c :: cs) =
              Option.map (fun p => (p.fst, c :: p.snd.fst, p.snd.snd))
                (OGMR.refillOutCh adp w t tickDt cs)) ∧
        ∀ (cid : OGMR.ChannelId) (v i j : Nat) (sk : OGMR.StreamKey),
          i ≠ j →
            OGMR.StreamKey.matchSlot cid sk i ≠ OGMR.StreamKey.matchSlot cid sk j ∧
              OGMR.UnhandledKey.matchSpill v i sk ≠ OGMR.UnhandledKey.matchSpill v j sk
```

</details>

<a id="proof-adapter_boundary"></a>
#### World-Adapter Boundary and Graph Orthogonality

**Primary Lean 4 Declaration**: `OGMR.Adapter` (structure)

| Property | Lean 4 Theorem |
|---|---|
| Coupled Continuous World Semigroup Invariance | `OGMR.theorem_coupled_continuous_system_invariance` |
| Joint Satisfiability of Core and World Contracts | `OGMR.MetaTheorems.contract_joint_satisfiability_witnesses` |

<details>
<summary>Lean 4 Signatures (structure <code>OGMR.Adapter</code> + 2 property theorems)</summary>

```lean
structure OGMR.Adapter (nM : Nat) (nC : Nat) (W : Type) (Locus : Type) where
  inChannelOpen : W → OGMR.InChannelOpenInfo nM Locus → W × OGMR.OpenReply Locus
  inChannelStep : W → OGMR.InChannelStepInfo nM Locus → W × OGMR.InStepReply Locus
  inChannelClose : W → OGMR.InChannelCloseInfo nM Locus → W
  outChannelOpen : W → OGMR.OutChannelOpenInfo nM nC Locus → W × OGMR.OpenReply Locus
  outChannelPulse : W → OGMR.OutChannelPulseInfo nM nC Locus → W × OGMR.OutStepReply Locus
  outChannelStream : W → OGMR.OutChannelStreamInfo nM nC Locus → W × OGMR.OutStepReply Locus
  outChannelClose : W → OGMR.OutChannelCloseInfo nM nC Locus → W
  mergeLoci : W → List (Locus × Rat) → W × Locus
  onDiagnostic : W → OGMR.Diagnostic → W
  cancelResidual : W → OGMR.CancelResidualInfo nM Locus → W
```

```lean
theorem OGMR.theorem_coupled_continuous_system_invariance :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {W : Type}
    (adp : OGMR.ContinuousWorldAdapter W α) (w0 : W) (Q0 I b w_flow dt₁ dt₂ : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero w_flow →
            OGMR.LinearOrderedField.le w_flow OGMR.LinearOrderedField.one →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
                  have r1 := OGMR.coupledContinuousStep adp I b w_flow dt₁ (w0, Q0);
                  have r2 :=
                    OGMR.coupledContinuousStep adp I b w_flow dt₂
                      (r1.fst, r1.snd.fst.q_next);
                  have rT :=
                    OGMR.coupledContinuousStep adp I b w_flow
                      (OGMR.LinearOrderedField.add dt₁ dt₂) (w0, Q0);
                  r2.fst = rT.fst ∧
                    r2.snd.fst.q_next = rT.snd.fst.q_next ∧
                      OGMR.LinearOrderedField.add r1.snd.fst.mu_flow r2.snd.fst.mu_flow =
                          rT.snd.fst.mu_flow ∧
                        OGMR.LinearOrderedField.add r1.snd.snd r2.snd.snd = rT.snd.snd ∧
                          List.zipWith (fun x1 x2 => OGMR.LinearOrderedField.add x1 x2)
                                r1.snd.fst.mu_matches r2.snd.fst.mu_matches =
                              rT.snd.fst.mu_matches ∧
                            OGMR.LinearOrderedField.add r1.snd.fst.mu_rest
                                  r2.snd.fst.mu_rest =
                                rT.snd.fst.mu_rest ∧
                              OGMR.LinearOrderedField.le
                                  (OGMR.LinearOrderedField.add
                                    (OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add r1.snd.fst.mu_flow
                                        r1.snd.snd)
                                      (OGMR.sumList r1.snd.fst.mu_matches))
                                    r1.snd.fst.mu_rest)
                                  (OGMR.LinearOrderedField.mul b dt₁) ∧
                                OGMR.LinearOrderedField.le
                                    (OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add r2.snd.fst.mu_flow
                                          r2.snd.snd)
                                        (OGMR.sumList r2.snd.fst.mu_matches))
                                      r2.snd.fst.mu_rest)
                                    (OGMR.LinearOrderedField.mul b dt₂) ∧
                                  OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add
                                          (OGMR.LinearOrderedField.add rT.snd.fst.mu_flow
                                            rT.snd.snd)
                                          (OGMR.sumList rT.snd.fst.mu_matches))
                                        rT.snd.fst.mu_rest)
                                      rT.snd.fst.q_next =
                                    OGMR.LinearOrderedField.add Q0
                                      (OGMR.LinearOrderedField.mul I
                                        (OGMR.LinearOrderedField.add dt₁ dt₂))
```

```lean
theorem OGMR.MetaTheorems.contract_joint_satisfiability_witnesses :
  ∃ clex g adp,
    OGMR.validateGraph clex g = true ∧
      OGMR.CoreGraphValid (OGMR.lowerGraph clex g) ∧
        OGMR.CoreGraphWellTyped clex (OGMR.lowerGraph clex g) ∧
          OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.createRun clex g () ()).run ∧
            OGMR.ChannelIdInv (OGMR.createRun clex g () ()).run ∧
              OGMR.SymmetricMergeLoci adp ∧
                OGMR.ScaleInvariantMergeLoci adp ∧
                  OGMR.DimensionallySoundUnbound clex.lexicon.concepts adp
```

</details>

<a id="proof-adapter_locus"></a>
#### Context Locus Space and N-ary Merge Laws

**Primary Lean 4 Declaration**: `OGMR.SymmetricMergeLoci` (def)

| Property | Lean 4 Theorem |
|---|---|
| Default Maximum-Weight Locus Selection | `OGMR.maxWeightLocus_mem_and_max` |
| First-Occurrence Tie-Break | `OGMR.maxWeightLocus_first_tie_break` |
| N-ary mergeLoci Invocation Count | `OGMR.engine_resolvePoolLocus_exact_trace` |

<details>
<summary>Lean 4 Signatures (def <code>OGMR.SymmetricMergeLoci</code> + 3 property theorems)</summary>

```lean
def OGMR.SymmetricMergeLoci :
  {nM nC : Nat} → {W Locus : Type} → OGMR.Adapter nM nC W Locus → Prop
```

```lean
theorem OGMR.maxWeightLocus_mem_and_max :
  ∀ {Locus : Type} (fallback : Locus) (p0 : Locus × Rat) (ps : List (Locus × Rat)),
    ∃ wBest,
      (OGMR.maxWeightLocus fallback (p0 :: ps), wBest) ∈ p0 :: ps ∧
        ∀ (p : Locus × Rat), p ∈ p0 :: ps → p.snd ≤ wBest
```

```lean
theorem OGMR.maxWeightLocus_first_tie_break :
  ∀ {Locus : Type} (fallback loc0 : Locus) (w0 : Rat) (ps : List (Locus × Rat)),
    (∀ (p : Locus × Rat), p ∈ ps → p.snd ≤ w0) →
      OGMR.maxWeightLocus fallback ((loc0, w0) :: ps) = loc0
```

```lean
theorem OGMR.engine_resolvePoolLocus_exact_trace :
  ∀ {nM nC nCV : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (tr : List (OGMR.CallbackEvent nM nC Locus)) (fb : Locus) (ex : Option (Locus × Rat))
    (inc : List (Locus × Rat)),
    have base :=
      match ex with
      | some (eloc, ew) => if decide (ew > 0) = true then [(eloc, ew)] else []
      | none => [];
    have pts := base ++ List.filter (fun p => decide (p.snd > 0)) inc;
    have res := OGMR.resolvePoolLocus (OGMR.traceAdapter adp) (w, tr) fb ex inc;
    (pts = [] → res = ((w, tr), fb)) ∧
      (∀ (loc : Locus) (wt : Rat), pts = [(loc, wt)] → res = ((w, tr), loc)) ∧
        (∀ (p1 p2 : Locus × Rat) (rest : List (Locus × Rat)),
            pts = p1 :: p2 :: rest →
              res =
                (((adp.mergeLoci w (p1 :: p2 :: rest)).fst,
                    tr ++ [OGMR.CallbackEvent.mergeLoci (p1 :: p2 :: rest)]),
                  (adp.mergeLoci w (p1 :: p2 :: rest)).snd)) ∧
          (∀ (edgeId : Nat) (m0 : Fin nM) (share : Rat) (loc : Locus) (remDt span : Rat)
              (bufs bufs' : List (OGMR.IntBuf nM nCV Locus))
              (w' : W × List (OGMR.CallbackEvent nM nC Locus)),
              OGMR.addToIntBuf (OGMR.traceAdapter adp) (w, tr) edgeId m0 share loc remDt
                    span bufs =
                  some (w', bufs') →
                w' = (w, tr)) ∧
            ∀ (b : OGMR.IntBuf nM nCV Locus) (bs : List (OGMR.IntBuf nM nCV Locus)),
              have dq := b.q * OGMR.pipeVolume (OGMR.pipeSchedule b);
              dq ≠ 0 →
                have rawPool :=
                  if b.pendingLoci.isEmpty = true then [(b.locus, b.q)]
                  else b.pendingLoci;
                have posPool := List.filter (fun p => decide (p.snd > 0)) rawPool;
                (posPool = [] →
                    (OGMR.stepOneIntBufList (OGMR.traceAdapter adp) (w, tr) b.edgeId
                          (b :: bs)).fst =
                      (w, tr)) ∧
                  (∀ (loc : Locus) (wt : Rat),
                      posPool = [(loc, wt)] →
                        (OGMR.stepOneIntBufList (OGMR.traceAdapter adp) (w, tr) b.edgeId
                              (b :: bs)).fst =
                          (w, tr)) ∧
                    ∀ (p1 p2 : Locus × Rat) (rest : List (Locus × Rat)),
                      posPool = p1 :: p2 :: rest →
                        (OGMR.stepOneIntBufList (OGMR.traceAdapter adp) (w, tr) b.edgeId
                                (b :: bs)).fst.snd =
                          tr ++ [OGMR.CallbackEvent.mergeLoci (p1 :: p2 :: rest)]
```

</details>

<a id="proof-adapter_dimensional"></a>
#### Dimensional Soundness of Unbound Concepts

**Primary Lean 4 Declaration**: `OGMR.DimensionallySoundUnbound` (def)

| Property | Lean 4 Theorem |
|---|---|
| Satisfiability of Scale-Invariant Adapter Laws | `OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant` |
| Whole-Engine Unit-Rescaling Homogeneity | `OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant` |

<details>
<summary>Lean 4 Signatures (def <code>OGMR.DimensionallySoundUnbound</code> + 2 property theorems)</summary>

```lean
def OGMR.DimensionallySoundUnbound :
  {nM nC : Nat} →
    {W Locus : Type} → (Fin nC → OGMR.ConceptDef nM) → OGMR.Adapter nM nC W Locus → Prop
```

```lean
theorem OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant :
  ∀ {nM nC : Nat} {Locus : Type} (concepts : Fin nC → OGMR.ConceptDef nM)
    (fallback : Locus) (k : Rat),
    OGMR.ScaleInvariantMergeLoci
        (OGMR.MetaTheorems.dimensionlessUnboundAdapter fallback k) ∧
      OGMR.DimensionallySoundUnbound concepts
        (OGMR.MetaTheorems.dimensionlessUnboundAdapter fallback k)
```

```lean
theorem OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant :
  ∀ (lam : Rat),
    0 < lam →
      (∀ (a refScale qEps : Rat),
          lam * a < qEps * (lam * refScale) ↔ a < qEps * refScale) ∧
        (∀ {nCV : Nat} (es : List (OGMR.CoreEdge nCV)) (amt : Rat),
            (OGMR.allocateEdges es (lam * amt)).fst =
                List.map (fun p => (p.fst, lam * p.snd)) (OGMR.allocateEdges es amt).fst ∧
              (OGMR.allocateEdges es (lam * amt)).snd =
                  lam * (OGMR.allocateEdges es amt).snd ∧
                OGMR.allocateFlow es (lam * amt) =
                  List.map (fun p => (p.fst, lam * p.snd)) (OGMR.allocateFlow es amt)) ∧
          (∀ (Q w_flow dq consumed : Rat) (gains : List Rat) (closing : Bool),
              have out := OGMR.controlVolumeStep Q w_flow dq consumed gains closing;
              have outS :=
                OGMR.controlVolumeStep (lam * Q) w_flow (lam * dq) (lam * consumed) gains
                  closing;
              outS.dq = lam * out.dq ∧
                outS.q_after = lam * out.q_after ∧
                  outS.mu_flow = lam * out.mu_flow ∧
                    outS.budget = lam * out.budget ∧
                      outS.r_slice = lam * out.r_slice ∧
                        outS.mu_matches = List.map (fun x => lam * x) out.mu_matches ∧
                          outS.mu_rest = lam * out.mu_rest ∧
                            outS.q_next = lam * out.q_next) ∧
            (∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus),
                OGMR.ScaleInvariantMergeLoci adp →
                  OGMR.AdapterScalePair adp (OGMR.scaleAdapter lam adp) lam) ∧
              ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC)
                (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
                [inst : DecidableEq Locus] (adp1 adp2 : OGMR.Adapter nM nC W Locus)
                (cfg : OGMR.RunConfig),
                OGMR.AdapterScalePair adp1 adp2 lam →
                  ∀ (vr1 : OGMR.VerifiedRun cg W Locus)
                    (vr2 : OGMR.VerifiedRun (OGMR.scaleCoreGraph lam cg) W Locus),
                    vr2.world = vr1.world →
                      vr2.run = OGMR.scaleRunState lam vr1.run →
                        ((OGMR.cancelRunCore (OGMR.scaleCoreGraph lam cg) adp2
                                  vr2).world =
                              (OGMR.cancelRunCore cg adp1 vr1).world ∧
                            (OGMR.cancelRunCore (OGMR.scaleCoreGraph lam cg) adp2
                                  vr2).run =
                              OGMR.scaleRunState lam
                                (OGMR.cancelRunCore cg adp1 vr1).run) ∧
                          (∀ (dTau : Rat),
                              (OGMR.stepRunCore clex (OGMR.scaleCoreGraph lam cg) adp2 cfg
                                      vr2 dTau).world =
                                  (OGMR.stepRunCore clex cg adp1 cfg vr1 dTau).world ∧
                                (OGMR.stepRunCore clex (OGMR.scaleCoreGraph lam cg) adp2
                                      cfg vr2 dTau).run =
                                  OGMR.scaleRunState lam
                                    (OGMR.stepRunCore clex cg adp1 cfg vr1 dTau).run) ∧
                            ∀ (schedule : List ((W → W) × Rat)),
                              (OGMR.runStepsCore clex (OGMR.scaleCoreGraph lam cg) adp2
                                      cfg vr2 schedule).world =
                                  (OGMR.runStepsCore clex cg adp1 cfg vr1
                                      schedule).world ∧
                                (OGMR.runStepsCore clex (OGMR.scaleCoreGraph lam cg) adp2
                                      cfg vr2 schedule).run =
                                  OGMR.scaleRunState lam
                                    (OGMR.runStepsCore clex cg adp1 cfg vr1 schedule).run
```

</details>

<a id="proof-lifecycle_ledger"></a>
#### Open-System Conservation Ledger and Execution Invariant

**Primary Lean 4 Declaration**: `OGMR.MeasureLedger` (structure)

| Property | Lean 4 Theorem |
|---|---|
| Single-Step Execution Invariant Preservation | `OGMR.engine_stepRun_preserves_inv` |
| Global Thermodynamic Lyapunov Bound | `OGMR.engine_runStepsCore_global_lyapunov_bound` |
| Cumulative Ledger Counter Monotonicity | `OGMR.ledger_primitives_monotone` |
| Initial Execution State Before Tick 1 | `OGMR.engine_createRunCore_zero_callbacks` |
| Zero-Residual Cancellation Conservation | `OGMR.engine_cancelRun_zero_residual` |
| Idempotent First-Tick Auto-IN Opening | `OGMR.engine_autoIn_reopen_zero_callbacks` |
| Auto-IN Open Trace and Locus Isolation | `OGMR.engine_openAutoInStep_exact_trace` |
| Stage-1 IN Step Trace and Clamping | `OGMR.engine_stepInChOne_exact_trace` |

<details>
<summary>Lean 4 Signatures (structure <code>OGMR.MeasureLedger</code> + 8 property theorems)</summary>

```lean
structure OGMR.MeasureLedger (α : Type) where
  inflow : α
  convIn : α
  convOut : α
  absorbed : α
  unhandled : α
  cancelled : α
```

```lean
theorem OGMR.engine_stepRun_preserves_inv :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun (OGMR.lowerGraph clex g) W Locus)
    (dTau : Rat),
    OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.stepRun clex g adp cfg vr dTau).run
```

```lean
theorem OGMR.engine_runStepsCore_global_lyapunov_bound :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (sched : List ((W → W) × Rat)),
    have V := OGMR.bf clex.lexicon.converts nM;
    have r :=
      (OGMR.runStepsCore clex cg adp cfg
          (OGMR.createRunCore cg w0 initLocus sourceTag runId) sched).run;
    (∀ (m : Fin nM), 0 < V m) ∧
      (OGMR.Theory.sumFin fun m =>
          V m *
            ((r.ledger m).absorbed + OGMR.physicalHeld cg r m +
              ((r.ledger m).unhandled + (r.ledger m).cancelled))) ≤
        OGMR.Theory.sumFin fun m => V m * (r.ledger m).inflow
```

```lean
theorem OGMR.ledger_primitives_monotone :
  ∀ {nM : Nat} (L : Fin nM → OGMR.MeasureLedger Rat) (m u v : Fin nM)
    (a b rate loss mu : Rat),
    0 ≤ a →
      0 ≤ b →
        0 ≤ rate →
          0 ≤ loss →
            loss ≤ 1 →
              0 ≤ mu →
                (∀ (k : Fin nM), OGMR.LedgerMono (L k) (OGMR.ledgerInflow L m a k)) ∧
                  (∀ (k : Fin nM), OGMR.LedgerMono (L k) (OGMR.ledgerUnhandled L m a k)) ∧
                    (∀ (k : Fin nM), OGMR.LedgerMono (L k) (OGMR.ledgerCancel L m a k)) ∧
                      (∀ (k : Fin nM),
                          OGMR.LedgerMono (L k) (OGMR.ledgerWorldSettle L m a b k)) ∧
                        ∀ (k : Fin nM),
                          OGMR.LedgerMono (L k)
                            (OGMR.ledgerConvertHop L u v rate loss mu k)
```

```lean
theorem OGMR.engine_createRunCore_zero_callbacks :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type} (w0 : W)
    (initLocus : Locus) (tag : optParam Nat 0) (runId : optParam Nat 1),
    have vr0 := OGMR.createRunCore cg w0 initLocus tag runId;
    vr0.world = w0 ∧
      vr0.run.runId = runId ∧
        vr0.run.status = OGMR.RunStatus.active ∧
          vr0.run.inEntriesOpened = false ∧
            vr0.run.nextChannelId = 1 ∧
              vr0.run.sourceTag = tag ∧ ∀ (m : Fin nM), vr0.run.ledger m = OGMR.zeroLedger
```

```lean
theorem OGMR.engine_cancelRun_zero_residual :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    vr.run.status = OGMR.RunStatus.active →
      have res := OGMR.cancelRunCore cg adp vr;
      res.run.status = OGMR.RunStatus.cancelled ∧
        OGMR.AllBoundaryClosed res.run ∧
          ∀ (m : Fin nM),
            OGMR.physicalHeld cg res.run m = 0 ∧
              (res.run.ledger m =
                  have __src := vr.run.ledger m;
                  { inflow := __src.inflow, convIn := __src.convIn,
                    convOut := __src.convOut, absorbed := __src.absorbed,
                    unhandled := __src.unhandled,
                    cancelled :=
                      (vr.run.ledger m).cancelled + OGMR.physicalHeld cg vr.run m }) ∧
                (res.run.ledger m).inflow + (res.run.ledger m).convIn =
                  (res.run.ledger m).absorbed + (res.run.ledger m).unhandled +
                      (res.run.ledger m).cancelled +
                    (res.run.ledger m).convOut
```

```lean
theorem OGMR.engine_autoIn_reopen_zero_callbacks :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus),
    vr.run.inEntriesOpened = true →
      OGMR.vrEnsureInEntriesOpened (OGMR.traceAdapter adp) vr = vr ∧
        (OGMR.vrEnsureInEntriesOpened (OGMR.traceAdapter adp) vr).world.snd = vr.world.snd
```

```lean
theorem OGMR.engine_openAutoInStep_exact_trace :
  ∀ {nM nC nCV : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (srcTag : Nat)
    (initLoc : Locus) (entryCount : Nat) (w : W)
    (tr : List (OGMR.CallbackEvent nM nC Locus))
    (chs : List (OGMR.InChState nM nCV Locus)) (cid : OGMR.ChannelId)
    (p : OGMR.InEntryDef nM nCV),
    have openInfo :=
      { channelId := cid, measureId := p.measure, entryIndex := chs.length,
        entryCount := entryCount, topologyBandwidth := p.topoB, inLocus := initLoc,
        sourceTag := srcTag };
    have rep := (adp.inChannelOpen w openInfo).snd;
    have emitLoc := rep.newOutLocus.getD initLoc;
    have diagEvs :=
      match rep.bandwidth with
      | OGMR.Bandwidth.infinite => []
      | OGMR.Bandwidth.finite b =>
        if b < 0 then
          [OGMR.CallbackEvent.diag
              { code := OGMR.DiagnosticCode.bandwidthClamped, channelId := cid,
                reported := b, sourceTag := srcTag }]
        else [];
    have closeEvs :=
      if rep.shouldClose = true then
        [OGMR.CallbackEvent.inChannelClose
            { channelId := cid, measureId := p.measure,
              reason := OGMR.CloseReason.byWorld, inLocus := initLoc, outLocus := emitLoc,
              sourceTag := srcTag }]
      else [];
    have res :=
      OGMR.openAutoInStep (OGMR.traceAdapter adp) srcTag initLoc entryCount
        ((w, tr), chs, cid) p;
    res.fst.snd =
        tr ++ ([OGMR.CallbackEvent.inChannelOpen openInfo] ++ diagEvs ++ closeEvs) ∧
      (∃ ch,
          res.snd.fst = chs ++ [ch] ∧
            ch.channelId = cid ∧
              ch.targetNode = p.targetNode ∧
                ch.measureId = p.measure ∧
                  ch.topoB = p.topoB ∧
                    ch.bandwidth = OGMR.clampBandwidth rep.bandwidth ∧
                      ch.inLocus = initLoc ∧
                        ch.effOutLocus = emitLoc ∧
                          ch.hasCustomOutLocus = rep.newOutLocus.isSome ∧
                            ch.closed = rep.shouldClose) ∧
        res.snd.snd = cid + 1
```

```lean
theorem OGMR.engine_stepInChOne_exact_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (dt : Rat)
    (cur : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus)
    (cid : OGMR.ChannelId) (ch : OGMR.InChState nM nCV Locus),
    List.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))
          cur.run.inChannels =
        some ch →
      have dtPos := OGMR.clampNonneg dt;
      have budget :=
        if dtPos ≤ 0 then OGMR.Bandwidth.finite 0
        else
          match OGMR.clampBandwidth ch.bandwidth with
          | OGMR.Bandwidth.infinite => OGMR.Bandwidth.infinite
          | OGMR.Bandwidth.finite b => OGMR.Bandwidth.finite (b * dtPos);
      have stepInfo :=
        { channelId := ch.channelId, measureId := ch.measureId, dTau := dtPos,
          budget := budget, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
          sourceTag := cur.run.sourceTag };
      have rep := (adp.inChannelStep cur.world.fst stepInfo).snd;
      have supplied :=
        match budget with
        | OGMR.Bandwidth.infinite => OGMR.clampNonneg rep.supply
        | OGMR.Bandwidth.finite cap => OGMR.fclamp rep.supply 0 cap;
      have emitLoc := rep.newOutLocus.getD ch.effOutLocus;
      have diagEvs :=
        match budget with
        | OGMR.Bandwidth.infinite =>
          if rep.supply < 0 then
            [OGMR.CallbackEvent.diag
                { code := OGMR.DiagnosticCode.suppliedClamped, channelId := ch.channelId,
                  reported := rep.supply, sourceTag := cur.run.sourceTag }]
          else []
        | OGMR.Bandwidth.finite cap =>
          if (decide (rep.supply < 0) || decide (rep.supply > cap)) = true then
            [OGMR.CallbackEvent.diag
                { code := OGMR.DiagnosticCode.suppliedClamped, channelId := ch.channelId,
                  reported := rep.supply, clamped := OGMR.fclamp rep.supply 0 cap,
                  sourceTag := cur.run.sourceTag }]
          else [];
      have closeEvs :=
        if rep.shouldClose = true then
          [OGMR.CallbackEvent.inChannelClose
              { channelId := ch.channelId, measureId := ch.measureId,
                reason := OGMR.CloseReason.byWorld, inLocus := ch.inLocus,
                outLocus := emitLoc, sourceTag := cur.run.sourceTag }]
        else [];
      have res := OGMR.stepInChOne (OGMR.traceAdapter adp) dt cur cid;
      res.world.snd =
          cur.world.snd ++
            ([OGMR.CallbackEvent.inChannelStep stepInfo] ++ diagEvs ++ closeEvs) ∧
        (res.run.ledger ch.measureId).inflow =
            (cur.run.ledger ch.measureId).inflow + supplied ∧
          List.map OGMR.InChState.inLocus res.run.inChannels =
            List.map OGMR.InChState.inLocus cur.run.inChannels
```

</details>

<a id="proof-lifecycle_tick"></a>
#### Four-Stage Tick Execution Pipeline

**Primary Lean 4 Declaration**: `OGMR.stepRunCore` (def)

| Property | Lean 4 Theorem |
|---|---|
| Multi-Step Execution Invariant Preservation | `OGMR.engine_runSteps_preserves_inv` |
| ChannelId Invariant Across Step and Cancel | `OGMR.engine_lifecycle_preserves_channelIdInv` |
| Zero-Duration Continuous Channel Preservation | `OGMR.engine_dt_zero_preserves_channels` |
| Aggregate Per-Tick Finite-Bandwidth Compliance | `OGMR.engine_stepRunCore_finite_bandwidth_compliance` |

<details>
<summary>Lean 4 Signatures (def <code>OGMR.stepRunCore</code> + 4 property theorems)</summary>

```lean
def OGMR.stepRunCore :
  {nM nC nCV : Nat} →
    OGMR.CompiledLexicon nM nC →
      (cg : OGMR.CoreGraph nM nC nCV) →
        {W Locus : Type} →
          [DecidableEq Locus] →
            OGMR.Adapter nM nC W Locus →
              OGMR.RunConfig →
                OGMR.VerifiedRun cg W Locus → Rat → OGMR.VerifiedRun cg W Locus
```

```lean
theorem OGMR.engine_runSteps_preserves_inv :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun (OGMR.lowerGraph clex g) W Locus)
    (schedule : List ((W → W) × Rat)),
    OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.runSteps clex g adp cfg vr schedule).run
```

```lean
theorem OGMR.engine_lifecycle_preserves_channelIdInv :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat),
    OGMR.ChannelIdInv (OGMR.stepRunCore clex cg adp cfg vr dTau).run ∧
      OGMR.ChannelIdInv (OGMR.cancelRunCore cg adp vr).run
```

```lean
theorem OGMR.engine_dt_zero_preserves_channels :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat),
    dt ≤ 0 →
      ∀ (hitLimit : Bool),
        have res := OGMR.vrCloseDrainedChannels adp vr dt hitLimit;
        have outAfter :=
          List.map
            (fun c =>
              if (!c.closed && decide (c.q = 0) && c.streamKey.isNone) = true then
                { channelId := c.channelId, nodeId := c.nodeId, measureId := c.measureId,
                  conceptId := c.conceptId, params := c.params, flowKind := c.flowKind,
                  bandwidth := c.bandwidth, q := c.q, refScale := c.refScale,
                  inLocus := c.inLocus, outLocus := c.outLocus,
                  hasCustomOutLocus := c.hasCustomOutLocus, streamKey := c.streamKey,
                  flowStreamKey := c.flowStreamKey, fedThisTick := c.fedThisTick,
                  steppedThisTick := c.steppedThisTick,
                  dischargedThisTick := c.dischargedThisTick, closed := true,
                  availDt := c.availDt, activeSpan := c.activeSpan,
                  arrivals := c.arrivals, zeroHops := c.zeroHops,
                  zeroRejected := c.zeroRejected }
              else c)
            vr.run.outChannels;
        have anyActiveSource :=
          (((vr.run.inChannels.any fun c => !c.closed) ||
                  outAfter.any fun c => !c.closed) ||
                vr.run.intBufs.any fun b => decide (b.q > 0)) ||
              (hitLimit || !vr.run.pendingTokens.isEmpty ||
                OGMR.hasReadyLifNode cg vr.run) ||
            (List.finRange nCV).any fun v =>
              match cg.nodes v with
              | OGMR.CoreNode.lif measure threshold gamma =>
                decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
              | x => false;
        res.run.outChannels = outAfter ∧
          (∀ (c : OGMR.OutChState nM nC nCV Locus),
              c ∈ vr.run.outChannels →
                c.streamKey.isSome = true → c ∈ res.run.outChannels) ∧
            res.run.unhandledChs =
                List.map
                  (fun u =>
                    if
                        (!u.closed && decide (u.pendingAmt = 0) && !anyActiveSource) =
                          true then
                      { channelId := u.channelId, key := u.key, measureId := u.measureId,
                        inLocus := u.inLocus, fedThisTick := u.fedThisTick,
                        closed := true, pendingAmt := u.pendingAmt,
                        pendingDt := u.pendingDt }
                    else u)
                  vr.run.unhandledChs ∧
              (anyActiveSource = true → res.run.unhandledChs = vr.run.unhandledChs) ∧
                (have vrT := { world := (vr.world, []), run := vr.run, inv := ⋯ };
                  (OGMR.vrCloseDrainedChannels (OGMR.traceAdapter adp) vrT dt
                          hitLimit).world.snd =
                    List.filterMap
                      (fun c =>
                        if
                            (!c.closed && decide (c.q = 0) && c.streamKey.isNone) =
                              true then
                          some
                            (OGMR.CallbackEvent.outChannelClose
                              { channelId := c.channelId, measureId := c.measureId,
                                conceptId := c.conceptId,
                                reason := OGMR.CloseReason.depleted, params := c.params,
                                inLocus := c.inLocus, outLocus := c.effOutLocus,
                                sourceTag := vr.run.sourceTag })
                        else none)
                      vr.run.outChannels) ∧
                  ((∀ (c : OGMR.OutChState nM nC nCV Locus),
                      c ∈ vr.run.outChannels →
                        c.closed = false → c.streamKey.isSome = true ∨ c.q ≠ 0) →
                    anyActiveSource = true → res = vr)
```

```lean
theorem OGMR.engine_stepRunCore_finite_bandwidth_compliance :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat),
    vr.run.status = OGMR.RunStatus.active →
      have res := OGMR.stepRunCore clex cg adp cfg vr dTau;
      (∀ (c : OGMR.OutChState nM nC nCV Locus),
          c ∈ res.run.outChannels →
            0 ≤ c.dischargedThisTick ∧
              c.availDt ≤ OGMR.clampNonneg dTau ∧
                ∀ (b : Rat),
                  OGMR.clampBandwidth c.bandwidth = OGMR.Bandwidth.finite b →
                    c.dischargedThisTick ≤ b * OGMR.clampNonneg c.availDt ∧
                      c.dischargedThisTick ≤ b * OGMR.clampNonneg dTau) ∧
        ∀ (c : OGMR.OutChState nM nC nCV Locus) (b : Rat),
          OGMR.clampBandwidth c.bandwidth = OGMR.Bandwidth.finite b →
            0 < c.dischargedThisTick →
              b * OGMR.clampNonneg c.availDt ≤ c.dischargedThisTick →
                OGMR.outChReadyForStage2 c = false ∧
                  (0 ≤ c.q →
                    OGMR.sliceQtyRemaining c.q c.availDt (OGMR.clampBandwidth c.bandwidth)
                        c.dischargedThisTick =
                      0)
```

</details>

<a id="proof-lifecycle_pipeline"></a>
#### Causal Wave Ordering, Queues, and Substep Precision

**Primary Lean 4 Declaration**: `OGMR.MetaTheorems.stage2_causal_rank_strict_order` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Cascaded Pipe Semigroup Invariance | `OGMR.MetaTheorems.two_stage_skorokhod_semigroup` |
| Stage-2 Internal Pipe Slicing Law | `OGMR.engine_stepOneIntBuf_exact_law` |
| Intra-Step LIF Crossing and 32-Step Bracketing | `OGMR.bisectLifCrossing_bounds_and_zero_leak_exact` |
| Substep Head-Token Splitting | `OGMR.engine_splitHeadToken_exact` |
| Parallel-Edge Token Coalescing | `OGMR.engine_coalesceHeadTokens_exact` |
| OUT Coalescing Cycle Boundary and Scale | `OGMR.engine_worldOut_coalesce_dust` |
| Zero-Time Resumption After Activation Truncation | `OGMR.engine_zero_step_no_internal_transfer` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.MetaTheorems.stage2_causal_rank_strict_order</code> + 7 property theorems)</summary>

```lean
theorem OGMR.MetaTheorems.stage2_causal_rank_strict_order :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV),
    (∀ (ce1 ce2 : OGMR.CoreEdge nCV),
        ce1 ∈ cg.edges →
          0 < ce1.weight →
            OGMR.coreReach cg ce1.toNode ce1.fromNode = false →
              ce2.fromNode = ce1.toNode →
                OGMR.coreTopoRank cg ce1.fromNode < OGMR.coreTopoRank cg ce1.toNode ∧
                  OGMR.coreNodeStage2Rank cg ce1.fromNode <
                      OGMR.coreEdgeStage2Rank cg ce1 ∧
                    OGMR.coreEdgeStage2Rank cg ce1 <
                        OGMR.coreNodeStage2Rank cg ce1.toNode ∧
                      OGMR.coreEdgeStage2Rank cg ce1 < OGMR.coreEdgeStage2Rank cg ce2) ∧
      ∀ {Locus : Type} (r : OGMR.RunState nM nC nCV Locus) (steppedEdges : List Nat)
        (dt : Rat) (chosen : OGMR.Stage2Choice),
        OGMR.pickNextStage2Item cg r steppedEdges dt = some chosen →
          ∃ kChosen,
            (kChosen, chosen) ∈ OGMR.stage2Candidates cg r steppedEdges dt ∧
              ∀ (kOther : Nat × Nat) (other : OGMR.Stage2Choice),
                (kOther, other) ∈ OGMR.stage2Candidates cg r steppedEdges dt →
                  OGMR.stage2KeyLt kOther kChosen = false
```

```lean
theorem OGMR.MetaTheorems.two_stage_skorokhod_semigroup :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q1 Q2 I b1 b2 dt1 dt2 : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q1 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q2 →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b1 →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b2 →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt1 →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt2 →
                  have s1 := OGMR.MetaTheorems.twoStageSkorokhodStep Q1 Q2 I b1 b2 dt1;
                  have s2 :=
                    OGMR.MetaTheorems.twoStageSkorokhodStep s1.fst s1.snd.fst I b1 b2 dt2;
                  have st :=
                    OGMR.MetaTheorems.twoStageSkorokhodStep Q1 Q2 I b1 b2
                      (OGMR.LinearOrderedField.add dt1 dt2);
                  OGMR.LinearOrderedField.add s1.snd.snd s2.snd.snd = st.snd.snd ∧
                    s2.fst = st.fst ∧ s2.snd.fst = st.snd.fst
```

```lean
theorem OGMR.engine_stepOneIntBuf_exact_law :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (w : W) (b : OGMR.IntBuf nM nCV Locus)
    (rest : List (OGMR.IntBuf nM nCV Locus)) (vr : OGMR.VerifiedRun cg W Locus)
    (tickDt : Rat),
    have dq := b.q * OGMR.pipeVolume (OGMR.pipeSchedule b);
    have q' := b.q - dq;
    have res := OGMR.stepOneIntBufList adp w b.edgeId (b :: rest);
    have rawPool :=
      if b.pendingLoci.isEmpty = true then [(b.locus, b.q)] else b.pendingLoci;
    have posPool := List.filter (fun p => decide (p.snd > 0)) rawPool;
    have pLoc := OGMR.resolvePoolLocus adp w b.locus none posPool;
    (dq = 0 →
        res =
          (w,
            { edgeId := b.edgeId, targetNode := b.targetNode, measureId := b.measureId,
                bandwidth := b.bandwidth, q := q', locus := b.locus,
                pendingLoci := b.pendingLoci } ::
              rest,
            [])) ∧
      (dq ≠ 0 →
          res =
            (pLoc.fst,
              { edgeId := b.edgeId, targetNode := b.targetNode, measureId := b.measureId,
                  bandwidth := b.bandwidth, q := q', locus := pLoc.snd,
                  pendingLoci := if q' > 0 then [(pLoc.snd, q')] else [] } ::
                rest,
              List.map (OGMR.pipeToken b pLoc.snd) (OGMR.pipeSchedule b))) ∧
        ∀ (ib : OGMR.IntBuf nM nCV Locus),
          ib ∈ (OGMR.vrResetTickFlags vr tickDt).run.intBufs →
            (ib.q ≤ 0 → ib.availDt = 0) ∧ (ib.q > 0 → ib.availDt = tickDt)
```

```lean
theorem OGMR.bisectLifCrossing_bounds_and_zero_leak_exact :
  ∀ (decay : OGMR.DecayModel) (availDecay theta gamma a0 amt dTau : Rat),
    (0 ≤ OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau ∧
        OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau ≤
          OGMR.clampNonneg dTau) ∧
      (0 < dTau →
          0 < amt →
            gamma ≤ 0 →
              a0 ≤ theta →
                theta ≤ a0 + amt →
                  a0 +
                      amt *
                        (OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau /
                          dTau) =
                    theta) ∧
        (0 < dTau →
          0 < amt →
            0 < gamma →
              OGMR.bisectLifEval decay availDecay gamma a0 amt dTau 0 < theta →
                theta ≤ OGMR.bisectLifEval decay availDecay gamma a0 amt dTau dTau →
                  ∃ lo,
                    0 ≤ lo ∧
                      lo ≤
                          OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt
                            dTau ∧
                        OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau ≤
                            dTau ∧
                          OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt
                                  dTau -
                                lo =
                              dTau / 2 ^ 32 ∧
                            OGMR.bisectLifEval decay availDecay gamma a0 amt dTau lo <
                                theta ∧
                              theta ≤
                                OGMR.bisectLifEval decay availDecay gamma a0 amt dTau
                                  (OGMR.bisectLifCrossing decay availDecay theta gamma a0
                                    amt dTau))
```

```lean
theorem OGMR.engine_splitHeadToken_exact :
  ∀ {nM nCV : Nat} {Locus : Type} (t : OGMR.Token nM nCV Locus)
    (ts : List (OGMR.Token nM nCV Locus)) (amt1 tau0 remDt2 : Rat),
    0 ≤ amt1 →
      amt1 ≤ t.amount →
        have t1 := OGMR.splitHeadTokenFirst t amt1 tau0;
        have tail := OGMR.splitHeadTokenTail t ts amt1 remDt2;
        t1.amount = amt1 ∧
          t1.remDt = tau0 ∧
            (t1.spanDt = if t.isContinuous = true then tau0 else 0) ∧
              (amt1 = t.amount → tail = ts) ∧
                (amt1 < t.amount →
                  ∃ t2,
                    tail = t2 :: ts ∧
                      t2.amount = t.amount - amt1 ∧
                        t2.remDt = remDt2 ∧
                          t2.spanDt = t.tailSpan remDt2 ∧
                            t1.amount + t2.amount = t.amount)
```

```lean
theorem OGMR.engine_coalesceHeadTokens_exact :
  ∀ {nM nC nCV : Nat} {Locus : Type} [inst : DecidableEq Locus]
    (cg : OGMR.CoreGraph nM nC nCV) (t : OGMR.Token nM nCV Locus)
    (ts : List (OGMR.Token nM nCV Locus)),
    have res := OGMR.coalesceHeadTokens cg t ts;
    have matched := (OGMR.splitCoalesce (OGMR.canCoalesceToken cg t) ts).fst;
    res.fst.targetNode = t.targetNode ∧
      res.fst.measureId = t.measureId ∧
        res.fst.isContinuous = t.isContinuous ∧
          res.fst.amount = t.amount + List.foldl (fun acc x => acc + x.amount) 0 matched ∧
            res.fst.remDt = List.foldl (fun a x => OGMR.fmax a x.remDt) t.remDt matched ∧
              res.fst.spanDt =
                List.foldl (fun a x => OGMR.fmax a x.spanDt) t.spanDt matched
```

```lean
theorem OGMR.engine_worldOut_coalesce_dust :
  ∀ {nM nC nCV : Nat} {Locus : Type} [inst : DecidableEq Locus]
    (cg : OGMR.CoreGraph nM nC nCV) (t : OGMR.Token nM nCV Locus)
    (ts : List (OGMR.Token nM nCV Locus)),
    (cg.nodes t.targetNode).isWorldOut = true →
      have head := (OGMR.coalesceHeadTokens cg t ts).fst;
      have matched := List.filter (OGMR.canCoalesceToken cg t) ts;
      (∀ (x : OGMR.Token nM nCV Locus),
          x ∈ matched → (x.zeroHops < nCV ↔ t.zeroHops < nCV)) ∧
        (t.zeroHops < nCV → head.zeroHops < nCV) ∧
          head.refScale =
              List.foldl (fun a x => OGMR.fmax a x.refScale) t.refScale matched ∧
            ∀ (r : Rat),
              t.refScale = r →
                (∀ (x : OGMR.Token nM nCV Locus), x ∈ matched → x.refScale = r) →
                  head.refScale = r
```

```lean
theorem OGMR.engine_zero_step_no_internal_transfer :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (clex : OGMR.CompiledLexicon nM nC)
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg W Locus),
    vr.run.status = OGMR.RunStatus.active →
      have p := OGMR.stepRunStage1 clex adp cfg (OGMR.stepRunStage0 clex adp cfg vr 0) 0;
      have wave :=
        OGMR.vrRunStage2Wave clex adp cfg p.fst 0 [] p.snd
          (p.fst.run.intBufs.length + cg.edges.length + p.snd + 16);
      have after := OGMR.vrResolveCascade clex adp cfg wave.fst 0 wave.snd.fst;
      have flushed :=
        OGMR.vrFlushPersistentUnhandled adp
          (match cfg.stepMode with
          | OGMR.StepMode.fixed => after.fst
          | OGMR.StepMode.exactSubstep => OGMR.vrDecayAllNodes adp cfg after.fst 0 true);
      have st := OGMR.vrEmitMaxActDiag adp cfg [] 0 after.snd flushed;
      wave.snd.snd = [] ∧
        (∀ (ib : OGMR.IntBuf nM nCV Locus),
            ib ∈ p.fst.run.intBufs →
              ∀ (b : Rat),
                ib.bandwidth = OGMR.Bandwidth.finite b →
                  OGMR.sliceQty ib.q 0 (OGMR.clampBandwidth ib.bandwidth) = 0) ∧
          OGMR.stepRunCore clex cg adp cfg vr 0 =
            OGMR.vrCheckTerminationAndFlush adp
              (OGMR.vrCloseDrainedChannels adp st.fst 0 st.snd)
```

</details>

<a id="proof-lifecycle_termination"></a>
#### Termination, Keep-Alive, Sub-Epsilon Protection, and Cycle Cutoff

**Primary Lean 4 Declaration**: `OGMR.engine_stepRunCore_finished_exact_conservation` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Stage-3 Keep-Alive and Dead-State Flush | `OGMR.engine_stage3_keepAlive_and_flush` |
| Sub-Epsilon LIF Protection Under Live Upstream | `OGMR.engine_lif_trickle_protection_exact` |
| Dead-Upstream Dust Removal After Full Integration | `OGMR.engine_final_decay_dust` |
| Cycle Dust Cutoff vs DAG Preservation | `OGMR.engine_quantumEpsilon_cycle_vs_dag` |
| Local Clean Charge at the Firing Node | `OGMR.engine_clean_firing_progress` |
| Rejection History Across a Threshold Bridge | `OGMR.engine_bridge_rejection_history` |
| Union of Rejection Histories | `OGMR.engine_mergeRejections_mem_iff` |
| Rejected Inflow Preserves Zero Clean Charge | `OGMR.engine_accumulate_rejected_clean_zero` |
| Global Clean Charge Across LIF Firing | `OGMR.engine_fire_totalCleanCharge` |
| Clean Charge Through Routers | `OGMR.engine_route_totalCleanCharge` |
| Clean Charge Through LIF Integration | `OGMR.engine_accumulate_totalCleanCharge` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.engine_stepRunCore_finished_exact_conservation</code> + 11 property theorems)</summary>

```lean
theorem OGMR.engine_stepRunCore_finished_exact_conservation :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat),
    vr.run.status = OGMR.RunStatus.active →
      (OGMR.stepRunCore clex cg adp cfg vr dTau).run.status = OGMR.RunStatus.finished →
        have res := OGMR.stepRunCore clex cg adp cfg vr dTau;
        OGMR.AllBoundaryClosed res.run ∧
          ∀ (m : Fin nM),
            OGMR.physicalHeld cg res.run m = 0 ∧
              (res.run.ledger m).inflow + (res.run.ledger m).convIn =
                (res.run.ledger m).absorbed + (res.run.ledger m).unhandled +
                    (res.run.ledger m).cancelled +
                  (res.run.ledger m).convOut
```

```lean
theorem OGMR.engine_stage3_keepAlive_and_flush :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    have isCancelled := decide (vr.run.status = OGMR.RunStatus.cancelled);
    have hasOpenIn := vr.run.inChannels.any fun c => !c.closed;
    have hasOpenOut := vr.run.outChannels.any fun c => !c.closed;
    have hasOpenUnh := vr.run.unhandledChs.any fun c => !c.closed;
    have hasIntBuf := vr.run.intBufs.any fun b => decide (b.q > 0);
    have hasPending := !vr.run.pendingTokens.isEmpty;
    have hasReadyLif := OGMR.hasReadyLifNode cg vr.run;
    have hasLeaking :=
      (List.finRange nCV).any fun v =>
        match cg.nodes v with
        | OGMR.CoreNode.lif measure threshold gamma =>
          decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
        | x => false;
    have keepAlive :=
      isCancelled || hasOpenIn || hasOpenOut || hasOpenUnh || hasIntBuf || hasPending ||
          hasReadyLif ||
        hasLeaking;
    (keepAlive = true → OGMR.vrCheckTerminationAndFlush adp vr = vr) ∧
      (vr.run.status = OGMR.RunStatus.active →
        keepAlive = false →
          have res := OGMR.vrCheckTerminationAndFlush adp vr;
          res.run.status = OGMR.RunStatus.finished ∧
            OGMR.AllBoundaryClosed res.run ∧
              (∀ (m : Fin nM), OGMR.physicalHeld cg res.run m = 0) ∧
                ∀ (v : Fin nCV), res.run.nodeAcc v = 0)
```

```lean
theorem OGMR.engine_lif_trickle_protection_exact :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (dTau : Rat)
    (useRemaining : Bool) (cur : OGMR.VerifiedRun cg W Locus) (v : Fin nCV) (m : Fin nM)
    (theta gamma : Rat),
    cg.nodes v = OGMR.CoreNode.lif m theta gamma →
      gamma > 0 ∧ cur.run.nodeAcc v > 0 ∧ cur.run.nodeAcc v < theta →
        (0 <
            if useRemaining = true then OGMR.clampNonneg (dTau - cur.run.nodeDecayedDt v)
            else dTau) →
          have effDt :=
            if useRemaining = true then OGMR.clampNonneg (dTau - cur.run.nodeDecayedDt v)
            else dTau;
          have curA := cur.run.nodeAcc v;
          have rawDelta :=
            (1 - OGMR.fclamp (cfg.decayModel.eval gamma effDt).fst 0 1) * curA;
          have qEps := OGMR.clampNonneg cfg.quantumEpsilon;
          have afterLeak := fun delta =>
            have leaked := OGMR.vrLeakNode adp cur v delta effDt true;
            OGMR.vrSetNodeDecayedDt leaked fun u =>
              if u = v then dTau else leaked.run.nodeDecayedDt u;
          (OGMR.upstreamLiveFor cg cur.run v = true →
              OGMR.decayVisit adp cfg dTau useRemaining cur v = afterLeak rawDelta) ∧
            (OGMR.upstreamLiveFor cg cur.run v = false →
              qEps > 0 →
                curA - rawDelta < qEps * theta →
                  OGMR.decayVisit adp cfg dTau useRemaining cur v = afterLeak curA)
```

```lean
theorem OGMR.engine_final_decay_dust :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (cfg : OGMR.RunConfig) (dt : Rat)
    (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV) (m : Fin nM) (th gm : Rat),
    0 < dt →
      cg.nodes v = OGMR.CoreNode.lif m th gm →
        0 < gm →
          0 < vr.run.nodeAcc v →
            vr.run.nodeAcc v < th →
              OGMR.upstreamLiveFor cg vr.run v = false →
                0 < OGMR.clampNonneg cfg.quantumEpsilon →
                  vr.run.nodeAcc v < OGMR.clampNonneg cfg.quantumEpsilon * th →
                    vr.run.nodeDecayedDt v = dt →
                      (OGMR.vrDecayAllNodes adp cfg vr dt true).run.nodeAcc v = 0
```

```lean
theorem OGMR.engine_quantumEpsilon_cycle_vs_dag :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus)
    (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
    (ht : vr.run.pendingTokens = t :: ts) (dTau qEps : Rat),
    (t.zeroHops < nCV →
        have res := OGMR.vrRouteHeadInternal adp vr dTau qEps ⋯;
        have rem := (OGMR.allocateEdges (OGMR.coreOutEdges cg t.targetNode) t.amount).snd;
        (res.run.ledger t.measureId).unhandled =
          (vr.run.ledger t.measureId).unhandled + rem) ∧
      (t.zeroHops ≥ nCV →
        qEps > 0 →
          t.amount < qEps * t.refScale →
            have res := OGMR.vrRouteHeadInternal adp vr dTau qEps ⋯;
            res.run.pendingTokens = ts ∧
              (res.run.ledger t.measureId).unhandled =
                (vr.run.ledger t.measureId).unhandled + t.amount)
```

```lean
theorem OGMR.engine_clean_firing_progress :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV)
    (amt dt : Rat) (loc : L) (es : List (OGMR.CoreEdge nCV)) (ha : 0 < amt)
    (hle : amt ≤ vr.run.nodeAcc v),
    0 < vr.run.nodeCleanAcc v →
      (OGMR.vrFireFromNode adp vr v amt dt loc es ⋯).run.nodeCleanAcc v <
        vr.run.nodeCleanAcc v
```

```lean
theorem OGMR.engine_bridge_rejection_history :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV)
    (amt dt : Rat) (loc : L) (e : OGMR.CoreEdge nCV),
    e.weight = 1 →
      e.bandwidth = OGMR.Bandwidth.infinite →
        ∀ (ha : 0 < amt) (hle : amt ≤ vr.run.nodeAcc v),
          vr.run.nodeCleanAcc v = 0 →
            have res := OGMR.vrFireFromNode adp vr v amt dt loc [e] ⋯;
            (∃ t,
                res.run.pendingTokens = t :: vr.run.pendingTokens ∧
                  t.targetNode = e.toNode ∧
                    t.amount = amt ∧
                      t.zeroRejected = vr.run.nodeZeroRejected v ∧
                        (OGMR.ZeroVisit.node e.toNode ∈ vr.run.nodeZeroRejected v →
                          OGMR.ZeroVisit.node t.targetNode ∈ t.zeroRejected)) ∧
              res.run.nodeZeroRejected v =
                if vr.run.nodeAcc v - amt = 0 then [] else vr.run.nodeZeroRejected v
```

```lean
theorem OGMR.engine_mergeRejections_mem_iff :
  ∀ {α : Type} [inst : DecidableEq α] (old incoming : List α) (a k : Rat),
    0 < a →
      0 < k →
        ∀ (x : α), x ∈ OGMR.mergeRejections a k old incoming ↔ x ∈ old ∨ x ∈ incoming
```

```lean
theorem OGMR.engine_accumulate_rejected_clean_zero :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (adp : OGMR.Adapter nM nC W L) (decay : OGMR.DecayModel)
    (vr : OGMR.VerifiedRun cg W L) (gamma : Rat) (t : OGMR.Token nM nCV L)
    (ts : List (OGMR.Token nM nCV L)) (ht : vr.run.pendingTokens = t :: ts)
    (hm : t.measureId = (cg.nodes t.targetNode).measure),
    t.zeroRejected.isEmpty = false →
      vr.run.nodeCleanAcc t.targetNode = 0 →
        (OGMR.vrAccumulateHeadToNode adp decay vr gamma ⋯).run.nodeCleanAcc t.targetNode =
          0
```

```lean
theorem OGMR.engine_fire_totalCleanCharge :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV)
    (amt dt : Rat) (loc : L) (es : List (OGMR.CoreEdge nCV))
    (ha : 0 ≤ amt ∧ amt ≤ vr.run.nodeAcc v),
    have r := (OGMR.vrFireFromNode adp vr v amt dt loc es ha).run;
    have m0 := (cg.nodes v).measure;
    (∀ (m : Fin nM), OGMR.totalCleanCharge cg r m ≤ OGMR.totalCleanCharge cg vr.run m) ∧
      (0 < vr.run.nodeCleanAcc v →
          vr.run.nodeCleanAcc v < amt →
            OGMR.totalCleanCharge cg r m0 < OGMR.totalCleanCharge cg vr.run m0) ∧
        (vr.run.nodeCleanAcc v < amt →
          ∃ added,
            r.pendingTokens = added ++ vr.run.pendingTokens ∧
              ∀ (t : OGMR.Token nM nCV L), t ∈ added → t.cleanCredit = false)
```

```lean
theorem OGMR.engine_route_totalCleanCharge :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (dt eps : Rat)
    (ht : ∃ t ts, vr.run.pendingTokens = t :: ts) (m : Fin nM),
    OGMR.totalCleanCharge cg (OGMR.vrRouteHeadInternal adp vr dt eps ht).run m ≤
      OGMR.totalCleanCharge cg vr.run m
```

```lean
theorem OGMR.engine_accumulate_totalCleanCharge :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (adp : OGMR.Adapter nM nC W L) (decay : OGMR.DecayModel)
    (vr : OGMR.VerifiedRun cg W L) (gamma : Rat) (t : OGMR.Token nM nCV L)
    (ts : List (OGMR.Token nM nCV L)) (ht : vr.run.pendingTokens = t :: ts)
    (hm : t.measureId = (cg.nodes t.targetNode).measure),
    have r := (OGMR.vrAccumulateHeadToNode adp decay vr gamma ⋯).run;
    (∀ (m : Fin nM), OGMR.totalCleanCharge cg r m ≤ OGMR.totalCleanCharge cg vr.run m) ∧
      (t.cleanCredit = false → r.nodeCleanAcc = vr.run.nodeCleanAcc)
```

</details>

<a id="proof-lifecycle_cancel_wake"></a>
#### Cancellation, Control-Volume Hold, and Closure Unsealing

**Primary Lean 4 Declaration**: `OGMR.engine_cancelRun_exact_trace` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Control-Volume Hold Sealing and Closure Unsealing | `OGMR.engine_controlVolume_hold_and_close_unseal_exact` |
| Stage-2 Control-Volume OUT Settlement Trace | `OGMR.engine_settleOutChAt_exact_trace` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.engine_cancelRun_exact_trace</code> + 2 property theorems)</summary>

```lean
theorem OGMR.engine_cancelRun_exact_trace :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus),
    vr.run.status = OGMR.RunStatus.active →
      have res := OGMR.cancelRunCore cg (OGMR.traceAdapter adp) vr;
      have expectedCloses :=
        OGMR.cancelInCloseEvents vr.run.sourceTag vr.run.inChannels ++
          OGMR.cancelOutCloseEvents vr.run.sourceTag vr.run.outChannels;
      have expectedResiduals := OGMR.cancelResidualEvents cg vr.run;
      res.run.status = OGMR.RunStatus.cancelled ∧
        OGMR.AllBoundaryClosed res.run ∧
          res.world.snd = vr.world.snd ++ expectedCloses ++ expectedResiduals ∧
            (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                ev ∈ expectedCloses →
                  ev.isClose = true ∧
                    ev.isOpen = false ∧
                      ev.isStep = false ∧
                        ev.isMergeLoci = false ∧
                          ev.isDiagnostic = false ∧ ev.isCancelResidual = false) ∧
              (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                  ev ∈ expectedResiduals →
                    ev.isCancelResidual = true ∧
                      ev.isOpen = false ∧
                        ev.isStep = false ∧
                          ev.isClose = false ∧
                            ev.isMergeLoci = false ∧ ev.isDiagnostic = false) ∧
                (∀ (m : Fin nM), OGMR.physicalHeld cg res.run m = 0) ∧
                  (∀ (m : Fin nM),
                      res.run.ledger m =
                        have __src := vr.run.ledger m;
                        { inflow := __src.inflow, convIn := __src.convIn,
                          convOut := __src.convOut, absorbed := __src.absorbed,
                          unhandled := __src.unhandled,
                          cancelled :=
                            (vr.run.ledger m).cancelled +
                              OGMR.physicalHeld cg vr.run m }) ∧
                    ∀ (m : Fin nM),
                      OGMR.sumCancelResidualEvents expectedResiduals m =
                        OGMR.physicalHeld cg vr.run m
```

```lean
theorem OGMR.engine_controlVolume_hold_and_close_unseal_exact :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg W Locus) (cid : OGMR.ChannelId) (dTau : Rat)
    (pre : List (OGMR.OutChState nM nC nCV Locus)) (ch : OGMR.OutChState nM nC nCV Locus)
    (suf : List (OGMR.OutChState nM nC nCV Locus)),
    OGMR.splitActiveOutCh cid vr.run.outChannels = some (pre, ch, suf) →
      have p := OGMR.mkSettleOutPre cg ch dTau;
      have streamInfo :=
        { channelId := ch.channelId, measureId := ch.measureId,
          conceptId := some ch.conceptId, params := ch.params, dTau := p.dt,
          budget := p.budget, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
          sourceTag := vr.run.sourceTag };
      have rep := (adp.outChannelStream vr.world streamInfo).snd;
      have q := OGMR.mkSettleOutPost ch p rep;
      have res := OGMR.vrSettleOutChAt adp vr cid dTau;
      (p.isPulse = false →
          p.dq = 0 →
            rep.shouldClose = false →
              0 < ch.q →
                res.run.outChannels = pre ++ q.chNext :: suf ∧
                  q.chNext.closed = false ∧
                    q.chNext.q = ch.q ∧
                      q.chNext.steppedThisTick = true ∧
                        res.run.intBufs = vr.run.intBufs ∧
                          res.run.pendingTokens = vr.run.pendingTokens ∧
                            res.run.unhandledChs = vr.run.unhandledChs ∧
                              res.run.nextChannelId = vr.run.nextChannelId ∧
                                res.run.ledger = vr.run.ledger ∧
                                  ∀ (se : List Nat) (dt' : Rat),
                                    OGMR.pickNextStage2Item cg res.run se dt' ≠
                                      some (OGMR.Stage2Choice.outCh cid)) ∧
        (p.isPulse = false →
          rep.shouldClose = true →
            res.run.outChannels = pre ++ q.chNext :: suf ∧
              q.chNext.closed = true ∧
                q.chNext.q = 0 ∧
                  q.chNext.steppedThisTick = false ∧
                    (∀ (se : List Nat) (dt' : Rat),
                        OGMR.pickNextStage2Item cg res.run se dt' ≠
                          some (OGMR.Stage2Choice.outCh cid)) ∧
                      (∀ (dt' : Rat), OGMR.vrSettleOutChAt adp res cid dt' = res) ∧
                        (p.dq = 0 →
                          q.dq' = 0 ∧
                            q.consumed = 0 ∧
                              q.out.mu_flow = 0 ∧
                                OGMR.sumList q.out.mu_matches + q.out.mu_rest = ch.q ∧
                                  ∀ (m : Fin nM),
                                    (res.run.ledger m).absorbed =
                                      (vr.run.ledger m).absorbed))
```

```lean
theorem OGMR.engine_settleOutChAt_exact_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus)
    (targetChId : OGMR.ChannelId) (dTau : Rat)
    (pre : List (OGMR.OutChState nM nC nCV Locus)) (ch : OGMR.OutChState nM nC nCV Locus)
    (suf : List (OGMR.OutChState nM nC nCV Locus)),
    OGMR.splitActiveOutCh targetChId vr.run.outChannels = some (pre, ch, suf) →
      have p := OGMR.mkSettleOutPre cg ch dTau;
      have stepEv :=
        if p.isPulse = true then
          OGMR.CallbackEvent.outChannelPulse
            { channelId := ch.channelId, measureId := ch.measureId,
              conceptId := some ch.conceptId, params := ch.params, budget := p.budget,
              inLocus := ch.inLocus, outLocus := ch.effOutLocus,
              sourceTag := vr.run.sourceTag }
        else
          OGMR.CallbackEvent.outChannelStream
            { channelId := ch.channelId, measureId := ch.measureId,
              conceptId := some ch.conceptId, params := ch.params, dTau := p.dt,
              budget := p.budget, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
              sourceTag := vr.run.sourceTag };
      have rep :=
        if p.isPulse = true then
          (adp.outChannelPulse vr.world.fst
              { channelId := ch.channelId, measureId := ch.measureId,
                conceptId := some ch.conceptId, params := ch.params, budget := p.budget,
                inLocus := ch.inLocus, outLocus := ch.effOutLocus,
                sourceTag := vr.run.sourceTag }).snd
        else
          (adp.outChannelStream vr.world.fst
              { channelId := ch.channelId, measureId := ch.measureId,
                conceptId := some ch.conceptId, params := ch.params, dTau := p.dt,
                budget := p.budget, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
                sourceTag := vr.run.sourceTag }).snd;
      have q := OGMR.mkSettleOutPost ch p rep;
      have emitLoc := rep.newOutLocus.getD ch.effOutLocus;
      have closeEvs :=
        if (p.isPulse || rep.shouldClose) = true then
          [OGMR.CallbackEvent.outChannelClose
              { channelId := ch.channelId, measureId := ch.measureId,
                conceptId := ch.conceptId,
                reason :=
                  if p.isPulse = true then OGMR.CloseReason.depleted
                  else OGMR.CloseReason.byWorld,
                params := ch.params, inLocus := ch.inLocus, outLocus := emitLoc,
                sourceTag := vr.run.sourceTag }]
        else [];
      have res := OGMR.vrSettleOutChAt (OGMR.traceAdapter adp) vr targetChId dTau;
      (∃ sUnh,
          res.world.snd =
              vr.world.snd ++ [stepEv] ++
                    OGMR.outStepDiagEvents ch.channelId p.budget vr.run.sourceTag rep ++
                  sUnh ++
                closeEvs ∧
            (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                ev ∈ OGMR.outStepDiagEvents ch.channelId p.budget vr.run.sourceTag rep →
                  ev.isDiagnostic = true) ∧
              ∀ (ev : OGMR.CallbackEvent nM nC Locus),
                ev ∈ sUnh → ev.isUnhEvent = true ∧ ev.isConceptStep = false) ∧
        res.run.outChannels = pre ++ q.chNext :: suf ∧
          q.chNext.inLocus = ch.inLocus ∧
            q.chNext.effOutLocus = emitLoc ∧
              q.chNext.closed = (p.isPulse || rep.shouldClose) ∧
                (res.run.ledger ch.measureId).absorbed =
                  (vr.run.ledger ch.measureId).absorbed + q.consumed
```

</details>

<a id="proof-lifecycle_clamping"></a>
#### Terminal Dissipation Sink, Status Guards, and Clamping

**Primary Lean 4 Declaration**: `OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| OUT(NONE) Reply Independence | `OGMR.engine_unhandled_unrefusable_firewall` |
| Discrete Unhandled Sink Trace | `OGMR.engine_emitUnhandled_discrete_exact_trace` |
| Persistent Sink Flush Independence and Trace | `OGMR.engine_flushPersistentUnhandled_firewall_and_trace` |
| Unhandled Accounting on Leak and Drop | `OGMR.engine_unhandled_entry_ledger_exact` |
| Status Validation and Terminal Rejection | `OGMR.engine_status_checks_exact` |
| Active Support of Conversion Losses | `OGMR.engine_conversion_terminal_trace` |
| Active Support of Router Deficits and Dust | `OGMR.engine_router_terminal_trace` |
| Blocked OUT Feed and Terminal Channel Reuse | `OGMR.engine_blocked_feed_trace` |
| Blocked OUT Dispatch Before Dust Cutoff | `OGMR.engine_blocked_pending_trace` |
| Locus Fiber Separation (inLocus vs outLocus) | `OGMR.engine_out_locus_fiber_isolation` |
| Match-Gain Normalization and Ratio Preservation | `OGMR.engine_normalizeMatches_ratio_exact` |
| Stage-1 IN Supply Clamping and Accounting | `OGMR.engine_stepInChannel_supply_clamped` |
| BANDWIDTH_CLAMPED Diagnostic Condition | `OGMR.engine_diag_bandwidthClamped_on_open` |
| SUPPLIED_CLAMPED Diagnostic Condition | `OGMR.engine_diag_suppliedClamped_on_inStep` |
| ACTIVATION_LIMIT_HIT Diagnostic Condition | `OGMR.engine_diag_activationLimitHit_iff` |
| OUT Step Clamping Diagnostics | `OGMR.engine_diag_outStep_consumed_and_matchGain_exact` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick</code> + 16 property theorems)</summary>

```lean
theorem OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg W Locus),
    (OGMR.MetaTheorems.flushedUnhandledChannels vr.run).Nodup ∧
      (∀ (w0 : W) (initLocus : Locus) (tag runId : Nat),
          OGMR.UnhandledNonneg (OGMR.createRunCore cg w0 initLocus tag runId).run) ∧
        (OGMR.UnhandledNonneg (OGMR.vrFlushPersistentUnhandled adp vr).run ∧
            ∀ (u : OGMR.UnhandledChState nM Locus),
              u ∈ (OGMR.vrFlushPersistentUnhandled adp vr).run.unhandledChs →
                (!u.closed) = true → u.pendingAmt = 0) ∧
          ∀ (clex : OGMR.CompiledLexicon nM nC) (cfg : OGMR.RunConfig) (dTau : Rat),
            OGMR.UnhandledNonneg (OGMR.stepRunCore clex cg adp cfg vr dTau).run
```

```lean
theorem OGMR.engine_unhandled_unrefusable_firewall :
  ∀ {nM nC : Nat} {W1 W2 Locus : Type} (adp1 : OGMR.Adapter nM nC W1 Locus) (w1 : W1)
    (adp2 : OGMR.Adapter nM nC W2 Locus) (w2 : W2) (nextId : OGMR.ChannelId)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat)
    (locus : Locus) (persistKey : Option OGMR.UnhandledKey) (srcTag : optParam Nat 0),
    have r1 := OGMR.emitUnhandled adp1 w1 nextId chs m dTau amt locus persistKey srcTag;
    have r2 := OGMR.emitUnhandled adp2 w2 nextId chs m dTau amt locus persistKey srcTag;
    r1.snd.fst = r2.snd.fst ∧
      List.map
          (fun u =>
            (u.channelId, u.key, u.measureId, u.fedThisTick, u.closed, u.pendingAmt,
              u.pendingDt))
          r1.snd.snd =
        List.map
          (fun u =>
            (u.channelId, u.key, u.measureId, u.fedThisTick, u.closed, u.pendingAmt,
              u.pendingDt))
          r2.snd.snd
```

```lean
theorem OGMR.engine_emitUnhandled_discrete_exact_trace :
  ∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (tr : List (OGMR.CallbackEvent nM nC Locus)) (nextId : OGMR.ChannelId)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat),
    0 < amt →
      ∀ (locus : Locus) (srcTag : Nat),
        have eu :=
          OGMR.emitUnhandled (OGMR.traceAdapter adp) (w, tr) nextId chs m dTau amt locus
            none srcTag;
        eu.fst.snd =
            tr ++
              [OGMR.CallbackEvent.outChannelPulse
                  { channelId := nextId, measureId := m, conceptId := none, budget := amt,
                    inLocus := locus, outLocus := locus, sourceTag := srcTag }] ∧
          eu.snd.fst = nextId + 1 ∧ eu.snd.snd = chs
```

```lean
theorem OGMR.engine_flushPersistentUnhandled_firewall_and_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W1 W2 Locus : Type}
    (adp1 : OGMR.Adapter nM nC W1 Locus) (vr1 : OGMR.VerifiedRun cg W1 Locus)
    (adp2 : OGMR.Adapter nM nC W2 Locus) (vr2 : OGMR.VerifiedRun cg W2 Locus),
    vr1.run = vr2.run →
      ∀ (adpT : OGMR.Adapter nM nC W1 Locus)
        (vrT : OGMR.VerifiedRun cg (W1 × List (OGMR.CallbackEvent nM nC Locus)) Locus),
        (OGMR.vrFlushPersistentUnhandled adp1 vr1).run =
            (OGMR.vrFlushPersistentUnhandled adp2 vr2).run ∧
          (OGMR.vrFlushPersistentUnhandled (OGMR.traceAdapter adpT) vrT).world.snd =
              vrT.world.snd ++
                OGMR.flushUnhandledStepEvents vrT.run.sourceTag vrT.run.unhandledChs ∧
            ∀ (ev : OGMR.CallbackEvent nM nC Locus),
              ev ∈ OGMR.flushUnhandledStepEvents vrT.run.sourceTag vrT.run.unhandledChs →
                ev.isStep = true ∧
                  ev.isOpen = false ∧ ev.isClose = false ∧ ev.isConceptStep = false
```

```lean
theorem OGMR.engine_unhandled_entry_ledger_exact :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    (∀ (v : Fin nCV) (delta dTau : Rat) (isCont : Bool),
        have d := OGMR.fclamp delta 0 (vr.run.nodeAcc v);
        0 < d →
          ((OGMR.vrLeakNode adp vr v delta dTau isCont).run.ledger
                (cg.nodes v).measure).unhandled =
            (vr.run.ledger (cg.nodes v).measure).unhandled + d) ∧
      ∀ (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
        (ht : vr.run.pendingTokens = t :: ts) (dTau : Rat)
        (pKey : Option OGMR.UnhandledKey),
        ((OGMR.vrDropHeadUnhandled adp vr t ts ht dTau pKey).run.ledger
              t.measureId).unhandled =
          (vr.run.ledger t.measureId).unhandled + t.amount
```

```lean
theorem OGMR.engine_status_checks_exact :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus),
    (∀ (dTau : Rat),
        dTau < 0 →
          OGMR.stepRunChecked clex cg adp cfg vr dTau =
            Except.error OGMR.ApiStatus.invalidArgument) ∧
      (vr.run.status = OGMR.RunStatus.active →
          ∀ (dTau : Rat),
            0 ≤ dTau →
              OGMR.stepRunChecked clex cg adp cfg vr dTau =
                Except.ok (OGMR.stepRunCore clex cg adp cfg vr dTau)) ∧
        (vr.run.status = OGMR.RunStatus.active →
            OGMR.cancelRunChecked cg adp vr = Except.ok (OGMR.cancelRunCore cg adp vr)) ∧
          (vr.run.status ≠ OGMR.RunStatus.active →
            (∀ (dTau : Rat),
                0 ≤ dTau →
                  OGMR.stepRunChecked clex cg adp cfg vr dTau =
                    Except.error OGMR.ApiStatus.invalidState) ∧
              OGMR.cancelRunChecked cg adp vr = Except.error OGMR.ApiStatus.invalidState)
```

```lean
theorem OGMR.engine_conversion_terminal_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L)
    (t : OGMR.Token nM nCV L) (ts : List (OGMR.Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (e : OGMR.ConvEdge nM Rat)
    (hm : t.measureId = e.u) (avail : Rat),
    OGMR.TokenTerminalTrace adp vr
      (OGMR.vrConvertHeadHop (OGMR.traceAdapter adp) vr e avail ⋯) t avail
      (OGMR.fclamp e.loss 0 1 * t.amount)
      (OGMR.UnhandledKey.convLoss (↑t.targetNode) (↑e.u) (↑e.v) t.streamKey)
```

```lean
theorem OGMR.engine_router_terminal_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L)
    (t : OGMR.Token nM nCV L) (ts : List (OGMR.Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (avail eps : Rat),
    have dust :=
      decide (t.zeroHops ≥ nCV) && decide (eps > 0) &&
        decide (t.amount < eps * t.refScale);
    have spill :=
      if dust = true then t.amount
      else (OGMR.allocateEdges (OGMR.coreOutEdges cg t.targetNode) t.amount).snd;
    OGMR.TokenTerminalTrace adp vr
      (OGMR.vrRouteHeadInternal (OGMR.traceAdapter adp) vr avail eps ⋯) t avail spill
      (OGMR.UnhandledKey.routerSpill (↑t.targetNode) t.streamKey)
```

```lean
theorem OGMR.engine_blocked_feed_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (adp : OGMR.Adapter nM nC W L)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L)
    (t : OGMR.Token nM nCV L) (ts : List (OGMR.Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (cid : Fin nC) (ps : List Rat)
    (bw : OGMR.Bandwidth Rat) (tick : Rat),
    t.blockedAt t.targetNode = true →
      have res := OGMR.vrFeedHeadToOutCh (OGMR.traceAdapter adp) vr ⋯ cid ps bw tick;
      res = OGMR.vrDropBlockedOutHead (OGMR.traceAdapter adp) vr t ts ht tick ∧
        res.run.outChannels = vr.run.outChannels ∧
          res.run.pendingTokens = ts ∧
            OGMR.TokenTerminalTrace adp vr res t (OGMR.fmin t.remDt tick) t.amount
              (OGMR.UnhandledKey.restSpill (↑t.targetNode) t.streamKey)
```

```lean
theorem OGMR.engine_blocked_pending_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (clex : OGMR.CompiledLexicon nM nC) (adp : OGMR.Adapter nM nC W L)
    (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L) (tick : Rat)
    (fuel : Nat) (defer : Option (List Nat)) (t : OGMR.Token nM nCV L)
    (ts : List (OGMR.Token nM nCV L))
    (ht : (OGMR.vrPromoteCascadeReady cg cfg defer tick vr).run.pendingTokens = t :: ts)
    (cid : Fin nC) (ps : List Rat) (bw : OGMR.Bandwidth Rat),
    cg.nodes t.targetNode = OGMR.CoreNode.worldOut t.measureId cid ps bw →
      (OGMR.coalesceHeadTokens cg t ts).fst.blockedAt t.targetNode = true →
        let vp := OGMR.vrPromoteCascadeReady cg cfg defer tick vr;
        have vc := OGMR.vrCoalesceWithHead cg vp t ts ht;
        have x := (OGMR.coalesceHeadTokens cg t ts).fst;
        have xs := (OGMR.coalesceHeadTokens cg t ts).snd;
        ∃ res,
          OGMR.vrResolvePendingStep clex (OGMR.traceAdapter adp) cfg vr tick fuel defer =
              Sum.inr (res, fuel) ∧
            res.run.outChannels = vc.run.outChannels ∧
              res.run.pendingTokens = xs ∧
                OGMR.TokenTerminalTrace adp vc res x (OGMR.fmin x.remDt tick) x.amount
                  (OGMR.UnhandledKey.restSpill (↑t.targetNode) x.streamKey)
```

```lean
theorem OGMR.engine_out_locus_fiber_isolation :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat) (cid : OGMR.ChannelId),
    (∀ (srcTag : Nat) (initLoc : Locus) (entryCount : Nat)
        (acc : W × List (OGMR.InChState nM nCV Locus) × OGMR.ChannelId)
        (p : OGMR.InEntryDef nM nCV),
        List.map OGMR.InChState.inLocus
            (OGMR.openAutoInStep adp srcTag initLoc entryCount acc p).snd.fst =
          List.map OGMR.InChState.inLocus acc.snd.fst ++ [initLoc]) ∧
      List.map OGMR.InChState.inLocus (OGMR.stepInChOne adp dt vr cid).run.inChannels =
          List.map OGMR.InChState.inLocus vr.run.inChannels ∧
        List.map OGMR.OutChState.inLocus
              (OGMR.vrSettleOutChAt adp vr cid dt).run.outChannels =
            List.map OGMR.OutChState.inLocus vr.run.outChannels ∧
          ∀ (w w' : W) (t : OGMR.Token nM nCV Locus) (tickDt : Rat)
            (cs cs' : List (OGMR.OutChState nM nC nCV Locus)) (hitId : OGMR.ChannelId),
            OGMR.refillOutCh adp w t tickDt cs = some (w', cs', hitId) →
              List.map OGMR.OutChState.outLocus cs' =
                  List.map OGMR.OutChState.outLocus cs ∧
                List.map OGMR.OutChState.hasCustomOutLocus cs' =
                    List.map OGMR.OutChState.hasCustomOutLocus cs ∧
                  List.map
                      (fun c =>
                        if c.hasCustomOutLocus = true then some c.effOutLocus else none)
                      cs' =
                    List.map
                      (fun c =>
                        if c.hasCustomOutLocus = true then some c.effOutLocus else none)
                      cs
```

```lean
theorem OGMR.engine_normalizeMatches_ratio_exact :
  ∀ {Locus : Type} (ms : List (OGMR.MatchReport Locus)),
    (OGMR.normalizeMatches ms).length = ms.length ∧
      (OGMR.sumList (List.map (fun r => OGMR.clampNonneg r.gain) ms) ≤ 1 →
          ∀ (i : Nat) (hi : i < ms.length),
            (OGMR.normalizeMatches ms)[i].gain = OGMR.clampNonneg ms[i].gain) ∧
        ∀ (i j : Nat) (hi : i < ms.length) (hj : j < ms.length),
          0 ≤ ms[i].gain →
            0 ≤ ms[j].gain →
              (OGMR.normalizeMatches ms)[i].gain * ms[j].gain =
                (OGMR.normalizeMatches ms)[j].gain * ms[i].gain
```

```lean
theorem OGMR.engine_stepInChannel_supply_clamped :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat),
    (∀ (cid : OGMR.ChannelId) (ch : OGMR.InChState nM nCV Locus),
        List.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))
              vr.run.inChannels =
            some ch →
          have dtPos := OGMR.clampNonneg dt;
          have budget :=
            if dtPos ≤ 0 then OGMR.Bandwidth.finite 0
            else
              match OGMR.clampBandwidth ch.bandwidth with
              | OGMR.Bandwidth.infinite => OGMR.Bandwidth.infinite
              | OGMR.Bandwidth.finite b => OGMR.Bandwidth.finite (b * dtPos);
          have stepInfo :=
            { channelId := ch.channelId, measureId := ch.measureId, dTau := dtPos,
              budget := budget, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
              sourceTag := vr.run.sourceTag };
          have rep := (adp.inChannelStep vr.world stepInfo).snd;
          have supplied :=
            match budget with
            | OGMR.Bandwidth.infinite => OGMR.clampNonneg rep.supply
            | OGMR.Bandwidth.finite cap => OGMR.fclamp rep.supply 0 cap;
          have res := OGMR.stepInChOne adp dt vr cid;
          0 ≤ supplied ∧
            (∀ (cap : Rat), budget = OGMR.Bandwidth.finite cap → supplied ≤ cap) ∧
              (dt ≤ 0 → budget = OGMR.Bandwidth.finite 0 ∧ supplied = 0) ∧
                (rep.supply ≤ 0 → supplied = 0) ∧
                  (supplied = 0 → res.run.pendingTokens = vr.run.pendingTokens) ∧
                    (0 < supplied →
                        ∃ tok,
                          res.run.pendingTokens = tok :: vr.run.pendingTokens ∧
                            tok.targetNode = ch.targetNode ∧
                              tok.measureId = ch.measureId ∧
                                tok.amount = supplied ∧
                                  tok.locus = rep.newOutLocus.getD ch.effOutLocus ∧
                                    tok.streamKey = OGMR.StreamKey.inCh ch.channelId ∧
                                      tok.isContinuous = true ∧
                                        tok.remDt = dtPos ∧ tok.spanDt = dtPos) ∧
                      ∀ (m : Fin nM),
                        (res.run.ledger m).inflow =
                          (vr.run.ledger m).inflow +
                            if m = ch.measureId then supplied else 0) ∧
      ∀ (m : Fin nM),
        (vr.run.ledger m).inflow ≤ ((OGMR.vrStepInChannels adp vr dt).run.ledger m).inflow
```

```lean
theorem OGMR.engine_diag_bandwidthClamped_on_open :
  ∀ {nM nC nCV : Nat} {W Locus : Type} [inst : DecidableEq Locus]
    (adp : OGMR.Adapter nM nC W Locus) (w : W),
    (∀ (srcTag : Nat) (initLoc : Locus) (entryCount : Nat)
        (chs : List (OGMR.InChState nM nCV Locus)) (cid : OGMR.ChannelId)
        (entry : OGMR.InEntryDef nM nCV),
        have openInfo :=
          { channelId := cid, measureId := entry.measure, entryIndex := chs.length,
            entryCount := entryCount, topologyBandwidth := entry.topoB,
            inLocus := initLoc, sourceTag := srcTag };
        have rep := (adp.inChannelOpen w openInfo).snd;
        have res :=
          OGMR.openAutoInStep (OGMR.diagRecorderAdapter adp) srcTag initLoc entryCount
            ((w, []), chs, cid) entry;
        (res.fst.snd =
            match rep.bandwidth with
            | OGMR.Bandwidth.infinite => []
            | OGMR.Bandwidth.finite b =>
              if b < 0 then
                [{ code := OGMR.DiagnosticCode.bandwidthClamped, channelId := cid,
                    reported := b, sourceTag := srcTag }]
              else []) ∧
          (∀ (d : OGMR.Diagnostic),
              d ∈ res.fst.snd ↔
                ∃ b,
                  rep.bandwidth = OGMR.Bandwidth.finite b ∧
                    b < 0 ∧
                      d =
                        { code := OGMR.DiagnosticCode.bandwidthClamped, channelId := cid,
                          reported := b, sourceTag := srcTag }) ∧
            ∃ ch,
              res.snd.fst = chs ++ [ch] ∧
                ch.bandwidth = OGMR.clampBandwidth rep.bandwidth ∧
                  ∀ (b : Rat),
                    rep.bandwidth = OGMR.Bandwidth.finite b →
                      b < 0 → ch.bandwidth = OGMR.Bandwidth.finite 0) ∧
      ∀ (cg : OGMR.CoreGraph nM nC nCV)
        (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus)
        (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
        (conceptId : Fin nC) (params : List Rat) (topoB : OGMR.Bandwidth Rat)
        (tickDt : Rat),
        vr.world = (w, []) →
          OGMR.refillOutCh adp w t tickDt vr.run.outChannels = none →
            have cid := vr.run.nextChannelId;
            have fk :=
              if t.isContinuous = true then OGMR.FlowKind.continuous
              else OGMR.FlowKind.pulse;
            have pLoc :=
              OGMR.resolvePoolLocus adp w t.locus none (OGMR.tokenWeightedLoci t);
            have openInfo :=
              { channelId := cid, flowKind := fk, measureId := t.measureId,
                conceptId := conceptId, params := params, topologyBandwidth := topoB,
                inLocus := pLoc.snd, sourceTag := vr.run.sourceTag };
            have rep := (adp.outChannelOpen pLoc.fst openInfo).snd;
            have res :=
              OGMR.vrFeedHeadToOutChWorldRun (OGMR.diagRecorderAdapter adp) vr t ts
                conceptId params topoB tickDt;
            (res.fst.snd =
                match rep.bandwidth with
                | OGMR.Bandwidth.infinite => []
                | OGMR.Bandwidth.finite b =>
                  if b < 0 then
                    [{ code := OGMR.DiagnosticCode.bandwidthClamped, channelId := cid,
                        reported := b, sourceTag := vr.run.sourceTag }]
                  else []) ∧
              (∀ (d : OGMR.Diagnostic),
                  d ∈ res.fst.snd ↔
                    ∃ b,
                      rep.bandwidth = OGMR.Bandwidth.finite b ∧
                        b < 0 ∧
                          d =
                            { code := OGMR.DiagnosticCode.bandwidthClamped,
                              channelId := cid, reported := b,
                              sourceTag := vr.run.sourceTag }) ∧
                ∃ ch,
                  res.snd.outChannels = vr.run.outChannels ++ [ch] ∧
                    ch.bandwidth = OGMR.clampBandwidth rep.bandwidth ∧
                      ∀ (b : Rat),
                        rep.bandwidth = OGMR.Bandwidth.finite b →
                          b < 0 → ch.bandwidth = OGMR.Bandwidth.finite 0
```

```lean
theorem OGMR.engine_diag_suppliedClamped_on_inStep :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus)
    (ch : OGMR.InChState nM nCV Locus) (dTau : Rat),
    vr.world = (w, []) →
      vr.run.inChannels = [ch] →
        ch.closed = false →
          have dt := OGMR.clampNonneg dTau;
          have budget :=
            if dt ≤ 0 then OGMR.Bandwidth.finite 0
            else
              match OGMR.clampBandwidth ch.bandwidth with
              | OGMR.Bandwidth.infinite => OGMR.Bandwidth.infinite
              | OGMR.Bandwidth.finite b => OGMR.Bandwidth.finite (b * dt);
          have rep :=
            (adp.inChannelStep w
                { channelId := ch.channelId, measureId := ch.measureId, dTau := dt,
                  budget := budget, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
                  sourceTag := vr.run.sourceTag }).snd;
          (OGMR.vrStepInChannels (OGMR.diagRecorderAdapter adp) vr dTau).world.snd =
            match budget with
            | OGMR.Bandwidth.infinite =>
              if rep.supply < 0 then
                [{ code := OGMR.DiagnosticCode.suppliedClamped, channelId := ch.channelId,
                    reported := rep.supply, sourceTag := vr.run.sourceTag }]
              else []
            | OGMR.Bandwidth.finite cap =>
              if rep.supply < 0 ∨ rep.supply > cap then
                [{ code := OGMR.DiagnosticCode.suppliedClamped, channelId := ch.channelId,
                    reported := rep.supply, clamped := OGMR.fclamp rep.supply 0 cap,
                    sourceTag := vr.run.sourceTag }]
              else []
```

```lean
theorem OGMR.engine_diag_activationLimitHit_iff :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (se : List Nat) (dt : Rat)
    (ff : Nat) (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus),
    have res := OGMR.vrEmitMaxActDiag (OGMR.diagRecorderAdapter adp) cfg se dt ff vr;
    have lim := ↑cfg.maxActivationsPerStep;
    have hit := ff = 0 ∧ OGMR.hasUnfinishedWork cg vr.run se dt = true;
    (res.snd = true ↔ hit) ∧
      (res.fst.world.snd =
            vr.world.snd ++
              [{ code := OGMR.DiagnosticCode.activationLimitHit,
                  channelId := OGMR.ChannelId.none, reported := lim, clamped := lim,
                  sourceTag := vr.run.sourceTag }] ↔
          hit) ∧
        (res.snd = false → res.fst.world.snd = vr.world.snd)
```

```lean
theorem OGMR.engine_diag_outStep_consumed_and_matchGain_exact :
  ∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (isPulse : Bool) (cid : OGMR.ChannelId) (m0 : Fin nM) (cId : Fin nC)
    (params : List Rat) (dt budget : Rat) (inLoc outLoc : Locus) (srcTag : Nat),
    have rep :=
      if isPulse = true then
        (adp.outChannelPulse w
            { channelId := cid, measureId := m0, conceptId := some cId, params := params,
              budget := budget, inLocus := inLoc, outLocus := outLoc,
              sourceTag := srcTag }).snd
      else
        (adp.outChannelStream w
            { channelId := cid, measureId := m0, conceptId := some cId, params := params,
              dTau := dt, budget := budget, inLocus := inLoc, outLocus := outLoc,
              sourceTag := srcTag }).snd;
    have matchHasNeg := rep.matchList.any fun r => decide (r.gain < 0);
    have matchPosSum :=
      OGMR.sumList (List.map (fun r => OGMR.clampNonneg r.gain) rep.matchList);
    have dCons :=
      if (decide (rep.consumed < 0) || decide (rep.consumed > budget)) = true then
        [{ code := OGMR.DiagnosticCode.consumedClamped, channelId := cid,
            reported := rep.consumed, clamped := OGMR.fclamp rep.consumed 0 budget,
            sourceTag := srcTag }]
      else [];
    have dMatch :=
      if (matchHasNeg || decide (matchPosSum > 1)) = true then
        [{ code := OGMR.DiagnosticCode.matchGainClamped, channelId := cid,
            reported := matchPosSum, clamped := OGMR.fclamp matchPosSum 0 1,
            sourceTag := srcTag }]
      else [];
    (OGMR.vrCallOutStep (OGMR.diagRecorderAdapter adp) (w, []) isPulse cid m0 cId params
            dt budget inLoc outLoc srcTag).fst.snd =
      dCons ++ dMatch
```

</details>

### 3.3 Tier 2 — Abstract Interface (`interface.md`)

<a id="proof-iface_multirun"></a>
#### Multi-Execution Context and Concurrent Isolation

**Primary Lean 4 Declaration**: `OGMR.ApiContract.MultiRunContext` (structure)

| Property | Lean 4 Theorem |
|---|---|
| Zero-Callback Execution Creation and Release | `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks` |
| Cross-Execution State Isolation and Terminal-State Guards | `OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv` |
| Execution.GetState Semantics | `OGMR.ApiContract.api_runGetState_exact` |
| Zero-Entry Graph Execution Guard | `OGMR.ApiContract.api_createRun_rejects_zero_entry_graph` |
| Control-Call Guard Precedence | `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete` |

<details>
<summary>Lean 4 Signatures (structure <code>OGMR.ApiContract.MultiRunContext</code> + 5 property theorems)</summary>

```lean
structure OGMR.ApiContract.MultiRunContext (W : Type) (Locus : Type) where
  contextId : Nat
  world : W
  nextRunId : Nat
  runs : List (OGMR.ApiContract.RunEntry W Locus)
  activeCallbackRuns : List Nat
  nextScopeId : Nat
  activeScopeIds : List Nat
```

```lean
theorem OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks :
  ∀ {nM nC nCV : Nat} {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus)
    (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (initLocus : Locus)
    (sourceTag runId : Nat),
    OGMR.ApiContract.ContextInv ctx →
      (OGMR.ApiContract.ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).fst.world =
          ctx.world ∧
        OGMR.ApiContract.ContextInv
            (OGMR.ApiContract.ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).fst ∧
          (OGMR.ApiContract.ctxReleaseRun ctx runId).world = ctx.world ∧
            OGMR.ApiContract.ContextInv (OGMR.ApiContract.ctxReleaseRun ctx runId)
```

```lean
theorem OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv :
  ∀ {W Locus : Type} [inst : DecidableEq Locus],
    (∀ (ctx ctx' : OGMR.ApiContract.MultiRunContext W Locus) (runId : Nat) (dTau : Rat),
        OGMR.ApiContract.ContextInv ctx →
          OGMR.ApiContract.ctxStepRun ctx runId dTau = Except.ok ctx' →
            OGMR.ApiContract.ContextInv ctx' ∧
              ∀ (otherId : Nat),
                otherId ≠ runId →
                  OGMR.ApiContract.ctxFindLiveRun ctx' otherId =
                    OGMR.ApiContract.ctxFindLiveRun ctx otherId) ∧
      (∀ (ctx ctx' : OGMR.ApiContract.MultiRunContext W Locus) (runId : Nat),
          OGMR.ApiContract.ContextInv ctx →
            OGMR.ApiContract.ctxCancelRun ctx runId = Except.ok ctx' →
              OGMR.ApiContract.ContextInv ctx' ∧
                (∀ (otherId : Nat),
                    otherId ≠ runId →
                      OGMR.ApiContract.ctxFindLiveRun ctx' otherId =
                        OGMR.ApiContract.ctxFindLiveRun ctx otherId) ∧
                  OGMR.ApiContract.ctxRunGetState ctx' runId = OGMR.RunStatus.cancelled) ∧
        ∀ (ctx : OGMR.ApiContract.MultiRunContext W Locus) (runId : Nat) (dTau : Rat)
          (e : OGMR.ApiContract.RunEntry W Locus),
          runId ≠ 0 →
            ¬dTau < 0 →
              ¬runId ∈ ctx.activeCallbackRuns →
                OGMR.ApiContract.ctxFindLiveRun ctx runId = some e →
                  e.state.status ≠ OGMR.RunStatus.active →
                    OGMR.ApiContract.ctxStepRun ctx runId dTau =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.ctxCancelRun ctx runId =
                        Except.error OGMR.ApiStatus.invalidState
```

```lean
theorem OGMR.ApiContract.api_runGetState_exact :
  ∀ {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    OGMR.ApiContract.ctxRunGetState ctx 0 = OGMR.RunStatus.finished ∧
      (∀ (rid : Nat),
          OGMR.ApiContract.ctxFindLiveRun ctx rid = none →
            OGMR.ApiContract.ctxRunGetState ctx rid = OGMR.RunStatus.finished) ∧
        ∀ (rid : Nat) (e : OGMR.ApiContract.RunEntry W Locus),
          rid ≠ 0 →
            OGMR.ApiContract.ctxFindLiveRun ctx rid = some e →
              OGMR.ApiContract.ctxRunGetState ctx rid = e.state.status
```

```lean
theorem OGMR.ApiContract.api_createRun_rejects_zero_entry_graph :
  ∀ {nM nC : Nat} {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus)
    (asset : OGMR.GraphAsset nM nC) (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (initLocus : Locus) (sourceTag : Nat),
    OGMR.ApiContract.ContextInv ctx →
      (asset.compiled = none →
          OGMR.ApiContract.ctxCreateRunAsset ctx asset adp cfg initLocus sourceTag =
            Except.error OGMR.ApiStatus.validationFailed) ∧
        (∀ (cg : OGMR.CoreGraph nM nC (2 * asset.nV)),
            asset.compiled = some cg →
              have res :=
                OGMR.ApiContract.ctxCreateRun ctx asset.clex cg adp cfg initLocus
                  sourceTag;
              OGMR.ApiContract.ctxCreateRunAsset ctx asset adp cfg initLocus sourceTag =
                  Except.ok res ∧
                res.fst.world = ctx.world ∧
                  OGMR.ApiContract.ContextInv res.fst ∧ res.snd = ctx.nextRunId) ∧
          ∀ (gb : OGMR.GraphBuilderState nM nC),
            OGMR.graphBuilderBuild gb = Except.ok asset →
              (asset.entryCount = 0 ↔
                OGMR.ApiContract.ctxCreateRunAsset ctx asset adp cfg initLocus sourceTag =
                  Except.error OGMR.ApiStatus.validationFailed)
```

```lean
theorem OGMR.ApiContract.api_stepRun_cancelRun_guards_complete :
  ∀ {W Locus : Type} [inst : DecidableEq Locus]
    (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    (∀ (dTau : Rat),
        OGMR.ApiContract.ctxStepRun ctx 0 dTau =
          Except.error OGMR.ApiStatus.invalidArgument) ∧
      OGMR.ApiContract.ctxCancelRun ctx 0 = Except.error OGMR.ApiStatus.invalidArgument ∧
        (∀ (runId : Nat) (dTau : Rat),
            runId ≠ 0 →
              ¬runId ∈ ctx.activeCallbackRuns →
                dTau < 0 →
                  OGMR.ApiContract.ctxStepRun ctx runId dTau =
                    Except.error OGMR.ApiStatus.invalidArgument) ∧
          ∀ (runId : Nat) (dTau : Rat),
            runId ≠ 0 →
              ¬runId ∈ ctx.activeCallbackRuns →
                ¬dTau < 0 →
                  OGMR.ApiContract.ctxFindLiveRun ctx runId = none →
                    OGMR.ApiContract.ctxStepRun ctx runId dTau =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.ctxCancelRun ctx runId =
                        Except.error OGMR.ApiStatus.invalidState
```

</details>

<a id="proof-iface_adapter_spec"></a>
#### Adapter Specialization, Strict Coverage, and Locus Dispatch

**Primary Lean 4 Declaration**: `OGMR.AdapterSpec.SpecializedAdapter` (structure)

| Property | Lean 4 Theorem |
|---|---|
| Strict-Flag Mask Round-Trip and Precedence Monotonicity | `OGMR.AdapterSpec.adapterSpec_strictFlags_and_precedence_monotone` |
| Static Coverage Totality under LOCUS_TOTAL | `OGMR.AdapterSpec.adapterSpec_strictLocusTotal_guarantees_runtime_total` |
| Binary64 1-ULP Projection Parity for OUT(NONE) Coverage | `OGMR.AdapterSpec.adapterSpec_bin64_projection_requires_outNone` |
| Runtime Conservation across All Three Unhandled-Locus Roles | `OGMR.AdapterSpec.adapterSpec_unhandledLocus_conservation` |
| Stateful Channel Handler Pinning and 1:1 Open-Close Pairing | `OGMR.AdapterSpec.adapterSpec_handler_pinning_open_close_pairing` |
| Unclassified Invariance and v1.0 Callback Identity | `OGMR.AdapterSpec.adapterSpec_unclassified_ignores_nonzero_locus_handlers` |
| Exhaustive Locus-Specialized Merge Dispatch and Rejection Fallback | `OGMR.AdapterSpec.adapterSpec_mergeLoci_locus_dispatch` |

<details>
<summary>Lean 4 Signatures (structure <code>OGMR.AdapterSpec.SpecializedAdapter</code> + 7 property theorems)</summary>

```lean
structure OGMR.AdapterSpec.SpecializedAdapter (nM : Nat) (nC : Nat) (W : Type) (Locus : Type) where
  strictFlags : OGMR.AdapterSpec.AdapterStrictFlags
  unhandledLocusPolicy : OGMR.AdapterSpec.UnhandledLocusPolicy
  classifyLocus : Option (W → Locus → OGMR.AdapterSpec.LocusTag)
  globalIn : Option (OGMR.AdapterSpec.InHandler nM W Locus)
  inHandlers : OGMR.AdapterSpec.LocusTag →
      Fin nM → Option (OGMR.AdapterSpec.InHandler nM W Locus)
  globalOut : Option (OGMR.AdapterSpec.OutConceptHandler nM nC W Locus)
  outExactHandlers : OGMR.AdapterSpec.LocusTag →
      Fin nM →
        Fin nC → Option (OGMR.AdapterSpec.OutConceptHandler nM nC W Locus)
  outWildcardHandlers : OGMR.AdapterSpec.LocusTag →
      Fin nC → Option (OGMR.AdapterSpec.OutConceptHandler nM nC W Locus)
  outNoneDefault : Option (OGMR.AdapterSpec.OutNoneHandler nM nC W Locus)
  outNoneHandlers : OGMR.AdapterSpec.LocusTag →
      Fin nM → Option (OGMR.AdapterSpec.OutNoneHandler nM nC W Locus)
  mergeLociGlobal : Option
      (W → List (Locus × Rat) → W × OGMR.AdapterSpec.MergeCallbackResult Locus)
  mergeLociForLocus : OGMR.AdapterSpec.LocusTag →
      Option
        (W →
          List (Locus × Rat) → W × OGMR.AdapterSpec.MergeCallbackResult Locus)
  onDiagnostic : W → OGMR.Diagnostic → W
  cancelResidual : W → OGMR.CancelResidualInfo nM Locus → W
```

```lean
theorem OGMR.AdapterSpec.adapterSpec_strictFlags_and_precedence_monotone :
  (∀ (f : OGMR.AdapterSpec.AdapterStrictFlags),
      OGMR.AdapterSpec.AdapterStrictFlags.fromMask f.toMask = some f) ∧
    (∀ (mask : Nat),
        mask > 31 → OGMR.AdapterSpec.AdapterStrictFlags.fromMask mask = none) ∧
      (OGMR.AdapterSpec.AdapterStrictFlags.strictNone.toMask = 0 ∧
          OGMR.AdapterSpec.AdapterStrictFlags.strictDefault.toMask = 3 ∧
            OGMR.AdapterSpec.AdapterStrictFlags.strictAll.toMask = 31) ∧
        (∀ {nM nC : Nat} {W Locus : Type}
            (sa : OGMR.AdapterSpec.SpecializedAdapter nM nC W Locus)
            (f1 f2 : OGMR.AdapterSpec.AdapterStrictFlags),
            f1.le f2 →
              (∀ (L : OGMR.AdapterSpec.LocusTag) (m : Fin nM)
                  (h : OGMR.AdapterSpec.InHandler nM W Locus),
                  OGMR.AdapterSpec.resolveIn
                        { strictFlags := f2,
                          unhandledLocusPolicy := sa.unhandledLocusPolicy,
                          classifyLocus := sa.classifyLocus, globalIn := sa.globalIn,
                          inHandlers := sa.inHandlers, globalOut := sa.globalOut,
                          outExactHandlers := sa.outExactHandlers,
                          outWildcardHandlers := sa.outWildcardHandlers,
                          outNoneDefault := sa.outNoneDefault,
                          outNoneHandlers := sa.outNoneHandlers,
                          mergeLociGlobal := sa.mergeLociGlobal,
                          mergeLociForLocus := sa.mergeLociForLocus,
                          onDiagnostic := sa.onDiagnostic,
                          cancelResidual := sa.cancelResidual }
                        L m =
                      some h →
                    ∃ h',
                      OGMR.AdapterSpec.resolveIn
                          { strictFlags := f1,
                            unhandledLocusPolicy := sa.unhandledLocusPolicy,
                            classifyLocus := sa.classifyLocus, globalIn := sa.globalIn,
                            inHandlers := sa.inHandlers, globalOut := sa.globalOut,
                            outExactHandlers := sa.outExactHandlers,
                            outWildcardHandlers := sa.outWildcardHandlers,
                            outNoneDefault := sa.outNoneDefault,
                            outNoneHandlers := sa.outNoneHandlers,
                            mergeLociGlobal := sa.mergeLociGlobal,
                            mergeLociForLocus := sa.mergeLociForLocus,
                            onDiagnostic := sa.onDiagnostic,
                            cancelResidual := sa.cancelResidual }
                          L m =
                        some h') ∧
                (∀ (L : OGMR.AdapterSpec.LocusTag) (m : Fin nM) (c : Fin nC)
                    (h : OGMR.AdapterSpec.OutConceptHandler nM nC W Locus),
                    OGMR.AdapterSpec.resolveOutConcept
                          { strictFlags := f2,
                            unhandledLocusPolicy := sa.unhandledLocusPolicy,
                            classifyLocus := sa.classifyLocus, globalIn := sa.globalIn,
                            inHandlers := sa.inHandlers, globalOut := sa.globalOut,
                            outExactHandlers := sa.outExactHandlers,
                            outWildcardHandlers := sa.outWildcardHandlers,
                            outNoneDefault := sa.outNoneDefault,
                            outNoneHandlers := sa.outNoneHandlers,
                            mergeLociGlobal := sa.mergeLociGlobal,
                            mergeLociForLocus := sa.mergeLociForLocus,
                            onDiagnostic := sa.onDiagnostic,
                            cancelResidual := sa.cancelResidual }
                          L m c =
                        some h →
                      ∃ h',
                        OGMR.AdapterSpec.resolveOutConcept
                            { strictFlags := f1,
                              unhandledLocusPolicy := sa.unhandledLocusPolicy,
                              classifyLocus := sa.classifyLocus, globalIn := sa.globalIn,
                              inHandlers := sa.inHandlers, globalOut := sa.globalOut,
                              outExactHandlers := sa.outExactHandlers,
                              outWildcardHandlers := sa.outWildcardHandlers,
                              outNoneDefault := sa.outNoneDefault,
                              outNoneHandlers := sa.outNoneHandlers,
                              mergeLociGlobal := sa.mergeLociGlobal,
                              mergeLociForLocus := sa.mergeLociForLocus,
                              onDiagnostic := sa.onDiagnostic,
                              cancelResidual := sa.cancelResidual }
                            L m c =
                          some h') ∧
                  ∀ (L : OGMR.AdapterSpec.LocusTag) (m : Fin nM)
                    (h : OGMR.AdapterSpec.OutNoneHandler nM nC W Locus),
                    OGMR.AdapterSpec.resolveOutNone
                          { strictFlags := f2,
                            unhandledLocusPolicy := sa.unhandledLocusPolicy,
                            classifyLocus := sa.classifyLocus, globalIn := sa.globalIn,
                            inHandlers := sa.inHandlers, globalOut := sa.globalOut,
                            outExactHandlers := sa.outExactHandlers,
                            outWildcardHandlers := sa.outWildcardHandlers,
                            outNoneDefault := sa.outNoneDefault,
                            outNoneHandlers := sa.outNoneHandlers,
                            mergeLociGlobal := sa.mergeLociGlobal,
                            mergeLociForLocus := sa.mergeLociForLocus,
                            onDiagnostic := sa.onDiagnostic,
                            cancelResidual := sa.cancelResidual }
                          L m =
                        some h →
                      ∃ h',
                        OGMR.AdapterSpec.resolveOutNone
                            { strictFlags := f1,
                              unhandledLocusPolicy := sa.unhandledLocusPolicy,
                              classifyLocus := sa.classifyLocus, globalIn := sa.globalIn,
                              inHandlers := sa.inHandlers, globalOut := sa.globalOut,
                              outExactHandlers := sa.outExactHandlers,
                              outWildcardHandlers := sa.outWildcardHandlers,
                              outNoneDefault := sa.outNoneDefault,
                              outNoneHandlers := sa.outNoneHandlers,
                              mergeLociGlobal := sa.mergeLociGlobal,
                              mergeLociForLocus := sa.mergeLociForLocus,
                              onDiagnostic := sa.onDiagnostic,
                              cancelResidual := sa.cancelResidual }
                            L m =
                          some h') ∧
          ∀ {nM nC : Nat} {W Locus : Type}
            (sa : OGMR.AdapterSpec.SpecializedAdapter nM nC W Locus)
            (L : OGMR.AdapterSpec.LocusTag) (m : Fin nM) (c : Fin nC),
            sa.strictFlags.strictOutConceptExact = true →
              OGMR.AdapterSpec.resolveOutConcept sa L m c =
                OGMR.AdapterSpec.firstSome
                  (if (L != 0) = true then sa.outExactHandlers L m c else none)
                  (sa.outExactHandlers 0 m c)
```

```lean
theorem OGMR.AdapterSpec.adapterSpec_strictLocusTotal_guarantees_runtime_total :
  ∀ {nM nC nV : Nat} {W Locus : Type}
    (sa : OGMR.AdapterSpec.SpecializedAdapter nM nC W Locus)
    (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    sa.classifyLocus.isNone = true ∨ sa.strictFlags.strictLocusTotal = true →
      OGMR.AdapterSpec.AdapterValidForGraph sa clex g →
        ∃ gProj,
          OGMR.snapFlowGraphExitWeights g = Except.ok gProj ∧
            (∀ (v : Fin nV) (L : OGMR.AdapterSpec.LocusTag),
                OGMR.AdapterSpec.isAutoInEntry gProj v →
                  (OGMR.AdapterSpec.resolveIn sa L (gProj.nodes v).measure).isSome =
                    true) ∧
              (∀ (v : Fin nV) (c : Fin nC) (L : OGMR.AdapterSpec.LocusTag),
                  (gProj.nodes v).conceptId = some c →
                    (OGMR.AdapterSpec.resolveOutConcept sa L (gProj.nodes v).measure
                          c).isSome =
                      true) ∧
                ∀ (v : Fin nV) (m : Fin nM) (L : OGMR.AdapterSpec.LocusTag),
                  OGMR.AdapterSpec.graphRequiresOutNone sa clex gProj v m →
                    (OGMR.AdapterSpec.resolveOutNone sa L m).isSome = true
```

```lean
theorem OGMR.AdapterSpec.adapterSpec_bin64_projection_requires_outNone :
  1 < OGMR.AdapterSpec.bin64_0_1 + OGMR.AdapterSpec.bin64_0_9 ∧
    (∃ gNone,
        OGMR.snapFlowGraphExitWeights OGMR.AdapterSpec.bin64DustNoneGraph =
            Except.ok gNone ∧
          OGMR.AdapterSpec.exitWeightSum gNone ⟨0, ⋯⟩ none =
              36028797018963965 / 36028797018963968 ∧
            OGMR.AdapterSpec.nodeHasIncompleteProjectedRouting gNone ⟨0, ⋯⟩) ∧
      (∃ gMatch,
          OGMR.snapFlowGraphExitWeights OGMR.AdapterSpec.bin64DustMatchGraph =
              Except.ok gMatch ∧
            OGMR.AdapterSpec.exitWeightSum gMatch ⟨0, ⋯⟩ (some OGMR.ExitKind.match_) =
                36028797018963965 / 36028797018963968 ∧
              OGMR.AdapterSpec.nodeHasIncompleteProjectedRouting gMatch ⟨0, ⋯⟩) ∧
        ∃ gRest,
          OGMR.snapFlowGraphExitWeights OGMR.AdapterSpec.bin64DustRestGraph =
              Except.ok gRest ∧
            OGMR.AdapterSpec.exitWeightSum gRest ⟨0, ⋯⟩ (some OGMR.ExitKind.rest) =
                36028797018963965 / 36028797018963968 ∧
              OGMR.AdapterSpec.nodeHasIncompleteProjectedRouting gRest ⟨0, ⋯⟩
```

```lean
theorem OGMR.AdapterSpec.adapterSpec_unhandledLocus_conservation :
  ∀ (policy : OGMR.AdapterSpec.UnhandledLocusPolicy) (flowKind : OGMR.FlowKind) (Q : Rat)
    (restWeights : List Rat),
    0 ≤ Q →
      (∀ (w : Rat), w ∈ restWeights → 0 ≤ w) →
        List.foldl (fun x1 x2 => x1 + x2) 0 restWeights ≤ 1 →
          (have out :=
              OGMR.AdapterSpec.settleUnhandledOutConcept policy flowKind Q restWeights;
            out.emittedDiag = OGMR.DiagnosticCode.unhandledLocus ∧
              out.invokedOpen = false ∧
                out.invokedClose = false ∧
                  out.consumed = 0 ∧
                    out.held = 0 ∧
                      (∀ (p : OGMR.FlowKind × Rat),
                          p ∈ out.restRoutes → p.fst = flowKind ∧ 0 ≤ p.snd) ∧
                        0 ≤ out.dissipated ∧
                          List.foldl (fun x1 x2 => x1 + x2) 0
                                      (List.map Prod.snd out.restRoutes) +
                                    out.dissipated +
                                  out.consumed +
                                out.held =
                              Q ∧
                            (policy = OGMR.AdapterSpec.UnhandledLocusPolicy.outNone →
                              out.restRoutes = [] ∧ out.dissipated = Q)) ∧
            (have inRes := OGMR.AdapterSpec.settleUnhandledIn;
              inRes.emittedDiag = OGMR.DiagnosticCode.unhandledLocus ∧
                inRes.invokedOpen = false ∧
                  inRes.invokedStep = false ∧
                    inRes.invokedClose = false ∧
                      inRes.supplied = 0 ∧ inRes.closed = true) ∧
              have noneRes := OGMR.AdapterSpec.settleUnhandledOutNone Q;
              noneRes.emittedDiag = OGMR.DiagnosticCode.unhandledLocus ∧
                noneRes.diagChannelId = 0 ∧
                  noneRes.invokedPulseOrStream = false ∧
                    0 ≤ noneRes.dissipated ∧ noneRes.dissipated = Q
```

```lean
theorem OGMR.AdapterSpec.adapterSpec_handler_pinning_open_close_pairing :
  ∀ {H Locus : Type} (classify : Locus → OGMR.AdapterSpec.LocusTag)
    (resolve : OGMR.AdapterSpec.LocusTag → Option H) (initialIn : Locus)
    (activeOps : List (OGMR.AdapterSpec.PinnedChannelOp Locus)),
    (∀ (op : OGMR.AdapterSpec.PinnedChannelOp Locus),
        op ∈ activeOps → op.isActive = true) →
      (∀ (h : H),
          resolve (classify initialIn) = some h →
            have st0 := OGMR.AdapterSpec.openPinnedChannel classify resolve initialIn;
            have stMid := OGMR.AdapterSpec.runPinnedChannelOps st0 activeOps;
            have stClose :=
              OGMR.AdapterSpec.stepPinnedChannel stMid
                OGMR.AdapterSpec.PinnedChannelOp.closeNormal;
            have stCancel :=
              OGMR.AdapterSpec.stepPinnedChannel stMid
                OGMR.AdapterSpec.PinnedChannelOp.cancel;
            have stRel :=
              OGMR.AdapterSpec.stepPinnedChannel stMid
                OGMR.AdapterSpec.PinnedChannelOp.releaseNoCallback;
            stMid.phase = OGMR.AdapterSpec.PinnedChannelPhase.open_ h ∧
              stMid.openCount = 1 ∧
                stMid.closeCount = 0 ∧
                  (∀ (ev : OGMR.AdapterSpec.ChannelTraceEvent H),
                      ev ∈ stMid.trace →
                        OGMR.AdapterSpec.ChannelTraceEvent.usesHandler h ev) ∧
                    stClose.phase = OGMR.AdapterSpec.PinnedChannelPhase.closedNormal ∧
                      stClose.openCount = 1 ∧
                        stClose.closeCount = 1 ∧
                          (∀ (ev : OGMR.AdapterSpec.ChannelTraceEvent H),
                              ev ∈ stClose.trace →
                                OGMR.AdapterSpec.ChannelTraceEvent.usesHandler h ev) ∧
                            stCancel.phase =
                                OGMR.AdapterSpec.PinnedChannelPhase.closedCancelled ∧
                              stCancel.openCount = 1 ∧
                                stCancel.closeCount = 1 ∧
                                  (∀ (ev : OGMR.AdapterSpec.ChannelTraceEvent H),
                                      ev ∈ stCancel.trace →
                                        OGMR.AdapterSpec.ChannelTraceEvent.usesHandler h
                                          ev) ∧
                                    stRel.phase =
                                        OGMR.AdapterSpec.PinnedChannelPhase.released ∧
                                      stRel.openCount = 1 ∧
                                        stRel.closeCount = 0 ∧
                                          stRel.trace = stMid.trace) ∧
        ∀ (anyOps : List (OGMR.AdapterSpec.PinnedChannelOp Locus)),
          resolve (classify initialIn) = none →
            have st :=
              OGMR.AdapterSpec.runPinnedChannelOps
                (OGMR.AdapterSpec.openPinnedChannel classify resolve initialIn) anyOps;
            st.phase =
                OGMR.AdapterSpec.PinnedChannelPhase.unhandledOpen (classify initialIn) ∧
              st.openCount = 0 ∧
                st.closeCount = 0 ∧
                  st.trace =
                    [OGMR.AdapterSpec.ChannelTraceEvent.unhandledDiag
                        (classify initialIn)]
```

```lean
theorem OGMR.AdapterSpec.adapterSpec_unclassified_ignores_nonzero_locus_handlers :
  ∀ {nM nC : Nat} {W Locus : Type},
    (∀ (sa1 sa2 : OGMR.AdapterSpec.SpecializedAdapter nM nC W Locus) (w : W)
        (loc fallback : Locus) (entries : List (Locus × Rat)),
        sa1.classifyLocus = none →
          sa2.classifyLocus = none →
            sa1.strictFlags = sa2.strictFlags →
              sa1.globalIn = sa2.globalIn →
                sa1.globalOut = sa2.globalOut →
                  sa1.outNoneDefault = sa2.outNoneDefault →
                    sa1.mergeLociGlobal = sa2.mergeLociGlobal →
                      sa1.inHandlers 0 = sa2.inHandlers 0 →
                        sa1.outExactHandlers 0 = sa2.outExactHandlers 0 →
                          sa1.outWildcardHandlers 0 = sa2.outWildcardHandlers 0 →
                            sa1.outNoneHandlers 0 = sa2.outNoneHandlers 0 →
                              OGMR.AdapterSpec.effectiveLocusTag sa1 w loc = 0 ∧
                                OGMR.AdapterSpec.effectiveLocusTag sa2 w loc = 0 ∧
                                  OGMR.AdapterSpec.resolveMergeLoci sa1 w fallback
                                        entries =
                                      OGMR.AdapterSpec.resolveMergeLoci sa2 w fallback
                                        entries ∧
                                    ∀ (m : Fin nM),
                                      OGMR.AdapterSpec.resolveIn sa1
                                            (OGMR.AdapterSpec.effectiveLocusTag sa1 w loc)
                                            m =
                                          OGMR.AdapterSpec.resolveIn sa2
                                            (OGMR.AdapterSpec.effectiveLocusTag sa2 w loc)
                                            m ∧
                                        OGMR.AdapterSpec.resolveOutNone sa1
                                              (OGMR.AdapterSpec.effectiveLocusTag sa1 w
                                                loc)
                                              m =
                                            OGMR.AdapterSpec.resolveOutNone sa2
                                              (OGMR.AdapterSpec.effectiveLocusTag sa2 w
                                                loc)
                                              m ∧
                                          (OGMR.AdapterSpec.staticCoversIn sa1 m ↔
                                              OGMR.AdapterSpec.staticCoversIn sa2 m) ∧
                                            (OGMR.AdapterSpec.staticCoversOutNone sa1 m ↔
                                                OGMR.AdapterSpec.staticCoversOutNone sa2
                                                  m) ∧
                                              ∀ (c : Fin nC),
                                                OGMR.AdapterSpec.resolveOutConcept sa1
                                                      (OGMR.AdapterSpec.effectiveLocusTag
                                                        sa1 w loc)
                                                      m c =
                                                    OGMR.AdapterSpec.resolveOutConcept sa2
                                                      (OGMR.AdapterSpec.effectiveLocusTag
                                                        sa2 w loc)
                                                      m c ∧
                                                  (OGMR.AdapterSpec.staticCoversOutConcept
                                                      sa1 m c ↔
                                                    OGMR.AdapterSpec.staticCoversOutConcept
                                                      sa2 m c)) ∧
      ∀ (adp : OGMR.Adapter nM nC W Locus) (w : W) (loc fallback : Locus)
        (entries : List (Locus × Rat)),
        have sa := OGMR.AdapterSpec.ofGlobalAdapter adp;
        OGMR.AdapterSpec.effectiveLocusTag sa w loc = 0 ∧
          (entries.length < 2 →
              OGMR.AdapterSpec.resolveMergeLoci sa w fallback entries =
                (w, OGMR.maxWeightLocus fallback entries)) ∧
            (entries.length ≥ 2 →
                OGMR.AdapterSpec.resolveMergeLoci sa w fallback entries =
                  adp.mergeLoci w entries) ∧
              ∀ (m : Fin nM),
                OGMR.AdapterSpec.resolveIn sa 0 m =
                    some
                      { openFn := adp.inChannelOpen, stepFn := adp.inChannelStep,
                        closeFn := adp.inChannelClose } ∧
                  OGMR.AdapterSpec.resolveOutNone sa 0 m =
                      some
                        { pulseFn := adp.outChannelPulse,
                          streamFn := adp.outChannelStream } ∧
                    ∀ (c : Fin nC),
                      OGMR.AdapterSpec.resolveOutConcept sa 0 m c =
                        some
                          { openFn := adp.outChannelOpen, pulseFn := adp.outChannelPulse,
                            streamFn := adp.outChannelStream,
                            closeFn := adp.outChannelClose }
```

```lean
theorem OGMR.AdapterSpec.adapterSpec_mergeLoci_locus_dispatch :
  ∀ {nM nC : Nat} {W Locus : Type}
    (sa : OGMR.AdapterSpec.SpecializedAdapter nM nC W Locus) (w : W) (fallback : Locus)
    (entries : List (Locus × Rat)),
    (entries.length < 2 →
        OGMR.AdapterSpec.resolveMergeLoci sa w fallback entries =
          (w, OGMR.maxWeightLocus fallback entries)) ∧
      (∀ (f : W → Locus → OGMR.AdapterSpec.LocusTag) (L : OGMR.AdapterSpec.LocusTag)
          (fn : W → List (Locus × Rat) → W × OGMR.AdapterSpec.MergeCallbackResult Locus),
          entries.length ≥ 2 →
            sa.classifyLocus = some f →
              OGMR.AdapterSpec.uniformNonZeroTag (List.map (fun p => f w p.fst) entries) =
                  some L →
                sa.mergeLociForLocus L = some fn →
                  (∀ (w' : W) (loc : Locus),
                      fn w entries =
                          (w', OGMR.AdapterSpec.MergeCallbackResult.accepted loc) →
                        OGMR.AdapterSpec.resolveMergeLoci sa w fallback entries =
                          (w', loc)) ∧
                    ∀ (w' : W),
                      fn w entries = (w', OGMR.AdapterSpec.MergeCallbackResult.rejected) →
                        OGMR.AdapterSpec.resolveMergeLoci sa w fallback entries =
                          (w', OGMR.maxWeightLocus fallback entries)) ∧
        (entries.length ≥ 2 →
          (sa.classifyLocus = none ∨
              (∃ f,
                  sa.classifyLocus = some f ∧
                    OGMR.AdapterSpec.uniformNonZeroTag
                        (List.map (fun p => f w p.fst) entries) =
                      none) ∨
                ∃ f L,
                  sa.classifyLocus = some f ∧
                    OGMR.AdapterSpec.uniformNonZeroTag
                          (List.map (fun p => f w p.fst) entries) =
                        some L ∧
                      sa.mergeLociForLocus L = none) →
            OGMR.AdapterSpec.resolveMergeLoci sa w fallback entries =
              match sa.mergeLociGlobal with
              | some fn => OGMR.AdapterSpec.applyMergeCallback fn w fallback entries
              | none => (w, OGMR.maxWeightLocus fallback entries))
```

</details>

<a id="proof-iface_lexicon_builder"></a>
#### Lexicon Import and Build Soundness

**Primary Lean 4 Declaration**: `OGMR.lexiconBuilder_import_and_build_sound` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Builder Status Precedence and Validation | `OGMR.builders_status_matrix_sound` |
| Builder Clear Semantics | `OGMR.builders_clear_preserves_inv` |
| Structured Builder Validation Error Contract | `OGMR.builder_lastError_contract_sound` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.lexiconBuilder_import_and_build_sound</code> + 3 property theorems)</summary>

```lean
theorem OGMR.lexiconBuilder_import_and_build_sound :
  (∀ (dst src : OGMR.LexiconBuilderState),
      dst.contextId ≠ src.contextId →
        OGMR.lexiconBuilderImport dst src = Except.error OGMR.ApiStatus.invalidArgument) ∧
    (∀ (dst src : OGMR.LexiconBuilderState),
        dst.contextId = src.contextId →
          (OGMR.lexiconBuilderImport dst src = Except.error OGMR.ApiStatus.alreadyExists ↔
            (∃ sm,
                sm ∈ src.measures ∧
                  ∃ dm, dm ∈ dst.measures ∧ dm.name = sm.name ∧ dm.id ≠ sm.id) ∨
              ∃ sc,
                sc ∈ src.concepts ∧
                  ∃ dc, dc ∈ dst.concepts ∧ dc.name = sc.name ∧ dc.id ≠ sc.id)) ∧
      (∀ (dst base merged : OGMR.LexiconBuilderState),
          OGMR.lexiconBuilderImport dst base = Except.ok merged →
            OGMR.WellFormedBuilder merged →
              (∀ (m1 : OGMR.RawMeasureDef),
                  m1 ∈ merged.measures →
                    ∀ (m2 : OGMR.RawMeasureDef),
                      m2 ∈ base.measures → m1.id = m2.id → m1.name = m2.name) →
                (∀ (c1 : OGMR.RawConceptDef),
                    c1 ∈ merged.concepts →
                      ∀ (c2 : OGMR.RawConceptDef),
                        c2 ∈ base.concepts → c1.id = c2.id → c1.name = c2.name) →
                  OGMR.lexiconBuilderImport merged base = Except.ok merged) ∧
        (∀ (b : OGMR.LexiconBuilderState) (res : OGMR.BuiltLexicon),
            OGMR.lexiconBuilderBuild b = Except.ok res →
              (∀ (i j : Fin res.nM), ↑i < ↑j → res.mIds i < res.mIds j) ∧
                (∀ (m : OGMR.RawMeasureDef),
                    m ∈ b.measures →
                      ∃ i, res.mIds i = m.id ∧ res.clex.lexicon.measureNames i = m.name) ∧
                  (∀ (c : OGMR.RawConceptDef),
                      c ∈ b.concepts →
                        ∃ j,
                          res.cIds j = c.id ∧
                            (res.clex.lexicon.concepts j).name = c.name ∧
                              List.map res.mIds
                                    (res.clex.lexicon.concepts j).allowedMeasures =
                                  c.allowedMeasures ∧
                                (res.clex.lexicon.concepts j).params = c.params ∧
                                  (res.clex.lexicon.concepts j).valid = true) ∧
                    (∀ (e : OGMR.ConvEdge res.nM Rat),
                        e ∈ res.clex.lexicon.converts → OGMR.ValidEdge e) ∧
                      OGMR.IsValidValuation res.clex.lexicon.converts
                        (OGMR.bf res.clex.lexicon.converts res.nM)) ∧
          ∀ (b1 b2 : OGMR.LexiconBuilderState) (res1 : OGMR.BuiltLexicon),
            b1.measures.Perm b2.measures →
              b1.concepts.Perm b2.concepts →
                b1.converts.Perm b2.converts →
                  OGMR.lexiconBuilderBuild b1 = Except.ok res1 →
                    ∃ res2,
                      OGMR.lexiconBuilderBuild b2 = Except.ok res2 ∧
                        ∃ hM hC,
                          (∀ (i : Fin res1.nM), res2.mIds (hM ▸ i) = res1.mIds i) ∧
                            (∀ (j : Fin res1.nC), res2.cIds (hC ▸ j) = res1.cIds j) ∧
                              ∀ (u v : Fin res1.nM),
                                res2.clex.routes (hM ▸ u) (hM ▸ v) =
                                  hM ▸ res1.clex.routes u v
```

```lean
theorem OGMR.builders_status_matrix_sound :
  (∀ (b : OGMR.LexiconBuilderState) (fromId toId : Nat) (rate loss : Rat),
      fromId = 0 ∨ toId = 0 ∨ OGMR.validConvEdgeParams rate loss = false →
        OGMR.lexiconBuilderAddConversion b fromId toId rate loss =
          Except.error OGMR.ApiStatus.invalidArgument) ∧
    (∀ (b : OGMR.LexiconBuilderState) (fromId toId : Nat) (rate loss : Rat),
        fromId ≠ 0 →
          toId ≠ 0 →
            OGMR.validConvEdgeParams rate loss = true →
              (b.measures.any fun m => decide (m.id = fromId)) = false ∨
                  (b.measures.any fun m => decide (m.id = toId)) = false →
                OGMR.lexiconBuilderAddConversion b fromId toId rate loss =
                  Except.error OGMR.ApiStatus.notFound) ∧
      (∀ (alloc : OGMR.ContextIdAlloc) (b : OGMR.LexiconBuilderState) (name : String)
          (allowedMeasureIds : List Nat) (params : List OGMR.ParamRange),
          alloc.contextId ≠ b.contextId ∨
              name.isEmpty = true ∨
                (allowedMeasureIds.any fun mid => decide (mid = 0)) = true ∨
                  allowedMeasureIds.eraseDups.length ≠ allowedMeasureIds.length ∨
                    params.all OGMR.ParamRange.valid = false ∨
                      OGMR.uniqueNonEmptyParamNames params = false →
            OGMR.lexiconBuilderAddConcept alloc b name allowedMeasureIds params =
              Except.error OGMR.ApiStatus.invalidArgument) ∧
        (∀ (alloc : OGMR.ContextIdAlloc) (b : OGMR.LexiconBuilderState) (name : String)
            (allowedMeasureIds : List Nat) (params : List OGMR.ParamRange),
            alloc.contextId = b.contextId →
              name.isEmpty = false →
                (allowedMeasureIds.any fun mid => decide (mid = 0)) = false →
                  allowedMeasureIds.eraseDups.length = allowedMeasureIds.length →
                    params.all OGMR.ParamRange.valid = true →
                      OGMR.uniqueNonEmptyParamNames params = true →
                        (allowedMeasureIds.all fun mid =>
                              b.measures.any fun m => decide (m.id = mid)) =
                            false →
                          OGMR.lexiconBuilderAddConcept alloc b name allowedMeasureIds
                              params =
                            Except.error OGMR.ApiStatus.notFound) ∧
          (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
              (desc : OGMR.RawNodeDesc nM nC),
              OGMR.validNodeBasic desc.threshold desc.leak = false →
                OGMR.graphBuilderAddNode gb desc =
                  Except.error OGMR.ApiStatus.invalidArgument) ∧
            (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC) (m : Fin nM)
                (leak : Rat),
                0 ≤ leak →
                  OGMR.graphBuilderAddNode gb { measureId := some m, leak := leak } =
                    Except.ok
                      ({ contextId := gb.contextId, clex := gb.clex,
                          nodes :=
                            gb.nodes ++ [{ def_ := { measure := m, leak := leak } }],
                          edges := gb.edges, instances := gb.instances },
                        gb.nodes.length + 1)) ∧
              (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC) (c : Fin nC)
                  (cm : Fin nM) (ps : List Rat) (th lk : Rat),
                  OGMR.validNodeBasic th lk = true →
                    ps.length = (gb.clex.lexicon.concepts c).params.length →
                      (gb.clex.lexicon.concepts c).allowedMeasures = [cm] →
                        OGMR.graphBuilderAddNode gb
                            { conceptId := some c, params := ps, threshold := th,
                              leak := lk } =
                          Except.ok
                            ({ contextId := gb.contextId, clex := gb.clex,
                                nodes :=
                                  gb.nodes ++
                                    [{
                                        def_ :=
                                          { measure := cm, threshold := th, leak := lk,
                                            conceptId := some c, params := ps } }],
                                edges := gb.edges, instances := gb.instances },
                              gb.nodes.length + 1)) ∧
                (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC) (c : Fin nC)
                    (ps : List Rat) (th lk : Rat),
                    (gb.clex.lexicon.concepts c).uniqueMeasure = none →
                      OGMR.graphBuilderAddNode gb
                          { conceptId := some c, params := ps, threshold := th,
                            leak := lk } =
                        Except.error OGMR.ApiStatus.invalidArgument) ∧
                  (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC) (c : Fin nC)
                      (m : Fin nM) (ps : List Rat) (th lk : Rat),
                      (gb.clex.lexicon.concepts c).acceptsMeasure m = false →
                        OGMR.graphBuilderAddNode gb
                            { measureId := some m, conceptId := some c, params := ps,
                              threshold := th, leak := lk } =
                          Except.error OGMR.ApiStatus.invalidArgument) ∧
                    (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC) (c : Fin nC)
                        (m : Fin nM) (ps : List Rat) (th lk : Rat),
                        OGMR.validNodeBasic th lk = true →
                          ps.length = (gb.clex.lexicon.concepts c).params.length →
                            (gb.clex.lexicon.concepts c).acceptsMeasure m = true →
                              OGMR.graphBuilderAddNode gb
                                  { measureId := some m, conceptId := some c,
                                    params := ps, threshold := th, leak := lk } =
                                Except.ok
                                  ({ contextId := gb.contextId, clex := gb.clex,
                                      nodes :=
                                        gb.nodes ++
                                          [{
                                              def_ :=
                                                { measure := m, threshold := th,
                                                  leak := lk, conceptId := some c,
                                                  params := ps } }],
                                      edges := gb.edges, instances := gb.instances },
                                    gb.nodes.length + 1)) ∧
                      (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
                          (ch : OGMR.RawChannelDesc),
                          ch.fromNodeId = 0 ∨
                              ch.toNodeId = 0 ∨
                                OGMR.validChannelWeight ch.weight = false ∨
                                  OGMR.validAuthoringBandwidth ch.bandwidth = false →
                            OGMR.graphBuilderAddChannel gb ch =
                              Except.error OGMR.ApiStatus.invalidArgument) ∧
                        (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
                            (ch : OGMR.RawChannelDesc),
                            ch.fromNodeId ≠ 0 →
                              ch.toNodeId ≠ 0 →
                                OGMR.validChannelWeight ch.weight = true →
                                  OGMR.validAuthoringBandwidth ch.bandwidth = true →
                                    ch.fromNodeId > gb.nodes.length ∨
                                        ch.toNodeId > gb.nodes.length →
                                      OGMR.graphBuilderAddChannel gb ch =
                                        Except.error OGMR.ApiStatus.notFound) ∧
                          (∀ {nM nC : Nat} (gb gb' : OGMR.GraphBuilderState nM nC)
                              (ch : OGMR.RawChannelDesc),
                              OGMR.graphBuilderAddChannel gb ch = Except.ok gb' →
                                gb'.edges =
                                    gb.edges ++
                                      [{
                                          desc :=
                                            { fromNodeId := ch.fromNodeId,
                                              exitKind := ch.exitKind,
                                              toNodeId := ch.toNodeId,
                                              weight := ch.weight,
                                              bandwidth :=
                                                OGMR.normalizeAuthoringBandwidth
                                                  ch.bandwidth } }] ∧
                                  OGMR.validInternalBandwidth
                                        (OGMR.normalizeAuthoringBandwidth ch.bandwidth) =
                                      true ∧
                                    (ch.bandwidth = OGMR.Bandwidth.finite 0 →
                                      OGMR.normalizeAuthoringBandwidth ch.bandwidth =
                                        OGMR.Bandwidth.infinite)) ∧
                            (∀ {nM1 nC1 nM2 nC2 : Nat}
                                (gb : OGMR.GraphBuilderState nM2 nC2)
                                (child : OGMR.GraphAsset nM1 nC1)
                                (eM : Fin nM1 → Option (Fin nM2))
                                (eC : Fin nC1 → Option (Fin nC2)),
                                gb.contextId ≠ child.contextId →
                                  OGMR.graphBuilderAddInstance gb child eM eC =
                                    Except.error OGMR.ApiStatus.invalidArgument) ∧
                              (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
                                  (instId childNodeId : Nat),
                                  instId = 0 ∨ childNodeId = 0 →
                                    OGMR.graphBuilderGetInstanceNode gb instId
                                        childNodeId =
                                      Except.error OGMR.ApiStatus.invalidArgument) ∧
                                (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
                                    (instId childNodeId : Nat),
                                    instId ≠ 0 →
                                      childNodeId ≠ 0 →
                                        instId > gb.instances.length →
                                          OGMR.graphBuilderGetInstanceNode gb instId
                                              childNodeId =
                                            Except.error OGMR.ApiStatus.notFound) ∧
                                  ∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
                                    (asset : OGMR.GraphAsset nM nC),
                                    OGMR.graphBuilderBuild gb = Except.ok asset →
                                      OGMR.validateAuthoringGraph gb.clex asset.authored =
                                          true ∧
                                        ∀ (cg : OGMR.CoreGraph nM nC (2 * asset.nV)),
                                          asset.compiled = some cg →
                                            OGMR.CoreGraphValid cg ∧
                                              OGMR.CoreGraphWellTyped gb.clex cg
```

```lean
theorem OGMR.builders_clear_preserves_inv :
  (∀ (alloc : OGMR.ContextIdAlloc) (b : OGMR.LexiconBuilderState),
      have b' := OGMR.lexiconBuilderClear b;
      b'.contextId = b.contextId ∧
        b'.measures = [] ∧
          b'.concepts = [] ∧
            b'.converts = [] ∧
              OGMR.WellFormedBuilder b' ∧
                OGMR.lexiconBuilderClear b' = b' ∧
                  (alloc.contextId = b.contextId →
                    ∀ (name : String),
                      name.isEmpty = false →
                        OGMR.lexiconBuilderAddMeasure alloc b' name =
                            Except.ok
                              ({ contextId := alloc.contextId,
                                  nextMeasureId := alloc.nextMeasureId + 1,
                                  nextConceptId := alloc.nextConceptId },
                                { contextId := b.contextId,
                                  measures :=
                                    [{ id := alloc.nextMeasureId, name := name }] },
                                alloc.nextMeasureId) ∧
                          OGMR.lexiconBuilderAddConcept alloc b' name [] [] =
                            Except.ok
                              ({ contextId := alloc.contextId,
                                  nextMeasureId := alloc.nextMeasureId,
                                  nextConceptId := alloc.nextConceptId + 1 },
                                { contextId := b.contextId,
                                  concepts :=
                                    [{ id := alloc.nextConceptId, name := name }] },
                                alloc.nextConceptId))) ∧
    ∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC),
      have gb' := OGMR.graphBuilderClear gb;
      gb'.contextId = gb.contextId ∧
        gb'.clex = gb.clex ∧
          gb'.nodes = [] ∧
            gb'.edges = [] ∧
              gb'.instances = [] ∧
                OGMR.GraphBuilderInv gb' ∧
                  OGMR.graphBuilderClear gb' = gb' ∧
                    (∀ (m : Fin nM) (th lk : Rat),
                        0 ≤ th →
                          0 ≤ lk →
                            OGMR.graphBuilderAddNode gb'
                                { measureId := some m, threshold := th, leak := lk } =
                              Except.ok
                                ({ contextId := gb.contextId, clex := gb.clex,
                                    nodes :=
                                      [{
                                          def_ :=
                                            { measure := m, threshold := th,
                                              leak := lk } }] },
                                  1)) ∧
                      ∀ (child : OGMR.GraphAsset nM nC),
                        child.contextId = gb.contextId →
                          ∃ gb1,
                            OGMR.graphBuilderAddInstance gb' child some some =
                                Except.ok (gb1, 1) ∧
                              gb1.instances.length = 1
```

```lean
theorem OGMR.builder_lastError_contract_sound :
  OGMR.builderGetLastError (some OGMR.builderErrorInit) true =
      (OGMR.ApiStatus.ok, some { }) ∧
    (∀ (s : OGMR.BuilderErrorSlot),
        (OGMR.builderErrorClear s).lastError = { } ∧
          (OGMR.builderErrorRecordSuccess s).lastError = { } ∧
            ∀ (err : OGMR.ValidationError),
              (OGMR.builderErrorRecordFailure s err).lastError = err) ∧
      (∀ (slot : Option OGMR.BuilderErrorSlot),
          OGMR.builderGetLastError slot false = (OGMR.ApiStatus.invalidArgument, none)) ∧
        OGMR.builderGetLastError none true = (OGMR.ApiStatus.invalidArgument, some { }) ∧
          (∀ (s : OGMR.BuilderErrorSlot),
              s.inCall = true →
                OGMR.builderGetLastError (some s) true =
                  (OGMR.ApiStatus.reentrantCall, some { })) ∧
            (∀ (s : OGMR.BuilderErrorSlot),
                s.inCall = false →
                  OGMR.builderGetLastError (some s) true =
                    (OGMR.ApiStatus.ok, some s.lastError)) ∧
              (∀ {α : Type} (s : OGMR.BuilderErrorSlot) (a : α),
                  (OGMR.applyBuilderDiag s (Except.ok a)).snd.lastError = { }) ∧
                (∀ {α : Type} (s : OGMR.BuilderErrorSlot) (st : OGMR.ApiStatus)
                    (err : OGMR.ValidationError),
                    (OGMR.applyBuilderDiag s (Except.error (st, err))).snd.lastError =
                      err) ∧
                  (∀ (b : OGMR.LexiconBuilderState) (err : OGMR.ValidationError),
                      OGMR.lexiconBuilderBuildWithDiag b =
                          Except.error (OGMR.ApiStatus.validationFailed, err) →
                        err.code ≠ OGMR.ValidationErrorCode.none) ∧
                    (∀ (b : OGMR.LexiconBuilderState),
                        let sM := OGMR.sortById (fun x => x.id) b.measures;
                        have sC := OGMR.sortById (fun x => x.id) b.concepts;
                        (List.map (fun x => x.id) sM).Nodup →
                          (List.map (fun x => x.id) sC).Nodup →
                            ∀ (cList : List (OGMR.ConceptDef sM.length))
                              (eList : List (OGMR.ConvEdge sM.length Rat))
                              (hrc :
                                OGMR.resolveRawConcepts
                                    (fun mid =>
                                      OGMR.findFinIdx (fun m => decide (m.id = mid)) sM)
                                    sC =
                                  some cList),
                              OGMR.resolveRawConvs
                                    (fun mid =>
                                      OGMR.findFinIdx (fun m => decide (m.id = mid)) sM)
                                    b.converts =
                                  some eList →
                                OGMR.allNonEmptyDistinct
                                      (List.map (fun i => sM[↑i].name)
                                        (List.finRange sM.length)) =
                                    true →
                                  OGMR.allNonEmptyDistinct
                                        (List.map (fun j => cList[↑j].name)
                                          (List.finRange sC.length)) =
                                      true →
                                    ((List.finRange sC.length).all fun j =>
                                          cList[↑j].valid) =
                                        true →
                                      (eList.all fun e =>
                                            OGMR.validConvEdgeParams e.rate e.loss) =
                                          true →
                                        OGMR.validateConversions eList = false →
                                          ∀ (slot : OGMR.BuilderErrorSlot),
                                            have out :=
                                              OGMR.applyBuilderDiag slot
                                                (OGMR.lexiconBuilderBuildWithDiag b);
                                            out.fst =
                                                Except.error
                                                  OGMR.ApiStatus.validationFailed ∧
                                              out.snd.lastError.code =
                                                  OGMR.ValidationErrorCode.arbitrageCycle ∧
                                                1 < out.snd.lastError.value) ∧
                      (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
                          (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
                          (err : OGMR.ValidationError),
                          OGMR.graphBuilderBuildWithDiag gb mIds cIds =
                              Except.error (OGMR.ApiStatus.validationFailed, err) →
                            err.code ≠ OGMR.ValidationErrorCode.none) ∧
                        (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
                            (slot : OGMR.BuilderErrorSlot),
                            gb.nodes = [] →
                              (OGMR.applyBuilderDiag slot
                                      (OGMR.graphBuilderBuildWithDiag gb)).fst =
                                  Except.error OGMR.ApiStatus.validationFailed ∧
                                (OGMR.applyBuilderDiag slot
                                        (OGMR.graphBuilderBuildWithDiag
                                          gb)).snd.lastError =
                                  { code := OGMR.ValidationErrorCode.emptyGraph }) ∧
                          (∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC)
                              (g : OGMR.FlowGraph nM nC nV)
                              (origins : Fin nV → OGMR.NodeProvenance)
                              (mIds : Fin nM → Nat) (cIds : Fin nC → Nat),
                              0 < nV →
                                OGMR.checkNodesWithDiag clex g origins mIds cIds
                                      (List.finRange nV) =
                                    Except.ok () →
                                  OGMR.checkEdgesWithDiag clex g origins mIds g.edges =
                                      Except.ok () →
                                    ∀ (errSnap : OGMR.ValidationError),
                                      OGMR.snapFlowGraphExitWeightsWithDiag g origins =
                                          Except.error errSnap →
                                        OGMR.validateFlowGraphWithDiag clex g origins mIds
                                              cIds =
                                            Except.error
                                              (OGMR.ApiStatus.validationFailed, errSnap) ∧
                                          errSnap.code =
                                              OGMR.ValidationErrorCode.exitWeightOverflow ∧
                                            ∃ v,
                                              errSnap.nodeId = ↑v + 1 ∧
                                                errSnap.instanceId =
                                                  (origins v).instanceId) ∧
                            (∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC)
                                (g snapped : OGMR.FlowGraph nM nC nV)
                                (origins : Fin nV → OGMR.NodeProvenance)
                                (mIds : Fin nM → Nat) (cIds : Fin nC → Nat),
                                0 < nV →
                                  OGMR.checkNodesWithDiag clex g origins mIds cIds
                                        (List.finRange nV) =
                                      Except.ok () →
                                    OGMR.checkEdgesWithDiag clex g origins mIds g.edges =
                                        Except.ok () →
                                      OGMR.snapFlowGraphExitWeightsWithDiag g origins =
                                          Except.ok snapped →
                                        OGMR.validateRule4ZeroLatencyCycles clex snapped =
                                            false →
                                          ∃ err,
                                            OGMR.validateFlowGraphWithDiag clex g origins
                                                  mIds cIds =
                                                Except.error
                                                  (OGMR.ApiStatus.validationFailed, err) ∧
                                              err.code =
                                                  OGMR.ValidationErrorCode.zeroLatencyCycle ∧
                                                1 ≤ err.value ∧
                                                  ∃ v,
                                                    err.nodeId = ↑v + 1 ∧
                                                      err.instanceId =
                                                        (origins v).instanceId) ∧
                              (∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC)
                                  (g : OGMR.FlowGraph nM nC nV)
                                  (origins : Fin nV → OGMR.NodeProvenance)
                                  (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
                                  (e : OGMR.EdgeDef nV) (esTail : List (OGMR.EdgeDef nV)),
                                  0 < nV →
                                    g.edges = e :: esTail →
                                      OGMR.checkNodesWithDiag clex g origins mIds cIds
                                            (List.finRange nV) =
                                          Except.ok () →
                                        OGMR.validInternalBandwidth e.bandwidth = true →
                                          OGMR.validChannelWeight e.weight = true →
                                            OGMR.validChannelExit
                                                  (OGMR.isWorldActionNode g e.fromNode)
                                                  e.exit =
                                                true →
                                              clex.routes (g.nodes e.fromNode).measure
                                                    (g.nodes e.toNode).measure =
                                                  none →
                                                OGMR.validateFlowGraphWithDiag clex g
                                                    origins mIds cIds =
                                                  Except.error
                                                    (OGMR.ApiStatus.validationFailed,
                                                      {
                                                        code :=
                                                          OGMR.ValidationErrorCode.unreachableConversion,
                                                        instanceId :=
                                                          (origins e.fromNode).instanceId,
                                                        nodeId := ↑e.fromNode + 1,
                                                        exitKind := e.exit,
                                                        measureId :=
                                                          mIds
                                                            (g.nodes e.fromNode).measure,
                                                        toMeasureId :=
                                                          mIds
                                                            (g.nodes
                                                                e.toNode).measure })) ∧
                                (∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
                                    (desc : OGMR.SparseNodeDesc)
                                    (lookupM : Nat → Option (Fin nM))
                                    (lookupC : Nat → Option (Fin nC)),
                                    OGMR.validNodeBasic desc.threshold desc.leak = true →
                                      (desc.conceptId ≠ 0 →
                                          lookupC desc.conceptId = none →
                                            OGMR.graphBuilderAddNodeWithDiag gb desc
                                                lookupM lookupC =
                                              Except.error
                                                (OGMR.ApiStatus.notFound,
                                                  {
                                                    code :=
                                                      OGMR.ValidationErrorCode.unresolvedConcept,
                                                    nodeId := gb.nodes.length + 1,
                                                    conceptId := desc.conceptId })) ∧
                                        (desc.conceptId = 0 →
                                            desc.params = [] →
                                              desc.measureId = 0 →
                                                OGMR.graphBuilderAddNodeWithDiag gb desc
                                                    lookupM lookupC =
                                                  Except.error
                                                    (OGMR.ApiStatus.invalidArgument,
                                                      {
                                                        code :=
                                                          OGMR.ValidationErrorCode.unresolvedMeasure,
                                                        nodeId :=
                                                          gb.nodes.length + 1 })) ∧
                                          (desc.conceptId = 0 →
                                              desc.params = [] →
                                                desc.measureId ≠ 0 →
                                                  lookupM desc.measureId = none →
                                                    OGMR.graphBuilderAddNodeWithDiag gb
                                                        desc lookupM lookupC =
                                                      Except.error
                                                        (OGMR.ApiStatus.notFound,
                                                          {
                                                            code :=
                                                              OGMR.ValidationErrorCode.unresolvedMeasure,
                                                            nodeId := gb.nodes.length + 1,
                                                            measureId :=
                                                              desc.measureId })) ∧
                                            (desc.conceptId = 0 →
                                                desc.params ≠ [] →
                                                  OGMR.graphBuilderAddNodeWithDiag gb desc
                                                      lookupM lookupC =
                                                    Except.error
                                                      (OGMR.ApiStatus.invalidArgument,
                                                        {
                                                          code :=
                                                            OGMR.ValidationErrorCode.invalidParamCount,
                                                          nodeId := gb.nodes.length + 1,
                                                          value :=
                                                            ↑desc.params.length })) ∧
                                              (∀ (c : Fin nC),
                                                  desc.conceptId ≠ 0 →
                                                    lookupC desc.conceptId = some c →
                                                      desc.params.length ≠
                                                          (gb.clex.lexicon.concepts
                                                                c).params.length →
                                                        OGMR.graphBuilderAddNodeWithDiag
                                                            gb desc lookupM lookupC =
                                                          Except.error
                                                            (OGMR.ApiStatus.invalidArgument,
                                                              {
                                                                code :=
                                                                  OGMR.ValidationErrorCode.invalidParamCount,
                                                                nodeId :=
                                                                  gb.nodes.length + 1,
                                                                conceptId :=
                                                                  desc.conceptId,
                                                                value :=
                                                                  ↑desc.params.length })) ∧
                                                ∀ (c : Fin nC) (m : Fin nM),
                                                  desc.conceptId ≠ 0 →
                                                    lookupC desc.conceptId = some c →
                                                      desc.params.length =
                                                          (gb.clex.lexicon.concepts
                                                                c).params.length →
                                                        desc.measureId ≠ 0 →
                                                          lookupM desc.measureId =
                                                              some m →
                                                            (gb.clex.lexicon.concepts
                                                                      c).acceptsMeasure
                                                                  m =
                                                                false →
                                                              OGMR.graphBuilderAddNodeWithDiag
                                                                  gb desc lookupM
                                                                  lookupC =
                                                                Except.error
                                                                  (OGMR.ApiStatus.invalidArgument,
                                                                    {
                                                                      code :=
                                                                        OGMR.ValidationErrorCode.unallowedMeasure,
                                                                      nodeId :=
                                                                        gb.nodes.length +
                                                                          1,
                                                                      measureId :=
                                                                        desc.measureId,
                                                                      conceptId :=
                                                                        desc.conceptId })) ∧
                                  (∀ {nM1 nC1 nM2 nC2 : Nat}
                                      (gb : OGMR.GraphBuilderState nM2 nC2)
                                      (child : OGMR.GraphAsset nM1 nC1)
                                      (embedM : Fin nM1 → Option (Fin nM2))
                                      (embedC : Fin nC1 → Option (Fin nC2))
                                      (childMIds : Fin nM1 → Nat)
                                      (childCIds : Fin nC1 → Nat) (hpos : 0 < child.nV),
                                      gb.contextId = child.contextId →
                                        have nd0 := child.authored.nodes ⟨0, hpos⟩;
                                        (embedM nd0.measure = none →
                                            OGMR.graphBuilderAddInstanceWithDiag gb child
                                                embedM embedC childMIds childCIds =
                                              Except.error
                                                (OGMR.ApiStatus.notFound,
                                                  {
                                                    code :=
                                                      OGMR.ValidationErrorCode.unresolvedMeasure,
                                                    instanceId := gb.instances.length + 1,
                                                    nodeId := gb.nodes.length + 1,
                                                    measureId := childMIds nd0.measure,
                                                    conceptId :=
                                                      (Option.map childCIds
                                                            nd0.conceptId).getD
                                                        0 })) ∧
                                          ∀ (m2 : Fin nM2) (c1 : Fin nC1),
                                            embedM nd0.measure = some m2 →
                                              nd0.conceptId = some c1 →
                                                embedC c1 = none →
                                                  OGMR.graphBuilderAddInstanceWithDiag gb
                                                      child embedM embedC childMIds
                                                      childCIds =
                                                    Except.error
                                                      (OGMR.ApiStatus.notFound,
                                                        {
                                                          code :=
                                                            OGMR.ValidationErrorCode.unresolvedConcept,
                                                          instanceId :=
                                                            gb.instances.length + 1,
                                                          nodeId := gb.nodes.length + 1,
                                                          measureId :=
                                                            childMIds nd0.measure,
                                                          conceptId := childCIds c1 })) ∧
                                    ∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC)
                                      (ch : OGMR.RawChannelDesc)
                                      (hf0 : ch.fromNodeId ≠ 0),
                                      ch.toNodeId ≠ 0 →
                                        OGMR.validChannelWeight ch.weight = true →
                                          OGMR.validAuthoringBandwidth ch.bandwidth =
                                              true →
                                            ∀ (hf : ch.fromNodeId ≤ gb.nodes.length),
                                              ch.toNodeId ≤ gb.nodes.length →
                                                OGMR.validChannelExit
                                                      gb.nodes[ch.fromNodeId -
                                                                1].def_.conceptId.isSome
                                                      ch.exitKind =
                                                    false →
                                                  OGMR.graphBuilderAddChannelWithDiag gb
                                                      ch =
                                                    Except.error
                                                      (OGMR.ApiStatus.invalidArgument,
                                                        {
                                                          code :=
                                                            OGMR.ValidationErrorCode.invalidExitKind,
                                                          instanceId :=
                                                            gb.nodes[ch.fromNodeId -
                                                                    1].origin.instanceId,
                                                          nodeId := ch.fromNodeId,
                                                          exitKind := ch.exitKind })
```

</details>

<a id="proof-iface_composition"></a>
#### Unified Graph Authoring, Nested Composition, and Permutation Invariance

**Primary Lean 4 Declaration**: `OGMR.authoring_builder_and_composition_sound` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Unified Graph Builder Soundness | `OGMR.graphBuilderBuild_sound` |
| Authoring 1-ULP Downward Weight Projection | `OGMR.snapExitWeightsDown_sound` |
| Bidirectional Node, Channel, and Instance Provenance Soundness | `OGMR.graphAsset_provenance_bidirectional_sound` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.authoring_builder_and_composition_sound</code> + 3 property theorems)</summary>

```lean
theorem OGMR.authoring_builder_and_composition_sound :
  ∀ {nM nC : Nat},
    (∀ (gb : OGMR.GraphBuilderState nM nC),
        (gb.nodes = [] →
            OGMR.graphBuilderBuildWithDiag gb =
                Except.error
                  (OGMR.ApiStatus.validationFailed,
                    { code := OGMR.ValidationErrorCode.emptyGraph }) ∧
              OGMR.graphBuilderBuild gb = Except.error OGMR.ApiStatus.validationFailed) ∧
          ∀ (asset : OGMR.GraphAsset nM nC),
            OGMR.graphBuilderBuild gb = Except.ok asset →
              0 < asset.nV ∧
                asset.nV = gb.nodes.length ∧
                  asset.contextId = gb.contextId ∧
                    asset.clex = gb.clex ∧
                      OGMR.validateAuthoringGraph gb.clex asset.authored = true ∧
                        asset.compiled =
                            OGMR.compileCoreGraphOption gb.clex asset.authored ∧
                          (asset.compiled = none ↔ asset.entryCount = 0) ∧
                            ∀ (cg : OGMR.CoreGraph nM nC (2 * asset.nV)),
                              asset.compiled = some cg →
                                0 < asset.entryCount ∧
                                  OGMR.CoreGraphValid cg ∧
                                    OGMR.CoreGraphWellTyped gb.clex cg) ∧
      (∀ (a : OGMR.GraphAssembly nM nC)
          (fg : OGMR.FlowGraph nM nC (OGMR.assemblyTotalNodes a)),
          OGMR.flattenGraphAssembly a = some fg →
            (∀ (k : Nat) (hk : k < a.localNodes.length),
                have v := ⟨k, ⋯⟩;
                v ∈ OGMR.autoInNodes fg ↔
                  a.localNodes[k].conceptId.isNone = true ∧
                    ∀ (ch : OGMR.RawChannelDesc), ch ∈ a.channels → ch.toNodeId ≠ k + 1) ∧
              ∀ (instId childNodeId : Nat) (v : Fin (OGMR.assemblyTotalNodes a)),
                OGMR.assemblyResolveInstEndpoint a instId childNodeId = some v →
                  ∃ inst hk,
                    a.instances[instId - 1]? = some inst ∧
                      (v ∈ OGMR.autoInNodes fg ↔
                        ⟨childNodeId - 1, hk⟩ ∈ OGMR.autoInNodes inst.authored ∧
                          ∀ (ch : OGMR.RawChannelDesc),
                            ch ∈ a.channels → ch.toNodeId ≠ ↑v + 1)) ∧
        (∀ (gb : OGMR.GraphBuilderState nM nC) (asset : OGMR.GraphAsset nM nC),
            OGMR.graphBuilderBuild gb = Except.ok asset →
              ∀ (manualFg : OGMR.FlowGraph nM nC asset.nV),
                asset.authored = manualFg →
                  ∀ {W Locus : Type} [inst : DecidableEq Locus]
                    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (w0 : W)
                    (initLocus : Locus) (sourceTag runId : Nat)
                    (schedule : List ((W → W) × Rat)),
                    asset.compiled = OGMR.compileCoreGraphOption gb.clex manualFg ∧
                      ∀ (cg : OGMR.CoreGraph nM nC (2 * asset.nV)),
                        asset.compiled = some cg →
                          ∀ (cgMan : OGMR.CoreGraph nM nC (2 * asset.nV)),
                            OGMR.compileCoreGraphOption gb.clex manualFg = some cgMan →
                              cg = cgMan ∧
                                have rBuilt :=
                                  OGMR.runStepsCore gb.clex cg adp cfg
                                    (OGMR.createRunCore cg w0 initLocus sourceTag runId)
                                    schedule;
                                have rMan :=
                                  OGMR.runStepsCore gb.clex cgMan adp cfg
                                    (OGMR.createRunCore cgMan w0 initLocus sourceTag
                                      runId)
                                    schedule;
                                rBuilt.world = rMan.world ∧ rBuilt.run = rMan.run) ∧
          ∀ (localNodes : List (OGMR.NodeDef nM nC)) (pre : List (OGMR.GraphAsset nM nC))
            (i1 i2 : OGMR.GraphAsset nM nC) (suf : List (OGMR.GraphAsset nM nC))
            (channels : List OGMR.RawChannelDesc)
            (fg1 :
              OGMR.FlowGraph nM nC
                (OGMR.assemblyTotalNodes
                  { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf,
                    channels := channels })),
            OGMR.flattenGraphAssembly
                  { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf,
                    channels := channels } =
                some fg1 →
              let off := localNodes.length + OGMR.instListTotalNodes pre;
              let a2 :=
                { localNodes := localNodes, instances := pre ++ i2 :: i1 :: suf,
                  channels :=
                    OGMR.swapFirstTwoAssemblyChannels off i1.nV i2.nV channels };
              ∃ fg2,
                OGMR.flattenGraphAssembly a2 = some fg2 ∧
                  OGMR.FlowGraphIso fg1 (cast ⋯ fg2)
                    (OGMR.swapAdjFin off i1.nV i2.nV
                      (OGMR.assemblyTotalNodes
                        { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf,
                          channels := channels })
                      ⋯)
```

```lean
theorem OGMR.graphBuilderBuild_sound :
  ∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC),
    (gb.nodes = [] →
        OGMR.graphBuilderBuildWithDiag gb =
            Except.error
              (OGMR.ApiStatus.validationFailed,
                { code := OGMR.ValidationErrorCode.emptyGraph }) ∧
          OGMR.graphBuilderBuild gb = Except.error OGMR.ApiStatus.validationFailed) ∧
      ∀ (asset : OGMR.GraphAsset nM nC),
        OGMR.graphBuilderBuild gb = Except.ok asset →
          0 < asset.nV ∧
            asset.nV = gb.nodes.length ∧
              asset.contextId = gb.contextId ∧
                asset.clex = gb.clex ∧
                  OGMR.validateAuthoringGraph gb.clex asset.authored = true ∧
                    asset.compiled = OGMR.compileCoreGraphOption gb.clex asset.authored ∧
                      (asset.compiled = none ↔ asset.entryCount = 0) ∧
                        ∀ (cg : OGMR.CoreGraph nM nC (2 * asset.nV)),
                          asset.compiled = some cg →
                            0 < asset.entryCount ∧
                              OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped gb.clex cg
```

```lean
theorem OGMR.snapExitWeightsDown_sound :
  (∀ (ws : List Rat),
      OGMR.sumRatList ws ≤ 1 → OGMR.snapExitWeightsDown ws = Except.ok ws) ∧
    (∀ (ws : List Rat),
        (∀ (w : Rat), w ∈ ws → 0 < w) →
          1 < OGMR.sumRatList ws →
            OGMR.sumRatList ws ≤ OGMR.exitWeightDustCap ws.length →
              ∃ ws',
                OGMR.snapExitWeightsDown ws = Except.ok ws' ∧
                  ws'.length = ws.length ∧
                    (∀ (i : Nat) (h1 : i < ws.length) (h2 : i < ws'.length),
                        0 < ws'[i] ∧ ws'[i] ≤ ws[i]) ∧
                      OGMR.sumRatList ws' ≤ 1) ∧
      (∀ (ws : List Rat),
          OGMR.exitWeightDustCap ws.length < OGMR.sumRatList ws →
            OGMR.snapExitWeightsDown ws =
              Except.error OGMR.ValidationErrorCode.exitWeightOverflow) ∧
        (∀ {nM nC nV : Nat} (g g' : OGMR.FlowGraph nM nC nV),
            OGMR.snapFlowGraphExitWeights g = Except.ok g' →
              g'.nodes = g.nodes ∧
                g'.edges.length = g.edges.length ∧
                  (∀ (i : Nat) (h1 : i < g.edges.length) (h2 : i < g'.edges.length),
                      g'.edges[i].fromNode = g.edges[i].fromNode ∧
                        g'.edges[i].toNode = g.edges[i].toNode ∧
                          g'.edges[i].exit = g.edges[i].exit ∧
                            g'.edges[i].bandwidth = g.edges[i].bandwidth ∧
                              (0 < g.edges[i].weight →
                                  0 < g'.edges[i].weight ∧
                                    g'.edges[i].weight ≤ g.edges[i].weight) ∧
                                (0 ≤ g.edges[i].weight →
                                  0 ≤ g'.edges[i].weight ∧
                                    g'.edges[i].weight ≤ g.edges[i].weight)) ∧
                    (∀ (v : Fin nV),
                        OGMR.isWorldActionNode g v = true →
                          ∀ (ex : OGMR.ExitKind),
                            OGMR.sumEdgeWeights (OGMR.exitOutEdges g' v ex) ≤ 1) ∧
                      ∀ (v : Fin nV),
                        OGMR.isWorldActionNode g v = false →
                          OGMR.sumEdgeWeights (OGMR.outEdges g' v) ≤ 1) ∧
          (∀ {nM nC nV : Nat} (g : OGMR.FlowGraph nM nC nV) (v : Fin nV),
              (OGMR.isWorldActionNode g v = true →
                  ∀ (ex : OGMR.ExitKind),
                    have grp := OGMR.exitOutEdges g v ex;
                    have nPos :=
                      (List.filter (fun e => decide (0 < e.weight)) grp).length;
                    OGMR.exitWeightDustCap nPos < OGMR.sumEdgeWeights grp →
                      OGMR.snapFlowGraphExitWeights g =
                        Except.error OGMR.ValidationErrorCode.exitWeightOverflow) ∧
                (OGMR.isWorldActionNode g v = false →
                  have grp := OGMR.outEdges g v;
                  have nPos := (List.filter (fun e => decide (0 < e.weight)) grp).length;
                  OGMR.exitWeightDustCap nPos < OGMR.sumEdgeWeights grp →
                    OGMR.snapFlowGraphExitWeights g =
                      Except.error OGMR.ValidationErrorCode.exitWeightOverflow)) ∧
            ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC)
              (g : OGMR.FlowGraph nM nC nV) (cg : OGMR.CoreGraph nM nC (2 * nV)),
              OGMR.compileFlowGraphWithSnap clex g = some cg →
                OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped clex cg
```

```lean
theorem OGMR.graphAsset_provenance_bidirectional_sound :
  ∀ {nM nC : Nat} (gb : OGMR.GraphBuilderState nM nC) (asset : OGMR.GraphAsset nM nC),
    OGMR.GraphBuilderInv gb →
      OGMR.graphBuilderBuild gb = Except.ok asset →
        OGMR.GraphAssetInv asset ∧
          (∀ (instId childNodeId : Nat),
              OGMR.graphBuilderGetInstanceNode gb instId childNodeId =
                OGMR.graphAssetGetInstanceNode asset instId childNodeId) ∧
            (∀ (instId childNodeId nodeId : Nat),
                (OGMR.graphAssetGetInstanceNode asset instId childNodeId =
                      Except.ok nodeId ↔
                    ∃ rec_,
                      OGMR.graphAssetGetInstanceInfo asset instId = Except.ok rec_ ∧
                        1 ≤ childNodeId ∧
                          childNodeId ≤ rec_.nodeCount ∧
                            nodeId = rec_.firstNodeId + (childNodeId - 1)) ∧
                  (OGMR.graphAssetGetInstanceNode asset instId childNodeId =
                      Except.ok nodeId →
                    OGMR.graphAssetGetNodeOrigin asset nodeId =
                      Except.ok { instanceId := instId, sourceNodeId := childNodeId })) ∧
              (∀ (nodeId : Nat) (h1 : 1 ≤ nodeId) (h2 : nodeId ≤ asset.nV),
                  have orig := asset.nodeOrigins ⟨nodeId - 1, ⋯⟩;
                  OGMR.graphAssetGetNodeOrigin asset nodeId = Except.ok orig ∧
                    (orig.instanceId = 0 ↔
                        orig.sourceNodeId = 0 ∧
                          ∀ (instId childNodeId : Nat),
                            OGMR.graphAssetGetInstanceNode asset instId childNodeId ≠
                              Except.ok nodeId) ∧
                      (orig.instanceId ≠ 0 →
                        OGMR.graphAssetGetInstanceNode asset orig.instanceId
                              orig.sourceNodeId =
                            Except.ok nodeId ∧
                          ∃ rec_,
                            OGMR.graphAssetGetInstanceInfo asset orig.instanceId =
                                Except.ok rec_ ∧
                              1 ≤ orig.sourceNodeId ∧
                                orig.sourceNodeId ≤ rec_.nodeCount ∧
                                  nodeId = rec_.firstNodeId + (orig.sourceNodeId - 1))) ∧
                asset.edgeOrigins.length = asset.authored.edges.length ∧
                  ∀ (k : Nat) (hk : k < asset.authored.edges.length)
                    (hko : k < asset.edgeOrigins.length),
                    have chInst := asset.edgeOrigins[k];
                    have e := asset.authored.edges[k];
                    OGMR.graphAssetGetChannelOrigin asset k = some chInst ∧
                      (chInst = 0 ∨
                        (∃ rec_,
                            OGMR.graphAssetGetInstanceInfo asset chInst =
                              Except.ok rec_) ∧
                          (asset.nodeOrigins e.fromNode).instanceId = chInst ∧
                            (asset.nodeOrigins e.toNode).instanceId = chInst)
```

</details>

<a id="proof-iface_extension"></a>
#### Extension Lowering Soundness

**Primary Lean 4 Declaration**: `OGMR.extension_lowering_soundness` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.extension_lowering_soundness</code>)</summary>

```lean
theorem OGMR.extension_lowering_soundness :
  ∀ {nM nC nV : Nat} {Ext : Type} (clex : OGMR.CompiledLexicon nM nC)
    (lowerExt : Ext → Option (OGMR.FlowGraph nM nC nV)) {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × Rat)),
    (∀ (ext : Ext) (cg : OGMR.CoreGraph nM nC (2 * nV)),
        (OGMR.compileExtension clex lowerExt ext = some cg ↔
            ∃ g,
              lowerExt ext = some g ∧
                OGMR.validateGraph clex g = true ∧ cg = OGMR.lowerGraph clex g) ∧
          (OGMR.compileExtension clex lowerExt ext = some cg →
            OGMR.CoreGraphValid cg ∧
              OGMR.CoreGraphWellTyped clex cg ∧
                have rFinal :=
                  OGMR.runStepsCore clex cg adp cfg
                    (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
                OGMR.RunInv cg rFinal.run ∧
                  OGMR.ChannelIdInv rFinal.run ∧
                    OGMR.LedgerLyapunov (OGMR.bf clex.lexicon.converts nM)
                      rFinal.run.ledger)) ∧
      ∀ (ext1 ext2 : Ext),
        lowerExt ext1 = lowerExt ext2 →
          OGMR.compileExtension clex lowerExt ext1 =
              OGMR.compileExtension clex lowerExt ext2 ∧
            ∀ (cg : OGMR.CoreGraph nM nC (2 * nV)),
              OGMR.compileExtension clex lowerExt ext1 = some cg →
                ∀ (cg2 : OGMR.CoreGraph nM nC (2 * nV)),
                  OGMR.compileExtension clex lowerExt ext2 = some cg2 →
                    have r1 :=
                      OGMR.runStepsCore clex cg adp cfg
                        (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
                    have r2 :=
                      OGMR.runStepsCore clex cg2 adp cfg
                        (OGMR.createRunCore cg2 w0 initLocus sourceTag runId) schedule;
                    r1.world = r2.world ∧ r1.run = r2.run
```

</details>

<a id="proof-iface_json_codec"></a>
#### Typed JSON Interchange Codec and Exact Round-Trip

**Primary Lean 4 Declaration**: `OGMR.JsonLexicon` (structure)

| Property | Lean 4 Theorem |
|---|---|
| Lexicon JSON Exact Round-Trip | `OGMR.lexicon_json_roundtrip_complete` |
| Graph JSON Exact Round-Trip | `OGMR.graph_json_roundtrip_complete` |
| Graph JSON Lowering Soundness | `OGMR.json_graph_lowering_sound` |
| Atomic Builder LoadJson Replacement | `OGMR.json_builder_load_atomic_sound` |

<details>
<summary>Lean 4 Signatures (structure <code>OGMR.JsonLexicon</code> + 4 property theorems)</summary>

```lean
structure OGMR.JsonLexicon where
  measures : List String
  conversions : List OGMR.JsonConversion
  concepts : List OGMR.JsonConcept
```

```lean
theorem OGMR.lexicon_json_roundtrip_complete :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC),
    ∃ clex',
      OGMR.lowerJsonLexicon (OGMR.exportJsonLexicon clex) = Except.ok ⟨nM, ⟨nC, clex'⟩⟩ ∧
        clex'.lexicon.measureNames = clex.lexicon.measureNames ∧
          clex'.lexicon.concepts = clex.lexicon.concepts ∧
            clex'.lexicon.converts = clex.lexicon.converts ∧ clex'.routes = clex.routes
```

```lean
theorem OGMR.graph_json_roundtrip_complete :
  ∀ {nM nC : Nat} (asset : OGMR.GraphAsset nM nC),
    OGMR.validateAuthoringGraph asset.clex asset.authored = true →
      ∃ asset',
        OGMR.lowerJsonGraph asset.clex [] (OGMR.exportJsonGraph asset) =
            Except.ok asset' ∧
          ∃ hV,
            hV ▸ asset'.authored = asset.authored ∧
              asset'.entryCount = asset.entryCount ∧
                (asset'.compiled.isSome = true ↔ 0 < asset.entryCount) ∧
                  (asset.compiled =
                      OGMR.compileCoreGraphOption asset.clex asset.authored →
                    hV ▸ asset'.compiled = asset.compiled)
```

```lean
theorem OGMR.json_graph_lowering_sound :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC)
    (extGraphs : List (String × OGMR.NamedCompiledGraph)) (jg : OGMR.JsonGraph)
    (asset : OGMR.GraphAsset nM nC) (ctxId : optParam Nat 0)
    (mIds : optParam (Fin nM → Nat) fun i => ↑i + 1)
    (cIds : optParam (Fin nC → Nat) fun j => ↑j + 1),
    OGMR.lowerJsonGraph clex extGraphs jg ctxId mIds cIds = Except.ok asset →
      (∀ (p : String × OGMR.NamedCompiledGraph),
          p ∈ extGraphs →
            p.snd.contextId = ctxId ∧
              p.snd.asset.contextId = ctxId ∧
                (∀ (i : Fin p.snd.srcNM),
                    p.snd.srcLex.lexicon.measureNames i =
                      p.snd.asset.clex.lexicon.measureNames i) ∧
                  ∀ (j : Fin p.snd.srcNC),
                    (p.snd.srcLex.lexicon.concepts j).name =
                      (p.snd.asset.clex.lexicon.concepts j).name) ∧
        asset.contextId = ctxId ∧
          asset.clex = clex ∧
            OGMR.GraphAssetInv asset ∧
              0 < asset.nV ∧
                OGMR.validateAuthoringGraph clex asset.authored = true ∧
                  asset.compiled = OGMR.compileCoreGraphOption clex asset.authored ∧
                    (asset.compiled = none ↔ asset.entryCount = 0) ∧
                      (∀ (cg : OGMR.CoreGraph nM nC (2 * asset.nV)),
                          asset.compiled = some cg →
                            0 < asset.entryCount ∧
                              OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped clex cg) ∧
                        ∃ resolvedInsts hLen,
                          ∀ (k : Fin asset.instances.length),
                            have ng := resolvedInsts[↑k];
                            have rec_ := asset.instances[↑k];
                            ng.asset.contextId = ctxId ∧
                              rec_.nodeCount = ng.asset.nV ∧
                                ∀ (v : Fin ng.asset.nV),
                                  ∃ hlt,
                                    have nd := ng.asset.authored.nodes v;
                                    have nd' :=
                                      asset.authored.nodes
                                        ⟨rec_.firstNodeId - 1 + ↑v, hlt⟩;
                                    mIds nd'.measure = ng.srcMIds nd.measure ∧
                                      clex.lexicon.measureNames nd'.measure =
                                          ng.asset.clex.lexicon.measureNames nd.measure ∧
                                        (nd.conceptId = none → nd'.conceptId = none) ∧
                                          ∀ (c1 : Fin ng.srcNC),
                                            nd.conceptId = some c1 →
                                              ∃ c2,
                                                nd'.conceptId = some c2 ∧
                                                  cIds c2 = ng.srcCIds c1 ∧
                                                    (clex.lexicon.concepts c2).name =
                                                      (ng.asset.clex.lexicon.concepts
                                                          c1).name
```

```lean
theorem OGMR.json_builder_load_atomic_sound :
  (∀ {S R : Type} (load : Except OGMR.JsonErrorCode (S × R)) (cur : S),
      (∀ (w : R) (s' : S),
          OGMR.atomicLoadStage load cur = (Except.ok w, s') → load = Except.ok (s', w)) ∧
        ∀ (e : OGMR.JsonErrorCode) (s' : S),
          OGMR.atomicLoadStage load cur = (Except.error e, s') → s' = cur) ∧
    (∀ (alloc : OGMR.ContextIdAlloc) (cur : OGMR.LexiconBuilderState)
        (j : OGMR.JsonLexicon) (imports : List OGMR.LexiconImportAsset),
        (∀ (alloc' : OGMR.ContextIdAlloc) (b' : OGMR.LexiconBuilderState),
            OGMR.lexiconBuilderLoadJsonStage alloc cur j imports =
                (Except.ok (), alloc', b') →
              b'.contextId = cur.contextId ∧
                OGMR.WellFormedBuilder b' ∧
                  alloc'.contextId = alloc.contextId ∧
                    alloc'.nextMeasureId = alloc.nextMeasureId + j.measures.length ∧
                      alloc'.nextConceptId = alloc.nextConceptId + j.concepts.length ∧
                        (∀ (imp : OGMR.LexiconImportAsset),
                            imp ∈ imports →
                              imp.contextId = cur.contextId ∧
                                (∀ (i : Fin imp.nM),
                                    { id := imp.mIds i,
                                        name := imp.clex.lexicon.measureNames i } ∈
                                      b'.measures) ∧
                                  ∀ (k : Fin imp.nC),
                                    have cd := imp.clex.lexicon.concepts k;
                                    { id := imp.cIds k, name := cd.name,
                                        allowedMeasures :=
                                          List.map imp.mIds cd.allowedMeasures,
                                        params := cd.params } ∈
                                      b'.concepts) ∧
                          ∃ bl, OGMR.lexiconBuilderBuild b' = Except.ok bl) ∧
          ∀ (e : OGMR.JsonErrorCode)
            (st' : OGMR.ContextIdAlloc × OGMR.LexiconBuilderState),
            OGMR.lexiconBuilderLoadJsonStage alloc cur j imports = (Except.error e, st') →
              st' = (alloc, cur)) ∧
      ∀ {nM nC : Nat} (cur : OGMR.GraphBuilderState nM nC)
        (extGraphs : List (String × OGMR.NamedCompiledGraph)) (jg : OGMR.JsonGraph)
        (mIds : Fin nM → Nat) (cIds : Fin nC → Nat),
        (∀ (gb' : OGMR.GraphBuilderState nM nC),
            OGMR.graphBuilderLoadJsonStage cur extGraphs jg mIds cIds =
                (Except.ok (), gb') →
              gb'.contextId = cur.contextId ∧
                gb'.clex = cur.clex ∧
                  OGMR.GraphBuilderInv gb' ∧
                    (∀ (p : String × OGMR.NamedCompiledGraph),
                        p ∈ extGraphs →
                          p.snd.contextId = cur.contextId ∧
                            p.snd.asset.contextId = cur.contextId) ∧
                      ∃ asset,
                        OGMR.graphBuilderBuild gb' = Except.ok asset ∧
                          OGMR.GraphAssetInv asset ∧
                            OGMR.validateAuthoringGraph gb'.clex asset.authored = true ∧
                              ∀ (cg : OGMR.CoreGraph nM nC (2 * asset.nV)),
                                asset.compiled = some cg →
                                  OGMR.CoreGraphValid cg ∧
                                    OGMR.CoreGraphWellTyped gb'.clex cg) ∧
          ∀ (e : OGMR.JsonErrorCode) (gb' : OGMR.GraphBuilderState nM nC),
            OGMR.graphBuilderLoadJsonStage cur extGraphs jg mIds cIds =
                (Except.error e, gb') →
              gb' = cur
```

</details>

<a id="proof-iface_reentrancy"></a>
#### Per-Execution Non-Reentrancy Guard

**Primary Lean 4 Declaration**: `OGMR.ApiContract.api_perRun_nonReentrancy_guard` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Nested Reentrancy and Scope Expiration | `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.ApiContract.api_perRun_nonReentrancy_guard</code> + 1 property theorem)</summary>

```lean
theorem OGMR.ApiContract.api_perRun_nonReentrancy_guard :
  ∀ {W Locus : Type} [inst : DecidableEq Locus]
    (ctx : OGMR.ApiContract.MultiRunContext W Locus) (activeRunId : Nat)
    (body : OGMR.ApiContract.CallbackProg W Locus),
    (∀ (targetId : Nat),
        targetId ∈ ctx.activeCallbackRuns →
          (targetId ≠ 0 →
              ∀ (dTau : Rat),
                OGMR.ApiContract.ctxStepRun ctx targetId dTau =
                  Except.error OGMR.ApiStatus.reentrantCall) ∧
            (targetId ≠ 0 →
                OGMR.ApiContract.ctxCancelRun ctx targetId =
                  Except.error OGMR.ApiStatus.reentrantCall) ∧
              OGMR.ApiContract.ctxReleaseRun ctx targetId = ctx) ∧
      (∀ (otherRunId : Nat),
          have ctxNested :=
            { contextId := ctx.contextId, world := ctx.world, nextRunId := ctx.nextRunId,
              runs := ctx.runs,
              activeCallbackRuns := otherRunId :: activeRunId :: ctx.activeCallbackRuns,
              nextScopeId := ctx.nextScopeId, activeScopeIds := ctx.activeScopeIds };
          activeRunId ∈ ctxNested.activeCallbackRuns ∧
            otherRunId ∈ ctxNested.activeCallbackRuns) ∧
        (∀ (otherId : Nat),
            ¬otherId ∈ ctx.activeCallbackRuns →
              (∀ (dTau : Rat),
                  OGMR.ApiContract.ctxStepRun ctx otherId dTau ≠
                    Except.error OGMR.ApiStatus.reentrantCall) ∧
                OGMR.ApiContract.ctxCancelRun ctx otherId ≠
                  Except.error OGMR.ApiStatus.reentrantCall) ∧
          (OGMR.ApiContract.withCallbackGuard ctx activeRunId body).activeCallbackRuns =
            ctx.activeCallbackRuns
```

```lean
theorem OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime :
  ∀ {W Locus : Type} [inst : DecidableEq Locus]
    (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    OGMR.ApiContract.ContextInv ctx →
      ∀ (runA runB : Nat) (outKind : OGMR.ApiContract.OutScopeKind)
        (conceptId : Option Nat),
        (∀ (onEnter : W → OGMR.ApiContract.OpenScopeToken Locus → W)
            (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
            (p2 : OGMR.ApiContract.CallbackProg W Locus)
            (f2 : OGMR.ApiContract.ScopeFrames Locus),
            have resOI := OGMR.ApiContract.dispatchOpenInFrame ctx runA onEnter body;
            have ctxG := OGMR.ApiContract.withCallbackGuard resOI.fst runB gBody;
            have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
            have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
            OGMR.ApiContract.ContextInv resOI.fst ∧
              OGMR.ApiContract.ContextInv ctxG ∧
                resOI.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                  resOI.fst.activeScopeIds = ctx.activeScopeIds ∧
                    resOI.fst.contextId = ctx.contextId ∧
                      ctx.nextScopeId < resOI.fst.nextScopeId ∧
                        resOI.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                          resOI.snd.snd.active = false ∧
                            (∀ (bw : OGMR.Bandwidth Rat),
                                OGMR.ApiContract.openScopeSetBandwidth resOI.snd.snd bw =
                                  Except.error OGMR.ApiStatus.invalidState) ∧
                              OGMR.ApiContract.openScopeClose resOI.snd.snd =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                (∀ (loc : Locus),
                                    OGMR.ApiContract.openScopeSetOutLocus resOI.snd.snd
                                        loc =
                                      Except.error OGMR.ApiStatus.invalidState) ∧
                                  ∀ (sid : Nat),
                                    ctx.nextScopeId ≤ sid →
                                      sid < resOI.fst.nextScopeId →
                                        OGMR.ApiContract.AllRetiredScopeOpsRejected
                                            resOI.fst sid ∧
                                          OGMR.ApiContract.AllRetiredScopeOpsRejected ctxG
                                              sid ∧
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                ctxEnter2 sid ∧
                                              OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                ctxExec2 sid) ∧
          (∀ (onEnter : W → Option (OGMR.ApiContract.OpenScopeToken Locus) → W)
              (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
              (p2 : OGMR.ApiContract.CallbackProg W Locus)
              (f2 : OGMR.ApiContract.ScopeFrames Locus),
              have resOO :=
                OGMR.ApiContract.dispatchOpenOutFrame ctx runA conceptId onEnter body;
              have ctxG := OGMR.ApiContract.withCallbackGuard resOO.fst runB gBody;
              have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
              have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
              OGMR.ApiContract.ContextInv resOO.fst ∧
                OGMR.ApiContract.ContextInv ctxG ∧
                  resOO.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                    resOO.fst.activeScopeIds = ctx.activeScopeIds ∧
                      resOO.fst.contextId = ctx.contextId ∧
                        ctx.nextScopeId < resOO.fst.nextScopeId ∧
                          resOO.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                            (conceptId = none →
                                resOO.snd.fst.bandwidth = OGMR.Bandwidth.infinite ∧
                                  resOO.snd.fst.newOutLocus = none ∧
                                    resOO.snd.fst.shouldClose = false ∧
                                      resOO.snd.snd = none) ∧
                              (∀ (tok : OGMR.ApiContract.OpenScopeToken Locus),
                                  resOO.snd.snd = some tok → tok.active = false) ∧
                                (have expectedErr :=
                                    if conceptId.isNone = true then
                                      OGMR.ApiStatus.invalidArgument
                                    else OGMR.ApiStatus.invalidState;
                                  (∀ (bw : OGMR.Bandwidth Rat),
                                      OGMR.ApiContract.openScopeSetBandwidthOpt
                                          resOO.snd.snd bw =
                                        Except.error expectedErr) ∧
                                    OGMR.ApiContract.openScopeCloseOpt resOO.snd.snd =
                                        Except.error expectedErr ∧
                                      ∀ (loc : Locus),
                                        OGMR.ApiContract.openScopeSetOutLocusOpt
                                            resOO.snd.snd loc =
                                          Except.error expectedErr) ∧
                                  ∀ (sid : Nat),
                                    ctx.nextScopeId ≤ sid →
                                      sid < resOO.fst.nextScopeId →
                                        OGMR.ApiContract.AllRetiredScopeOpsRejected
                                            resOO.fst sid ∧
                                          OGMR.ApiContract.AllRetiredScopeOpsRejected ctxG
                                              sid ∧
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                ctxEnter2 sid ∧
                                              OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                ctxExec2 sid) ∧
            (∀ (onEnter : W → OGMR.ApiContract.InScopeToken Locus → W)
                (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
                (p2 : OGMR.ApiContract.CallbackProg W Locus)
                (f2 : OGMR.ApiContract.ScopeFrames Locus),
                have resIS := OGMR.ApiContract.dispatchInStepFrame ctx runA onEnter body;
                have ctxG := OGMR.ApiContract.withCallbackGuard resIS.fst runB gBody;
                have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
                have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
                OGMR.ApiContract.ContextInv resIS.fst ∧
                  OGMR.ApiContract.ContextInv ctxG ∧
                    resIS.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                      resIS.fst.activeScopeIds = ctx.activeScopeIds ∧
                        resIS.fst.contextId = ctx.contextId ∧
                          ctx.nextScopeId < resIS.fst.nextScopeId ∧
                            resIS.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                              resIS.snd.snd.active = false ∧
                                (∀ (amt : Rat),
                                    OGMR.ApiContract.inScopeSupply resIS.snd.snd amt =
                                      Except.error OGMR.ApiStatus.invalidState) ∧
                                  OGMR.ApiContract.inScopeClose resIS.snd.snd =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    (∀ (loc : Locus),
                                        OGMR.ApiContract.inScopeSetOutLocus resIS.snd.snd
                                            loc =
                                          Except.error OGMR.ApiStatus.invalidState) ∧
                                      ∀ (sid : Nat),
                                        ctx.nextScopeId ≤ sid →
                                          sid < resIS.fst.nextScopeId →
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                resIS.fst sid ∧
                                              OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                  ctxG sid ∧
                                                OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxEnter2 sid ∧
                                                  OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxExec2 sid) ∧
              (∀ (onEnter : W → Option (OGMR.ApiContract.OutScopeToken Locus) → W)
                  (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
                  (p2 : OGMR.ApiContract.CallbackProg W Locus)
                  (f2 : OGMR.ApiContract.ScopeFrames Locus),
                  have resOS :=
                    OGMR.ApiContract.dispatchOutStepFrame ctx runA outKind conceptId
                      onEnter body;
                  have ctxG := OGMR.ApiContract.withCallbackGuard resOS.fst runB gBody;
                  have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
                  have ctxExec2 :=
                    (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
                  OGMR.ApiContract.ContextInv resOS.fst ∧
                    OGMR.ApiContract.ContextInv ctxG ∧
                      resOS.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                        resOS.fst.activeScopeIds = ctx.activeScopeIds ∧
                          resOS.fst.contextId = ctx.contextId ∧
                            ctx.nextScopeId < resOS.fst.nextScopeId ∧
                              resOS.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                                (conceptId = none →
                                    resOS.snd.fst.consumed = 0 ∧
                                      resOS.snd.fst.newOutLocus = none ∧
                                        resOS.snd.fst.matchList = [] ∧
                                          resOS.snd.fst.shouldClose = false ∧
                                            resOS.snd.snd = none) ∧
                                  (outKind = OGMR.ApiContract.OutScopeKind.outPulse →
                                      resOS.snd.fst.shouldClose = false) ∧
                                    (∀ (tok : OGMR.ApiContract.OutScopeToken Locus),
                                        resOS.snd.snd = some tok → tok.active = false) ∧
                                      (have expectedErr :=
                                          if conceptId.isNone = true then
                                            OGMR.ApiStatus.invalidArgument
                                          else OGMR.ApiStatus.invalidState;
                                        (∀ (cons : Rat),
                                            OGMR.ApiContract.outScopeConsumeOpt
                                                resOS.snd.snd cons =
                                              Except.error expectedErr) ∧
                                          OGMR.ApiContract.outScopeCloseOpt
                                                resOS.snd.snd =
                                              Except.error expectedErr ∧
                                            ∀ (loc : Locus),
                                              OGMR.ApiContract.outScopeSetOutLocusOpt
                                                    resOS.snd.snd loc =
                                                  Except.error expectedErr ∧
                                                ∀ (g : Rat),
                                                  OGMR.ApiContract.outScopeAddMatchOpt
                                                      resOS.snd.snd loc g =
                                                    Except.error expectedErr) ∧
                                        ∀ (sid : Nat),
                                          ctx.nextScopeId ≤ sid →
                                            sid < resOS.fst.nextScopeId →
                                              OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                  resOS.fst sid ∧
                                                OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxG sid ∧
                                                  OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                      ctxEnter2 sid ∧
                                                    OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                      ctxExec2 sid) ∧
                (∀ (onEnter : W → OGMR.ApiContract.LocusSinkToken Locus → W)
                    (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
                    (p2 : OGMR.ApiContract.CallbackProg W Locus)
                    (f2 : OGMR.ApiContract.ScopeFrames Locus),
                    have resM :=
                      OGMR.ApiContract.dispatchMergeFrame ctx runA onEnter body;
                    have ctxG := OGMR.ApiContract.withCallbackGuard resM.fst runB gBody;
                    have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
                    have ctxExec2 :=
                      (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
                    OGMR.ApiContract.ContextInv resM.fst ∧
                      OGMR.ApiContract.ContextInv ctxG ∧
                        resM.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                          resM.fst.activeScopeIds = ctx.activeScopeIds ∧
                            resM.fst.contextId = ctx.contextId ∧
                              ctx.nextScopeId < resM.fst.nextScopeId ∧
                                resM.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                                  resM.snd.snd.active = false ∧
                                    (∀ (loc : Locus),
                                        OGMR.ApiContract.locusSinkWrite resM.snd.snd loc =
                                          Except.error OGMR.ApiStatus.invalidState) ∧
                                      ∀ (sid : Nat),
                                        ctx.nextScopeId ≤ sid →
                                          sid < resM.fst.nextScopeId →
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                resM.fst sid ∧
                                              OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                  ctxG sid ∧
                                                OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxEnter2 sid ∧
                                                  OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxExec2 sid) ∧
                  have ctxA :=
                    { contextId := ctx.contextId, world := ctx.world,
                      nextRunId := ctx.nextRunId, runs := ctx.runs,
                      activeCallbackRuns := runA :: ctx.activeCallbackRuns,
                      nextScopeId := ctx.nextScopeId,
                      activeScopeIds := ctx.activeScopeIds };
                  have ctxAB :=
                    { contextId := ctxA.contextId, world := ctxA.world,
                      nextRunId := ctxA.nextRunId, runs := ctxA.runs,
                      activeCallbackRuns := runB :: ctxA.activeCallbackRuns,
                      nextScopeId := ctxA.nextScopeId,
                      activeScopeIds := ctxA.activeScopeIds };
                  (runA ≠ 0 →
                      ∀ (dTau : Rat),
                        OGMR.ApiContract.ctxStepRun ctxAB runA dTau =
                          Except.error OGMR.ApiStatus.reentrantCall) ∧
                    (runA ≠ 0 →
                        OGMR.ApiContract.ctxCancelRun ctxAB runA =
                          Except.error OGMR.ApiStatus.reentrantCall) ∧
                      OGMR.ApiContract.ctxReleaseRun ctxAB runA = ctxAB ∧
                        (runB ≠ 0 →
                            ∀ (dTau : Rat),
                              OGMR.ApiContract.ctxStepRun ctxAB runB dTau =
                                Except.error OGMR.ApiStatus.reentrantCall) ∧
                          ∀ (runC : Nat),
                            runC ≠ runA →
                              runC ≠ runB →
                                ¬runC ∈ ctx.activeCallbackRuns →
                                  (∀ (dTau : Rat),
                                      OGMR.ApiContract.ctxStepRun ctxAB runC dTau ≠
                                        Except.error OGMR.ApiStatus.reentrantCall) ∧
                                    OGMR.ApiContract.ctxCancelRun ctxAB runC ≠
                                      Except.error OGMR.ApiStatus.reentrantCall
```

</details>

<a id="proof-iface_scoped_tokens"></a>
#### Scoped Callback Token Permissions

**Primary Lean 4 Declaration**: `OGMR.ApiContract.scoped_callback_firewall_exact` (theorem)

| Property | Lean 4 Theorem |
|---|---|
| Cross-Context Callback Token Isolation | `OGMR.ApiContract.api_cross_context_token_isolation` |

<details>
<summary>Lean 4 Signatures (theorem <code>OGMR.ApiContract.scoped_callback_firewall_exact</code> + 1 property theorem)</summary>

```lean
theorem OGMR.ApiContract.scoped_callback_firewall_exact :
  ∀ {Locus : Type},
    (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
        (it : OGMR.ApiContract.InScopeToken Locus)
        (ut : OGMR.ApiContract.OutScopeToken Locus)
        (lt : OGMR.ApiContract.LocusSinkToken Locus) (bw : OGMR.Bandwidth Rat)
        (loc : Locus) (amt cons g : Rat) (cmd : OGMR.ApiContract.ScopedActionCmd Locus),
        ot.active = false →
          it.active = false →
            ut.active = false →
              lt.active = false →
                OGMR.ApiContract.openScopeSetBandwidth ot bw =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  OGMR.ApiContract.openScopeSetOutLocus ot loc =
                      Except.error OGMR.ApiStatus.invalidState ∧
                    OGMR.ApiContract.openScopeClose ot =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.openScopeSetBandwidthOpt none bw =
                          Except.error OGMR.ApiStatus.invalidArgument ∧
                        OGMR.ApiContract.openScopeSetOutLocusOpt none loc =
                            Except.error OGMR.ApiStatus.invalidArgument ∧
                          OGMR.ApiContract.openScopeCloseOpt none =
                              Except.error OGMR.ApiStatus.invalidArgument ∧
                            OGMR.ApiContract.inScopeSupply it amt =
                                Except.error OGMR.ApiStatus.invalidState ∧
                              OGMR.ApiContract.inScopeSetOutLocus it loc =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                OGMR.ApiContract.inScopeClose it =
                                    Except.error OGMR.ApiStatus.invalidState ∧
                                  OGMR.ApiContract.outScopeConsume ut cons =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    OGMR.ApiContract.outScopeAddMatch ut loc g =
                                        Except.error OGMR.ApiStatus.invalidState ∧
                                      OGMR.ApiContract.outScopeSetOutLocus ut loc =
                                          Except.error OGMR.ApiStatus.invalidState ∧
                                        OGMR.ApiContract.outScopeClose ut =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.outScopeConsumeOpt none cons =
                                              Except.error
                                                OGMR.ApiStatus.invalidArgument ∧
                                            OGMR.ApiContract.outScopeAddMatchOpt none loc
                                                  g =
                                                Except.error
                                                  OGMR.ApiStatus.invalidArgument ∧
                                              OGMR.ApiContract.outScopeSetOutLocusOpt none
                                                    loc =
                                                  Except.error
                                                    OGMR.ApiStatus.invalidArgument ∧
                                                OGMR.ApiContract.outScopeCloseOpt none =
                                                    Except.error
                                                      OGMR.ApiStatus.invalidArgument ∧
                                                  OGMR.ApiContract.locusSinkWrite lt loc =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidState ∧
                                                    OGMR.ApiContract.applyScopedAction
                                                        none cmd =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidArgument) ∧
      (∀ (ctxId sid : Nat) (cmd : OGMR.ApiContract.ScopedActionCmd Locus),
          OGMR.ApiContract.mintFrameHandle ctxId sid
                (OGMR.ApiContract.AdapterCallbackFrame.outChannelOpen none) =
              none ∧
            OGMR.ApiContract.mintFrameHandle ctxId sid
                  (OGMR.ApiContract.AdapterCallbackFrame.outChannelPulse none) =
                none ∧
              OGMR.ApiContract.mintFrameHandle ctxId sid
                    (OGMR.ApiContract.AdapterCallbackFrame.outChannelStream none) =
                  none ∧
                OGMR.ApiContract.mintFrameHandle ctxId sid
                      OGMR.ApiContract.AdapterCallbackFrame.inChannelClose =
                    none ∧
                  OGMR.ApiContract.mintFrameHandle ctxId sid
                        OGMR.ApiContract.AdapterCallbackFrame.outChannelClose =
                      none ∧
                    OGMR.ApiContract.mintFrameHandle ctxId sid
                          OGMR.ApiContract.AdapterCallbackFrame.classifyLocus =
                        none ∧
                      OGMR.ApiContract.mintFrameHandle ctxId sid
                            OGMR.ApiContract.AdapterCallbackFrame.onDiagnostic =
                          none ∧
                        OGMR.ApiContract.mintFrameHandle ctxId sid
                              OGMR.ApiContract.AdapterCallbackFrame.cancelResidual =
                            none ∧
                          OGMR.ApiContract.applyScopedAction
                                (OGMR.ApiContract.mintFrameHandle ctxId sid
                                  (OGMR.ApiContract.AdapterCallbackFrame.outChannelOpen
                                    none))
                                cmd =
                              Except.error OGMR.ApiStatus.invalidArgument ∧
                            OGMR.ApiContract.applyScopedAction
                                  (OGMR.ApiContract.mintFrameHandle ctxId sid
                                    (OGMR.ApiContract.AdapterCallbackFrame.outChannelPulse
                                      none))
                                  cmd =
                                Except.error OGMR.ApiStatus.invalidArgument ∧
                              OGMR.ApiContract.applyScopedAction
                                    (OGMR.ApiContract.mintFrameHandle ctxId sid
                                      (OGMR.ApiContract.AdapterCallbackFrame.outChannelStream
                                        none))
                                    cmd =
                                  Except.error OGMR.ApiStatus.invalidArgument ∧
                                OGMR.ApiContract.applyScopedAction
                                      (OGMR.ApiContract.mintFrameHandle ctxId sid
                                        OGMR.ApiContract.AdapterCallbackFrame.inChannelClose)
                                      cmd =
                                    Except.error OGMR.ApiStatus.invalidArgument ∧
                                  OGMR.ApiContract.applyScopedAction
                                        (OGMR.ApiContract.mintFrameHandle ctxId sid
                                          OGMR.ApiContract.AdapterCallbackFrame.outChannelClose)
                                        cmd =
                                      Except.error OGMR.ApiStatus.invalidArgument ∧
                                    OGMR.ApiContract.applyScopedAction
                                          (OGMR.ApiContract.mintFrameHandle ctxId sid
                                            OGMR.ApiContract.AdapterCallbackFrame.classifyLocus)
                                          cmd =
                                        Except.error OGMR.ApiStatus.invalidArgument ∧
                                      OGMR.ApiContract.applyScopedAction
                                            (OGMR.ApiContract.mintFrameHandle ctxId sid
                                              OGMR.ApiContract.AdapterCallbackFrame.onDiagnostic)
                                            cmd =
                                          Except.error OGMR.ApiStatus.invalidArgument ∧
                                        OGMR.ApiContract.applyScopedAction
                                            (OGMR.ApiContract.mintFrameHandle ctxId sid
                                              OGMR.ApiContract.AdapterCallbackFrame.cancelResidual)
                                            cmd =
                                          Except.error OGMR.ApiStatus.invalidArgument) ∧
        (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus) (ctxId sid c : Nat)
            (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
            ot.active = true →
              OGMR.ApiContract.openScopeSetBandwidth ot bw =
                  Except.ok
                    { contextId := ot.contextId, active := ot.active, kind := ot.kind,
                      scopeId := ot.scopeId, bandwidth := bw, outLocus := ot.outLocus,
                      shouldClose := ot.shouldClose } ∧
                OGMR.ApiContract.openScopeSetOutLocus ot loc =
                    Except.ok
                      { contextId := ot.contextId, active := ot.active, kind := ot.kind,
                        scopeId := ot.scopeId, bandwidth := ot.bandwidth,
                        outLocus := some loc, shouldClose := ot.shouldClose } ∧
                  OGMR.ApiContract.openScopeClose ot =
                      Except.ok
                        { contextId := ot.contextId, active := ot.active, kind := ot.kind,
                          scopeId := ot.scopeId, bandwidth := ot.bandwidth,
                          outLocus := ot.outLocus, shouldClose := true } ∧
                    ∀ (fr : OGMR.ApiContract.AdapterCallbackFrame),
                      fr ∈
                          [OGMR.ApiContract.AdapterCallbackFrame.inChannelOpen,
                            OGMR.ApiContract.AdapterCallbackFrame.outChannelOpen
                              (some c)] →
                        have h := OGMR.ApiContract.mintFrameHandle ctxId sid fr;
                        have kind :=
                          match fr with
                          | OGMR.ApiContract.AdapterCallbackFrame.inChannelOpen =>
                            OGMR.ApiContract.OpenScopeKind.inChannelOpen
                          | x => OGMR.ApiContract.OpenScopeKind.outChannelOpen;
                        have base :=
                          { contextId := ctxId, active := true, kind := kind,
                            scopeId := sid };
                        OGMR.ApiContract.applyScopedAction h
                              (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth bw) =
                            Except.ok
                              (OGMR.ApiContract.ScopedHandle.openScope
                                { contextId := base.contextId, active := base.active,
                                  kind := base.kind, scopeId := base.scopeId,
                                  bandwidth := bw, outLocus := base.outLocus,
                                  shouldClose := base.shouldClose }) ∧
                          OGMR.ApiContract.applyScopedAction h
                                (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus loc) =
                              Except.ok
                                (OGMR.ApiContract.ScopedHandle.openScope
                                  { contextId := base.contextId, active := base.active,
                                    kind := base.kind, scopeId := base.scopeId,
                                    bandwidth := base.bandwidth, outLocus := some loc,
                                    shouldClose := base.shouldClose }) ∧
                            OGMR.ApiContract.applyScopedAction h
                                  OGMR.ApiContract.ScopedActionCmd.openClose =
                                Except.ok
                                  (OGMR.ApiContract.ScopedHandle.openScope
                                    { contextId := base.contextId, active := base.active,
                                      kind := base.kind, scopeId := base.scopeId,
                                      bandwidth := base.bandwidth,
                                      outLocus := base.outLocus, shouldClose := true }) ∧
                              OGMR.ApiContract.applyScopedAction h
                                    (OGMR.ApiContract.ScopedActionCmd.inSupply amt) =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                OGMR.ApiContract.applyScopedAction h
                                      (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus
                                        loc) =
                                    Except.error OGMR.ApiStatus.invalidState ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        OGMR.ApiContract.ScopedActionCmd.inClose =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    OGMR.ApiContract.applyScopedAction h
                                          (OGMR.ApiContract.ScopedActionCmd.outConsume
                                            cons) =
                                        Except.error OGMR.ApiStatus.invalidState ∧
                                      OGMR.ApiContract.applyScopedAction h
                                            (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                              loc g) =
                                          Except.error OGMR.ApiStatus.invalidState ∧
                                        OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                                loc) =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.applyScopedAction h
                                                OGMR.ApiContract.ScopedActionCmd.outClose =
                                              Except.error OGMR.ApiStatus.invalidState ∧
                                            OGMR.ApiContract.applyScopedAction h
                                                (OGMR.ApiContract.ScopedActionCmd.locusWrite
                                                  loc) =
                                              Except.error OGMR.ApiStatus.invalidState) ∧
          (∀ (it : OGMR.ApiContract.InScopeToken Locus) (ctxId sid : Nat)
              (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
              it.active = true →
                have h :=
                  OGMR.ApiContract.mintFrameHandle ctxId sid
                    OGMR.ApiContract.AdapterCallbackFrame.inChannelStep;
                have base := { contextId := ctxId, active := true, scopeId := sid };
                OGMR.ApiContract.inScopeSupply it amt =
                    Except.ok
                      { contextId := it.contextId, active := it.active,
                        scopeId := it.scopeId, supply := amt, outLocus := it.outLocus,
                        shouldClose := it.shouldClose } ∧
                  OGMR.ApiContract.inScopeSetOutLocus it loc =
                      Except.ok
                        { contextId := it.contextId, active := it.active,
                          scopeId := it.scopeId, supply := it.supply,
                          outLocus := some loc, shouldClose := it.shouldClose } ∧
                    OGMR.ApiContract.inScopeClose it =
                        Except.ok
                          { contextId := it.contextId, active := it.active,
                            scopeId := it.scopeId, supply := it.supply,
                            outLocus := it.outLocus, shouldClose := true } ∧
                      OGMR.ApiContract.applyScopedAction h
                            (OGMR.ApiContract.ScopedActionCmd.inSupply amt) =
                          Except.ok
                            (OGMR.ApiContract.ScopedHandle.inScope
                              { contextId := base.contextId, active := base.active,
                                scopeId := base.scopeId, supply := amt,
                                outLocus := base.outLocus,
                                shouldClose := base.shouldClose }) ∧
                        OGMR.ApiContract.applyScopedAction h
                              (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus loc) =
                            Except.ok
                              (OGMR.ApiContract.ScopedHandle.inScope
                                { contextId := base.contextId, active := base.active,
                                  scopeId := base.scopeId, supply := base.supply,
                                  outLocus := some loc,
                                  shouldClose := base.shouldClose }) ∧
                          OGMR.ApiContract.applyScopedAction h
                                OGMR.ApiContract.ScopedActionCmd.inClose =
                              Except.ok
                                (OGMR.ApiContract.ScopedHandle.inScope
                                  { contextId := base.contextId, active := base.active,
                                    scopeId := base.scopeId, supply := base.supply,
                                    outLocus := base.outLocus, shouldClose := true }) ∧
                            OGMR.ApiContract.applyScopedAction h
                                  (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth bw) =
                                Except.error OGMR.ApiStatus.invalidState ∧
                              OGMR.ApiContract.applyScopedAction h
                                    (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus
                                      loc) =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                OGMR.ApiContract.applyScopedAction h
                                      OGMR.ApiContract.ScopedActionCmd.openClose =
                                    Except.error OGMR.ApiStatus.invalidState ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        (OGMR.ApiContract.ScopedActionCmd.outConsume
                                          cons) =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    OGMR.ApiContract.applyScopedAction h
                                          (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                            loc g) =
                                        Except.error OGMR.ApiStatus.invalidState ∧
                                      OGMR.ApiContract.applyScopedAction h
                                            (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                              loc) =
                                          Except.error OGMR.ApiStatus.invalidState ∧
                                        OGMR.ApiContract.applyScopedAction h
                                              OGMR.ApiContract.ScopedActionCmd.outClose =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.locusWrite
                                                loc) =
                                            Except.error OGMR.ApiStatus.invalidState) ∧
            (∀ (ut : OGMR.ApiContract.OutScopeToken Locus) (ctxId sid c : Nat)
                (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
                ut.active = true →
                  ut.kind = OGMR.ApiContract.OutScopeKind.outPulse →
                    have h :=
                      OGMR.ApiContract.mintFrameHandle ctxId sid
                        (OGMR.ApiContract.AdapterCallbackFrame.outChannelPulse (some c));
                    have base :=
                      { contextId := ctxId, active := true,
                        kind := OGMR.ApiContract.OutScopeKind.outPulse, scopeId := sid };
                    OGMR.ApiContract.outScopeConsume ut cons =
                        Except.ok
                          { contextId := ut.contextId, active := ut.active,
                            kind := ut.kind, scopeId := ut.scopeId, consumed := cons,
                            outLocus := ut.outLocus, matchReports := ut.matchReports,
                            shouldClose := ut.shouldClose } ∧
                      OGMR.ApiContract.outScopeSetOutLocus ut loc =
                          Except.ok
                            { contextId := ut.contextId, active := ut.active,
                              kind := ut.kind, scopeId := ut.scopeId,
                              consumed := ut.consumed, outLocus := some loc,
                              matchReports := ut.matchReports,
                              shouldClose := ut.shouldClose } ∧
                        OGMR.ApiContract.outScopeClose ut = Except.ok ut ∧
                          (g < 0 →
                              OGMR.ApiContract.outScopeAddMatch ut loc g =
                                Except.error OGMR.ApiStatus.invalidArgument) ∧
                            (¬g < 0 →
                                OGMR.ApiContract.outScopeAddMatch ut loc g =
                                  Except.ok
                                    { contextId := ut.contextId, active := ut.active,
                                      kind := ut.kind, scopeId := ut.scopeId,
                                      consumed := ut.consumed, outLocus := ut.outLocus,
                                      matchReports :=
                                        ut.matchReports ++
                                          [{ hitLocus := loc, gain := g }],
                                      shouldClose := ut.shouldClose }) ∧
                              OGMR.ApiContract.applyScopedAction h
                                    (OGMR.ApiContract.ScopedActionCmd.outConsume cons) =
                                  Except.ok
                                    (OGMR.ApiContract.ScopedHandle.outScope
                                      { contextId := base.contextId,
                                        active := base.active, kind := base.kind,
                                        scopeId := base.scopeId, consumed := cons,
                                        outLocus := base.outLocus,
                                        matchReports := base.matchReports,
                                        shouldClose := base.shouldClose }) ∧
                                OGMR.ApiContract.applyScopedAction h
                                      (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                        loc) =
                                    Except.ok
                                      (OGMR.ApiContract.ScopedHandle.outScope
                                        { contextId := base.contextId,
                                          active := base.active, kind := base.kind,
                                          scopeId := base.scopeId,
                                          consumed := base.consumed, outLocus := some loc,
                                          matchReports := base.matchReports,
                                          shouldClose := base.shouldClose }) ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        OGMR.ApiContract.ScopedActionCmd.outClose =
                                      Except.ok
                                        (OGMR.ApiContract.ScopedHandle.outScope base) ∧
                                    (g < 0 →
                                        OGMR.ApiContract.applyScopedAction h
                                            (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                              loc g) =
                                          Except.error OGMR.ApiStatus.invalidArgument) ∧
                                      (¬g < 0 →
                                          OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                                loc g) =
                                            Except.ok
                                              (OGMR.ApiContract.ScopedHandle.outScope
                                                { contextId := base.contextId,
                                                  active := base.active,
                                                  kind := base.kind,
                                                  scopeId := base.scopeId,
                                                  consumed := base.consumed,
                                                  outLocus := base.outLocus,
                                                  matchReports :=
                                                    [{ hitLocus := loc, gain := g }],
                                                  shouldClose := base.shouldClose })) ∧
                                        OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth
                                                bw) =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.applyScopedAction h
                                                (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus
                                                  loc) =
                                              Except.error OGMR.ApiStatus.invalidState ∧
                                            OGMR.ApiContract.applyScopedAction h
                                                  OGMR.ApiContract.ScopedActionCmd.openClose =
                                                Except.error OGMR.ApiStatus.invalidState ∧
                                              OGMR.ApiContract.applyScopedAction h
                                                    (OGMR.ApiContract.ScopedActionCmd.inSupply
                                                      amt) =
                                                  Except.error
                                                    OGMR.ApiStatus.invalidState ∧
                                                OGMR.ApiContract.applyScopedAction h
                                                      (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus
                                                        loc) =
                                                    Except.error
                                                      OGMR.ApiStatus.invalidState ∧
                                                  OGMR.ApiContract.applyScopedAction h
                                                        OGMR.ApiContract.ScopedActionCmd.inClose =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidState ∧
                                                    OGMR.ApiContract.applyScopedAction h
                                                        (OGMR.ApiContract.ScopedActionCmd.locusWrite
                                                          loc) =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidState) ∧
              (∀ (ut : OGMR.ApiContract.OutScopeToken Locus) (ctxId sid c : Nat)
                  (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
                  ut.active = true →
                    ut.kind = OGMR.ApiContract.OutScopeKind.outStream →
                      have h :=
                        OGMR.ApiContract.mintFrameHandle ctxId sid
                          (OGMR.ApiContract.AdapterCallbackFrame.outChannelStream
                            (some c));
                      have base :=
                        { contextId := ctxId, active := true,
                          kind := OGMR.ApiContract.OutScopeKind.outStream,
                          scopeId := sid };
                      OGMR.ApiContract.outScopeConsume ut cons =
                          Except.ok
                            { contextId := ut.contextId, active := ut.active,
                              kind := ut.kind, scopeId := ut.scopeId, consumed := cons,
                              outLocus := ut.outLocus, matchReports := ut.matchReports,
                              shouldClose := ut.shouldClose } ∧
                        OGMR.ApiContract.outScopeSetOutLocus ut loc =
                            Except.ok
                              { contextId := ut.contextId, active := ut.active,
                                kind := ut.kind, scopeId := ut.scopeId,
                                consumed := ut.consumed, outLocus := some loc,
                                matchReports := ut.matchReports,
                                shouldClose := ut.shouldClose } ∧
                          OGMR.ApiContract.outScopeClose ut =
                              Except.ok
                                { contextId := ut.contextId, active := ut.active,
                                  kind := ut.kind, scopeId := ut.scopeId,
                                  consumed := ut.consumed, outLocus := ut.outLocus,
                                  matchReports := ut.matchReports, shouldClose := true } ∧
                            (g < 0 →
                                OGMR.ApiContract.outScopeAddMatch ut loc g =
                                  Except.error OGMR.ApiStatus.invalidArgument) ∧
                              (¬g < 0 →
                                  OGMR.ApiContract.outScopeAddMatch ut loc g =
                                    Except.ok
                                      { contextId := ut.contextId, active := ut.active,
                                        kind := ut.kind, scopeId := ut.scopeId,
                                        consumed := ut.consumed, outLocus := ut.outLocus,
                                        matchReports :=
                                          ut.matchReports ++
                                            [{ hitLocus := loc, gain := g }],
                                        shouldClose := ut.shouldClose }) ∧
                                OGMR.ApiContract.applyScopedAction h
                                      (OGMR.ApiContract.ScopedActionCmd.outConsume cons) =
                                    Except.ok
                                      (OGMR.ApiContract.ScopedHandle.outScope
                                        { contextId := base.contextId,
                                          active := base.active, kind := base.kind,
                                          scopeId := base.scopeId, consumed := cons,
                                          outLocus := base.outLocus,
                                          matchReports := base.matchReports,
                                          shouldClose := base.shouldClose }) ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                          loc) =
                                      Except.ok
                                        (OGMR.ApiContract.ScopedHandle.outScope
                                          { contextId := base.contextId,
                                            active := base.active, kind := base.kind,
                                            scopeId := base.scopeId,
                                            consumed := base.consumed,
                                            outLocus := some loc,
                                            matchReports := base.matchReports,
                                            shouldClose := base.shouldClose }) ∧
                                    OGMR.ApiContract.applyScopedAction h
                                          OGMR.ApiContract.ScopedActionCmd.outClose =
                                        Except.ok
                                          (OGMR.ApiContract.ScopedHandle.outScope
                                            { contextId := base.contextId,
                                              active := base.active, kind := base.kind,
                                              scopeId := base.scopeId,
                                              consumed := base.consumed,
                                              outLocus := base.outLocus,
                                              matchReports := base.matchReports,
                                              shouldClose := true }) ∧
                                      (g < 0 →
                                          OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                                loc g) =
                                            Except.error OGMR.ApiStatus.invalidArgument) ∧
                                        (¬g < 0 →
                                            OGMR.ApiContract.applyScopedAction h
                                                (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                                  loc g) =
                                              Except.ok
                                                (OGMR.ApiContract.ScopedHandle.outScope
                                                  { contextId := base.contextId,
                                                    active := base.active,
                                                    kind := base.kind,
                                                    scopeId := base.scopeId,
                                                    consumed := base.consumed,
                                                    outLocus := base.outLocus,
                                                    matchReports :=
                                                      [{ hitLocus := loc, gain := g }],
                                                    shouldClose := base.shouldClose })) ∧
                                          OGMR.ApiContract.applyScopedAction h
                                                (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth
                                                  bw) =
                                              Except.error OGMR.ApiStatus.invalidState ∧
                                            OGMR.ApiContract.applyScopedAction h
                                                  (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus
                                                    loc) =
                                                Except.error OGMR.ApiStatus.invalidState ∧
                                              OGMR.ApiContract.applyScopedAction h
                                                    OGMR.ApiContract.ScopedActionCmd.openClose =
                                                  Except.error
                                                    OGMR.ApiStatus.invalidState ∧
                                                OGMR.ApiContract.applyScopedAction h
                                                      (OGMR.ApiContract.ScopedActionCmd.inSupply
                                                        amt) =
                                                    Except.error
                                                      OGMR.ApiStatus.invalidState ∧
                                                  OGMR.ApiContract.applyScopedAction h
                                                        (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus
                                                          loc) =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidState ∧
                                                    OGMR.ApiContract.applyScopedAction h
                                                          OGMR.ApiContract.ScopedActionCmd.inClose =
                                                        Except.error
                                                          OGMR.ApiStatus.invalidState ∧
                                                      OGMR.ApiContract.applyScopedAction h
                                                          (OGMR.ApiContract.ScopedActionCmd.locusWrite
                                                            loc) =
                                                        Except.error
                                                          OGMR.ApiStatus.invalidState) ∧
                ∀ (lt : OGMR.ApiContract.LocusSinkToken Locus) (ctxId sid : Nat)
                  (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
                  lt.active = true →
                    have h :=
                      OGMR.ApiContract.mintFrameHandle ctxId sid
                        OGMR.ApiContract.AdapterCallbackFrame.mergeLoci;
                    have base := { contextId := ctxId, active := true, scopeId := sid };
                    OGMR.ApiContract.locusSinkWrite lt loc =
                        Except.ok
                          { contextId := lt.contextId, active := lt.active,
                            scopeId := lt.scopeId, written := some loc } ∧
                      OGMR.ApiContract.applyScopedAction h
                            (OGMR.ApiContract.ScopedActionCmd.locusWrite loc) =
                          Except.ok
                            (OGMR.ApiContract.ScopedHandle.locusSink
                              { contextId := base.contextId, active := base.active,
                                scopeId := base.scopeId, written := some loc }) ∧
                        OGMR.ApiContract.applyScopedAction h
                              (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth bw) =
                            Except.error OGMR.ApiStatus.invalidState ∧
                          OGMR.ApiContract.applyScopedAction h
                                (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus loc) =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            OGMR.ApiContract.applyScopedAction h
                                  OGMR.ApiContract.ScopedActionCmd.openClose =
                                Except.error OGMR.ApiStatus.invalidState ∧
                              OGMR.ApiContract.applyScopedAction h
                                    (OGMR.ApiContract.ScopedActionCmd.inSupply amt) =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                OGMR.ApiContract.applyScopedAction h
                                      (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus
                                        loc) =
                                    Except.error OGMR.ApiStatus.invalidState ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        OGMR.ApiContract.ScopedActionCmd.inClose =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    OGMR.ApiContract.applyScopedAction h
                                          (OGMR.ApiContract.ScopedActionCmd.outConsume
                                            cons) =
                                        Except.error OGMR.ApiStatus.invalidState ∧
                                      OGMR.ApiContract.applyScopedAction h
                                            (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                              loc g) =
                                          Except.error OGMR.ApiStatus.invalidState ∧
                                        OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                                loc) =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.applyScopedAction h
                                              OGMR.ApiContract.ScopedActionCmd.outClose =
                                            Except.error OGMR.ApiStatus.invalidState
```

```lean
theorem OGMR.ApiContract.api_cross_context_token_isolation :
  ∀ {W Locus : Type} (a b : OGMR.ApiContract.MultiRunContext W Locus),
    a.contextId ≠ b.contextId →
      ∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
        (it : OGMR.ApiContract.InScopeToken Locus)
        (ut : OGMR.ApiContract.OutScopeToken Locus)
        (lt : OGMR.ApiContract.LocusSinkToken Locus)
        (sh : OGMR.ApiContract.ScopedHandle Locus)
        (cmd : OGMR.ApiContract.ScopedActionCmd Locus),
        ot.contextId = a.contextId →
          it.contextId = a.contextId →
            ut.contextId = a.contextId →
              lt.contextId = a.contextId →
                sh.contextId = a.contextId →
                  ot.active = true →
                    it.active = true →
                      ut.active = true →
                        lt.active = true →
                          sh.isActive = true →
                            ∀ (bw : OGMR.Bandwidth Rat) (loc : Locus)
                              (amt cons gain : Rat)
                              (fs : OGMR.ApiContract.ScopeFrames Locus),
                              OGMR.ApiContract.ctxOpenScopeSetBandwidth b ot bw =
                                  Except.error OGMR.ApiStatus.invalidArgument ∧
                                OGMR.ApiContract.ctxOpenScopeSetOutLocus b ot loc =
                                    Except.error OGMR.ApiStatus.invalidArgument ∧
                                  OGMR.ApiContract.ctxOpenScopeClose b ot =
                                      Except.error OGMR.ApiStatus.invalidArgument ∧
                                    OGMR.ApiContract.ctxInScopeSupply b it amt =
                                        Except.error OGMR.ApiStatus.invalidArgument ∧
                                      OGMR.ApiContract.ctxInScopeSetOutLocus b it loc =
                                          Except.error OGMR.ApiStatus.invalidArgument ∧
                                        OGMR.ApiContract.ctxInScopeClose b it =
                                            Except.error OGMR.ApiStatus.invalidArgument ∧
                                          OGMR.ApiContract.ctxOutScopeConsume b ut cons =
                                              Except.error
                                                OGMR.ApiStatus.invalidArgument ∧
                                            OGMR.ApiContract.ctxOutScopeAddMatch b ut loc
                                                  gain =
                                                Except.error
                                                  OGMR.ApiStatus.invalidArgument ∧
                                              OGMR.ApiContract.ctxOutScopeSetOutLocus b ut
                                                    loc =
                                                  Except.error
                                                    OGMR.ApiStatus.invalidArgument ∧
                                                OGMR.ApiContract.ctxOutScopeClose b ut =
                                                    Except.error
                                                      OGMR.ApiStatus.invalidArgument ∧
                                                  OGMR.ApiContract.ctxLocusSinkWrite b lt
                                                        loc =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidArgument ∧
                                                    OGMR.ApiContract.ctxApplyScopedAction
                                                          b (some sh) cmd =
                                                        Except.error
                                                          OGMR.ApiStatus.invalidArgument ∧
                                                      OGMR.ApiContract.execCallbackProg
                                                            (OGMR.ApiContract.CallbackProg.callOpenSetBandwidth
                                                              (fun x => ot) fun x => bw)
                                                            b fs =
                                                          (b, fs) ∧
                                                        OGMR.ApiContract.execCallbackProg
                                                              (OGMR.ApiContract.CallbackProg.callOpenSetOutLocus
                                                                (fun x => ot) fun x =>
                                                                loc)
                                                              b fs =
                                                            (b, fs) ∧
                                                          OGMR.ApiContract.execCallbackProg
                                                                (OGMR.ApiContract.CallbackProg.callOpenClose
                                                                  fun x => ot)
                                                                b fs =
                                                              (b, fs) ∧
                                                            OGMR.ApiContract.execCallbackProg
                                                                  (OGMR.ApiContract.CallbackProg.callInSupply
                                                                    (fun x => it) fun x =>
                                                                    amt)
                                                                  b fs =
                                                                (b, fs) ∧
                                                              OGMR.ApiContract.execCallbackProg
                                                                    (OGMR.ApiContract.CallbackProg.callInSetOutLocus
                                                                      (fun x => it)
                                                                      fun x => loc)
                                                                    b fs =
                                                                  (b, fs) ∧
                                                                OGMR.ApiContract.execCallbackProg
                                                                      (OGMR.ApiContract.CallbackProg.callInClose
                                                                        fun x => it)
                                                                      b fs =
                                                                    (b, fs) ∧
                                                                  OGMR.ApiContract.execCallbackProg
                                                                        (OGMR.ApiContract.CallbackProg.callOutConsume
                                                                          (fun x => ut)
                                                                          fun x => cons)
                                                                        b fs =
                                                                      (b, fs) ∧
                                                                    OGMR.ApiContract.execCallbackProg
                                                                          (OGMR.ApiContract.CallbackProg.callOutAddMatch
                                                                            (fun x => ut)
                                                                            (fun x => loc)
                                                                            fun x => gain)
                                                                          b fs =
                                                                        (b, fs) ∧
                                                                      OGMR.ApiContract.execCallbackProg
                                                                            (OGMR.ApiContract.CallbackProg.callOutSetOutLocus
                                                                              (fun x =>
                                                                                ut)
                                                                              fun x =>
                                                                              loc)
                                                                            b fs =
                                                                          (b, fs) ∧
                                                                        OGMR.ApiContract.execCallbackProg
                                                                              (OGMR.ApiContract.CallbackProg.callOutClose
                                                                                fun x =>
                                                                                ut)
                                                                              b fs =
                                                                            (b, fs) ∧
                                                                          OGMR.ApiContract.execCallbackProg
                                                                                (OGMR.ApiContract.CallbackProg.callLocusWrite
                                                                                  (fun
                                                                                      x =>
                                                                                    lt)
                                                                                  fun x =>
                                                                                  loc)
                                                                                b fs =
                                                                              (b, fs) ∧
                                                                            ∀
                                                                              (ot0 :
                                                                                OGMR.ApiContract.OpenScopeToken
                                                                                  Locus)
                                                                              (it0 :
                                                                                OGMR.ApiContract.InScopeToken
                                                                                  Locus)
                                                                              (ut0 :
                                                                                OGMR.ApiContract.OutScopeToken
                                                                                  Locus)
                                                                              (lt0 :
                                                                                OGMR.ApiContract.LocusSinkToken
                                                                                  Locus)
                                                                              (sh0 :
                                                                                OGMR.ApiContract.ScopedHandle
                                                                                  Locus),
                                                                              ⋯
```

</details>

### 3.4 Tier 1 Walkthrough Proofs (`runtime.md` §5)

<a id="proof-ex1"></a>
#### Scenario 1: Conversion Diamond and Throttled Sensor

**Primary Lean 4 Declaration**: `OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact</code>)</summary>

```lean
theorem OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact :
  have resFull := OGMR.Examples.Ex1.runDiscrete;
  have resCap := OGMR.Examples.Ex1.runDiscrete (some 1000000);
  resFull.world = resCap.world ∧
    resFull.run.status = OGMR.RunStatus.finished ∧
      resCap.run.status = OGMR.RunStatus.finished ∧
        resFull.world.shockDmg = 56 ∧
          resFull.world.heatDmg = 14 ∧
            resFull.world.novaDmg = 3 ∧
              resFull.world.unhandledMana = 21 / 2 ∧
                resFull.world.unhandledFire = 3 ∧
                  resFull.world.unhandledIce = 1 ∧
                    (resFull.run.ledger OGMR.Examples.Ex1.mMana).inflow = 100 ∧
                      (resFull.run.ledger OGMR.Examples.Ex1.mMana).convIn = 5 ∧
                        (resFull.run.ledger OGMR.Examples.Ex1.mFire).convIn = 24 ∧
                          (resFull.run.ledger OGMR.Examples.Ex1.mIce).convIn = 60 ∧
                            resFull.held OGMR.Examples.Ex1.mMana = 0 ∧
                              resFull.held OGMR.Examples.Ex1.mFire = 0 ∧
                                resFull.held OGMR.Examples.Ex1.mIce = 0
```

</details>

<a id="proof-ex2"></a>
#### Scenario 2: Ballistic Projectile, Multi-Target Pierce, and Detonation

**Primary Lean 4 Declaration**: `OGMR.Examples.Ex2.ex2b_piercing_verified` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex2.ex2b_piercing_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex2.ex2b_piercing_verified :
  have res := OGMR.Examples.Ex2.run2B_pierce;
  res.run.status = OGMR.RunStatus.finished ∧
    res.world.ballClosed = 2 ∧
      res.world.lastCloseDist = 40 ∧
        res.world.healTotal = 8 ∧
          res.world.propConsumed = 12 ∧
            res.world.enemy1Dmg = 36 ∧
              res.world.enemy2Dmg = 44 ∧
                res.world.healTotal + res.world.propConsumed + res.world.enemy1Dmg +
                    res.world.enemy2Dmg =
                  100
```

</details>

<a id="proof-ex3"></a>
#### Scenario 3: Held Escrow and Deferred Settlement

**Primary Lean 4 Declaration**: `OGMR.Examples.Ex3.ex3_all_three_scenarios_verified` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex3.ex3_all_three_scenarios_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex3.ex3_all_three_scenarios_verified :
  OGMR.Examples.Ex3.runFunded.world.mergeCalls = 1 ∧
    OGMR.Examples.Ex3.runFunded.run.status = OGMR.RunStatus.active ∧
      OGMR.Examples.Ex3.runFunded.held OGMR.Examples.Ex3.mGold = 100 ∧
        OGMR.Examples.Ex3.runFunded.world.paidC = 0 ∧
          OGMR.Examples.Ex3.runFunded.world.refundA = 0 ∧
            OGMR.Examples.Ex3.runFunded.world.refundB = 0 ∧
              OGMR.Examples.Ex3.runDeal.run.status = OGMR.RunStatus.finished ∧
                OGMR.Examples.Ex3.runDeal.world.paidC = 100 ∧
                  OGMR.Examples.Ex3.runDeal.world.refundA = 0 ∧
                    OGMR.Examples.Ex3.runDeal.world.refundB = 0 ∧
                      OGMR.Examples.Ex3.runCancel.run.status = OGMR.RunStatus.finished ∧
                        OGMR.Examples.Ex3.runCancel.world.paidC = 0 ∧
                          OGMR.Examples.Ex3.runCancel.world.refundA = 60 ∧
                            OGMR.Examples.Ex3.runCancel.world.refundB = 40 ∧
                              OGMR.Examples.Ex3.runCrowdfundFail.run.status =
                                  OGMR.RunStatus.finished ∧
                                OGMR.Examples.Ex3.runCrowdfundFail.world.refundA = 60 ∧
                                  OGMR.Examples.Ex3.runCrowdfundFail.world.paidC = 0
```

</details>

<a id="proof-ex4"></a>
#### Scenario 4: Charge-and-Beam LIF Laser (FIXED vs EXACT_SUBSTEP)

**Primary Lean 4 Declaration**: `OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified :
  OGMR.Examples.Ex4.runEx4_t7.world.seenInTopoB = some (OGMR.Bandwidth.finite 10) ∧
    OGMR.Examples.Ex4.runEx4_t7.world.seenLaserTopoB = some (OGMR.Bandwidth.finite 10) ∧
      Option.map (fun c => (c.topoB, c.closed))
            OGMR.Examples.Ex4.runEx4_t4.run.inChannels.head? =
          some (OGMR.Bandwidth.finite 10, true) ∧
        OGMR.Examples.Ex4.runEx4_t4.run.status = OGMR.RunStatus.active ∧
          OGMR.Examples.Ex4.runEx4_t7.world.laserOpens = 1 ∧
            OGMR.Examples.Ex4.runEx4_t7.world.laserEmitted = 30 ∧
              (OGMR.Examples.Ex4.runEx4_t7.run.ledger OGMR.Examples.Ex4.mFire).inflow =
                  45 ∧
                (OGMR.Examples.Ex4.runEx4_t7.run.ledger
                      OGMR.Examples.Ex4.mFire).absorbed =
                  30
```

</details>

<a id="proof-ex5"></a>
#### Scenario 5: Contractive Echo Loop and Dead-State Flush

**Primary Lean 4 Declaration**: `OGMR.Examples.Ex5.ex5_echo_feedback_verified` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex5.ex5_echo_feedback_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex5.ex5_echo_feedback_verified :
  OGMR.Examples.Ex5.runEx5.run.status = OGMR.RunStatus.finished ∧
    OGMR.Examples.Ex5.runEx5.world.pulses = [50, 5, 5, 5, 5, 5, 5, 5, 5, 5] ∧
      OGMR.Examples.Ex5.runEx5.world.flushed = 5 ∧
        (OGMR.Examples.Ex5.runEx5.run.ledger OGMR.Examples.Ex5.mMana).absorbed = 95 ∧
          (OGMR.Examples.Ex5.runEx5.run.ledger OGMR.Examples.Ex5.mMana).unhandled = 5 ∧
            OGMR.Examples.Ex5.runEx5.held OGMR.Examples.Ex5.mMana = 0
```

</details>

<a id="proof-ex6"></a>
#### Scenario 6: Reversible Shield, Shatter Recoil, and Cancellation

**Primary Lean 4 Declaration**: `OGMR.Examples.Ex6.ex6_reversible_modulation_verified` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex6.ex6_reversible_modulation_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex6.ex6_reversible_modulation_verified :
  OGMR.Examples.Ex6.runEx6_t2.world.shieldActive = true ∧
    OGMR.Examples.Ex6.runEx6_t2.world.upkeepPaid = 20 ∧
      OGMR.Examples.Ex6.runEx6_naturalExpiry.run.status = OGMR.RunStatus.finished ∧
        OGMR.Examples.Ex6.runEx6_naturalExpiry.world.shieldActive = false ∧
          OGMR.Examples.Ex6.runEx6_naturalExpiry.world.upkeepPaid = 50 ∧
            OGMR.Examples.Ex6.runEx6_naturalExpiry.world.bossRecoilDmg = 0 ∧
              OGMR.Examples.Ex6.runEx6_naturalExpiry.world.closeReasons =
                  [OGMR.CloseReason.depleted] ∧
                OGMR.Examples.Ex6.runEx6_shattered.run.status = OGMR.RunStatus.finished ∧
                  OGMR.Examples.Ex6.runEx6_shattered.world.shieldActive = false ∧
                    OGMR.Examples.Ex6.runEx6_shattered.world.upkeepPaid = 20 ∧
                      OGMR.Examples.Ex6.runEx6_shattered.world.bossRecoilDmg = 30 ∧
                        OGMR.Examples.Ex6.runEx6_shattered.world.closeReasons =
                            [OGMR.CloseReason.byWorld] ∧
                          OGMR.Examples.Ex6.runEx6_shattered_dt1.run.status =
                              OGMR.RunStatus.finished ∧
                            OGMR.Examples.Ex6.runEx6_shattered_dt1.world.shieldActive =
                                false ∧
                              OGMR.Examples.Ex6.runEx6_shattered_dt1.world.upkeepPaid =
                                  20 ∧
                                OGMR.Examples.Ex6.runEx6_shattered_dt1.world.bossRecoilDmg =
                                    30 ∧
                                  OGMR.Examples.Ex6.runEx6_shattered_dt1.world.closeReasons =
                                      [OGMR.CloseReason.byWorld] ∧
                                    OGMR.Examples.Ex6.runEx6_cancelled.run.status =
                                        OGMR.RunStatus.cancelled ∧
                                      OGMR.Examples.Ex6.runEx6_cancelled.world.shieldActive =
                                          false ∧
                                        OGMR.Examples.Ex6.runEx6_cancelled.world.upkeepPaid =
                                            20 ∧
                                          OGMR.Examples.Ex6.runEx6_cancelled.world.bossRecoilDmg =
                                              0 ∧
                                            OGMR.Examples.Ex6.runEx6_cancelled.world.cancelledRefund =
                                                30 ∧
                                              (OGMR.Examples.Ex6.runEx6_cancelled.run.ledger
                                                      OGMR.Examples.Ex6.mMana).cancelled =
                                                  30 ∧
                                                OGMR.Examples.Ex6.runEx6_cancelled.held
                                                      OGMR.Examples.Ex6.mMana =
                                                    0 ∧
                                                  OGMR.Examples.Ex6.runEx6_cancelled.world.closeReasons =
                                                    [OGMR.CloseReason.cancelled]
```

</details>

<a id="proof-ex7"></a>
#### Scenario 7: Coincidence Gate and Single-Source Rate Limiting

**Primary Lean 4 Declaration**: `OGMR.Examples.Ex7.ex7_coincidence_summon_verified` (theorem)

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex7.ex7_coincidence_summon_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex7.ex7_coincidence_summon_verified :
  OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonCount = 1 ∧
    OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonEnergy = 90 ∧
      OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonTags = ["spirit", "lifespan"] ∧
        OGMR.Examples.Ex7.runStaggerOutsideWindow.world.summonCount = 0
```

</details>

### 3.5 Additional Referenced Backing Theorems

Lean 4 type signatures for backing theorems and example witness theorems cited in Section 4 that are not primary unit anchors or properties in Sections 3.1–3.4.

<a id="thm-OGMR-ApiContract-api_createRun_preserves_contextInv"></a>
#### `OGMR.ApiContract.api_createRun_preserves_contextInv`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.ApiContract.api_createRun_preserves_contextInv</code>)</summary>

```lean
theorem OGMR.ApiContract.api_createRun_preserves_contextInv :
  ∀ {nM nC nCV : Nat} {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus)
    (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (initLocus : Locus)
    (sourceTag : Nat),
    OGMR.ApiContract.ContextInv ctx →
      OGMR.ApiContract.ContextInv
          (OGMR.ApiContract.ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).fst ∧
        (OGMR.ApiContract.ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).snd =
          ctx.nextRunId
```

</details>

<a id="thm-OGMR-ApiContract-api_outChannelPulse_close_noop"></a>
#### `OGMR.ApiContract.api_outChannelPulse_close_noop`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.ApiContract.api_outChannelPulse_close_noop</code>)</summary>

```lean
theorem OGMR.ApiContract.api_outChannelPulse_close_noop :
  ∀ {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    OGMR.ApiContract.ContextInv ctx →
      (∀ (tok : OGMR.ApiContract.OutScopeToken Locus),
          tok.active = true →
            tok.kind = OGMR.ApiContract.OutScopeKind.outPulse →
              OGMR.ApiContract.outScopeClose tok = Except.ok tok ∧
                (tok.contextId = ctx.contextId →
                  tok.scopeId ∈ ctx.activeScopeIds →
                    OGMR.ApiContract.ctxOutScopeClose ctx tok = Except.ok tok)) ∧
        (∀ (tok : OGMR.ApiContract.OutScopeToken Locus),
            tok.active = true →
              tok.kind = OGMR.ApiContract.OutScopeKind.outStream →
                OGMR.ApiContract.outScopeClose tok =
                    Except.ok
                      { contextId := tok.contextId, active := tok.active,
                        kind := tok.kind, scopeId := tok.scopeId,
                        consumed := tok.consumed, outLocus := tok.outLocus,
                        matchReports := tok.matchReports, shouldClose := true } ∧
                  (tok.contextId = ctx.contextId →
                    tok.scopeId ∈ ctx.activeScopeIds →
                      OGMR.ApiContract.ctxOutScopeClose ctx tok =
                        Except.ok
                          { contextId := tok.contextId, active := tok.active,
                            kind := tok.kind, scopeId := tok.scopeId,
                            consumed := tok.consumed, outLocus := tok.outLocus,
                            matchReports := tok.matchReports, shouldClose := true })) ∧
          ∀ (runId : Nat) (conceptId : Option Nat)
            (onEnter : W → Option (OGMR.ApiContract.OutScopeToken Locus) → W)
            (body : OGMR.ApiContract.CallbackProg W Locus),
            (OGMR.ApiContract.dispatchOutStepFrame ctx runId
                      OGMR.ApiContract.OutScopeKind.outPulse conceptId onEnter
                      body).snd.fst.shouldClose =
              false
```

</details>

<a id="thm-OGMR-ApiContract-api_stepRun_and_cancelRun_terminal_rejected"></a>
#### `OGMR.ApiContract.api_stepRun_and_cancelRun_terminal_rejected`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.ApiContract.api_stepRun_and_cancelRun_terminal_rejected</code>)</summary>

```lean
theorem OGMR.ApiContract.api_stepRun_and_cancelRun_terminal_rejected :
  ∀ {W Locus : Type} [inst : DecidableEq Locus]
    (ctx : OGMR.ApiContract.MultiRunContext W Locus) (runId : Nat) (dTau : Rat)
    (e : OGMR.ApiContract.RunEntry W Locus),
    runId ≠ 0 →
      ¬dTau < 0 →
        ¬runId ∈ ctx.activeCallbackRuns →
          OGMR.ApiContract.ctxFindLiveRun ctx runId = some e →
            e.state.status ≠ OGMR.RunStatus.active →
              OGMR.ApiContract.ctxStepRun ctx runId dTau =
                  Except.error OGMR.ApiStatus.invalidState ∧
                OGMR.ApiContract.ctxCancelRun ctx runId =
                  Except.error OGMR.ApiStatus.invalidState
```

</details>

<a id="thm-OGMR-Examples-Ex1-ex1_continuous_2a1_verified"></a>
#### `OGMR.Examples.Ex1.ex1_continuous_2a1_verified`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex1.ex1_continuous_2a1_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex1.ex1_continuous_2a1_verified :
  have res := OGMR.Examples.Ex1.runContinuous;
  res.run.status = OGMR.RunStatus.active ∧
    res.world.sensorOpens = 1 ∧
      res.world.shockOpens = 1 ∧
        res.world.heatOpens = 1 ∧
          res.world.shockDmg = 28 / 5 ∧
            res.world.heatDmg = 12 / 5 ∧ res.world.unhandledMana = 1
```

</details>

<a id="thm-OGMR-Examples-Ex1-ex1_dt_zero_preserves_continuous_channels"></a>
#### `OGMR.Examples.Ex1.ex1_dt_zero_preserves_continuous_channels`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex1.ex1_dt_zero_preserves_continuous_channels</code>)</summary>

```lean
theorem OGMR.Examples.Ex1.ex1_dt_zero_preserves_continuous_channels :
  OGMR.Examples.Ex1.runThrottled_withZeroTick.world =
      OGMR.Examples.Ex1.runThrottled_1x1.world ∧
    OGMR.Examples.Ex1.runThrottled_withZeroTick.world.sensorOpens = 1 ∧
      OGMR.Examples.Ex1.runThrottled_withZeroTick.world.shockOpens = 1 ∧
        OGMR.Examples.Ex1.runThrottled_withZeroTick.world.heatOpens = 1 ∧
          OGMR.Examples.Ex1.runThrottled_withZeroTick.world.unhandledChIds.length = 2 ∧
            OGMR.Examples.Ex1.runThrottled_withZeroTick.held OGMR.Examples.Ex1.mMana = 6
```

</details>

<a id="thm-OGMR-Examples-Ex1-ex1_throttled_sensor_p1_substep_invariant"></a>
#### `OGMR.Examples.Ex1.ex1_throttled_sensor_p1_substep_invariant`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex1.ex1_throttled_sensor_p1_substep_invariant</code>)</summary>

```lean
theorem OGMR.Examples.Ex1.ex1_throttled_sensor_p1_substep_invariant :
  OGMR.Examples.Ex1.runThrottled_1x1.world = OGMR.Examples.Ex1.runThrottled_2x05.world ∧
    OGMR.Examples.Ex1.runThrottled_2x05.world =
        OGMR.Examples.Ex1.runThrottled_4x025.world ∧
      OGMR.Examples.Ex1.runThrottled_1x1.world.sensorOpens = 1 ∧
        OGMR.Examples.Ex1.runThrottled_1x1.world.shockOpens = 1 ∧
          OGMR.Examples.Ex1.runThrottled_1x1.world.heatOpens = 1 ∧
            OGMR.Examples.Ex1.runThrottled_4x025.world.unhandledChIds.length = 2 ∧
              OGMR.Examples.Ex1.runThrottled_1x1.world.shockDmg = 56 / 25 ∧
                OGMR.Examples.Ex1.runThrottled_1x1.world.heatDmg = 24 / 25 ∧
                  OGMR.Examples.Ex1.runThrottled_1x1.world.unhandledMana = 2 / 5 ∧
                    OGMR.Examples.Ex1.runThrottled_1x1.held OGMR.Examples.Ex1.mMana = 6 ∧
                      OGMR.Examples.Ex1.runThrottled_2x05.held OGMR.Examples.Ex1.mMana =
                          6 ∧
                        OGMR.Examples.Ex1.runThrottled_4x025.held
                            OGMR.Examples.Ex1.mMana =
                          6
```

</details>

<a id="thm-OGMR-Examples-Ex2-ex2_same_concept_pulse_vs_continuous_verified"></a>
#### `OGMR.Examples.Ex2.ex2_same_concept_pulse_vs_continuous_verified`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex2.ex2_same_concept_pulse_vs_continuous_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex2.ex2_same_concept_pulse_vs_continuous_verified :
  OGMR.Examples.Ex2.run2A.world.ballisticKinds = [OGMR.FlowKind.pulse] ∧
    OGMR.Examples.Ex2.run2A.world.wallExplosion = 87 ∧
      OGMR.Examples.Ex2.run2A.world.flameJetDmg = 0 ∧
        OGMR.Examples.Ex2.run2A_direct.run.status = OGMR.RunStatus.finished ∧
          OGMR.Examples.Ex2.run2A_direct.world.ballisticKinds =
              [OGMR.FlowKind.continuous] ∧
            OGMR.Examples.Ex2.run2A_direct.world.flameJetDmg = 100 ∧
              OGMR.Examples.Ex2.run2A_direct.world.propConsumed = 0 ∧
                OGMR.Examples.Ex2.run2A_direct.world.wallExplosion = 0
```

</details>

<a id="thm-OGMR-Examples-Ex2-ex2a_bare_fireball_verified"></a>
#### `OGMR.Examples.Ex2.ex2a_bare_fireball_verified`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex2.ex2a_bare_fireball_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex2.ex2a_bare_fireball_verified :
  have res := OGMR.Examples.Ex2.run2A;
  res.run.status = OGMR.RunStatus.finished ∧
    res.world.ballClosed = 1 ∧
      res.world.lastCloseDist = 30 ∧
        res.world.sparksChIds.length = 1 ∧
          res.world.propConsumed = 9 ∧
            res.world.sparksTrail = 4 ∧
              res.world.wallExplosion = 87 ∧
                res.world.propConsumed + res.world.sparksTrail + res.world.wallExplosion =
                  100
```

</details>

<a id="thm-OGMR-Examples-Ex2-ex2b_maxrange_verified"></a>
#### `OGMR.Examples.Ex2.ex2b_maxrange_verified`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex2.ex2b_maxrange_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex2.ex2b_maxrange_verified :
  have res := OGMR.Examples.Ex2.run2B_maxRange;
  res.run.status = OGMR.RunStatus.finished ∧
    res.world.healAuraOpens = 1 ∧
      res.world.healTotal = 12 ∧
        res.world.propConsumed = 18 ∧
          res.world.selfDetDmg = 70 ∧
            res.world.healTotal + res.world.propConsumed + res.world.selfDetDmg = 100
```

</details>

<a id="thm-OGMR-Examples-Ex2-ex2b_partial_threshold_verified"></a>
#### `OGMR.Examples.Ex2.ex2b_partial_threshold_verified`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex2.ex2b_partial_threshold_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex2.ex2b_partial_threshold_verified :
  have cg :=
    OGMR.lowerGraph OGMR.Examples.Ex2.clex (OGMR.Examples.Ex2.graph2B 50 (1 / 2));
  OGMR.Examples.Ex2.run2B_partial_mid.world.boomCount = 0 ∧
    OGMR.Examples.Ex2.run2B_partial_end.world.boomCount = 1 ∧
      OGMR.Examples.Ex2.run2B_partial_end.world.selfDetDmg = 50 ∧
        OGMR.Examples.Ex2.run2B_partial_end.world.healTotal = 12 ∧
          OGMR.Examples.Ex2.run2B_partial_end.world.propConsumed = 6 ∧
            (OGMR.Examples.Ex2.run2B_partial_end.run.ledger
                    OGMR.Examples.Ex2.mFire).inflow =
                100 ∧
              (OGMR.Examples.Ex2.run2B_partial_end.run.ledger
                      OGMR.Examples.Ex2.mFire).absorbed =
                  68 ∧
                (OGMR.Examples.Ex2.run2B_partial_end.run.ledger
                          OGMR.Examples.Ex2.mFire).absorbed +
                      (OGMR.Examples.Ex2.run2B_partial_end.run.ledger
                          OGMR.Examples.Ex2.mFire).unhandled +
                    OGMR.physicalHeld cg OGMR.Examples.Ex2.run2B_partial_end.run
                      OGMR.Examples.Ex2.mFire =
                  100
```

</details>

<a id="thm-OGMR-Examples-Ex2-ex2c_selfloop_piercing_verified"></a>
#### `OGMR.Examples.Ex2.ex2c_selfloop_piercing_verified`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex2.ex2c_selfloop_piercing_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex2.ex2c_selfloop_piercing_verified :
  have res := OGMR.Examples.Ex2.run2C_selfLoop;
  res.run.status = OGMR.RunStatus.finished ∧
    res.world.ballClosed = 2 ∧
      res.world.healTotal = 8 ∧
        res.world.propConsumed = 12 ∧
          res.world.enemy1Dmg = 36 ∧
            res.world.enemy2Dmg = 44 ∧
              res.world.healTotal + res.world.propConsumed + res.world.enemy1Dmg +
                  res.world.enemy2Dmg =
                100
```

</details>

<a id="thm-OGMR-Examples-Ex4-ex4_intbuf_boundary_empty_refill_zero_thrash"></a>
#### `OGMR.Examples.Ex4.ex4_intbuf_boundary_empty_refill_zero_thrash`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex4.ex4_intbuf_boundary_empty_refill_zero_thrash</code>)</summary>

```lean
theorem OGMR.Examples.Ex4.ex4_intbuf_boundary_empty_refill_zero_thrash :
  OGMR.validateGraph OGMR.Examples.Ex4.clex OGMR.Examples.Ex4.losslessLaserGraph = true ∧
    OGMR.Examples.Ex4.runEx4_boundaryDrainRefill.world.laserOpens = 1 ∧
      OGMR.Examples.Ex4.runEx4_boundaryDrainRefill.world.laserEmitted = 50 ∧
        (OGMR.Examples.Ex4.runEx4_boundaryDrainRefill.run.ledger
                OGMR.Examples.Ex4.mFire).inflow =
            70 ∧
          OGMR.Examples.Ex4.runEx4_boundaryDrainRefill.held OGMR.Examples.Ex4.mFire = 20
```

</details>

<a id="thm-OGMR-Examples-Ex4-ex4_n2_substep_fires_early_and_conserves"></a>
#### `OGMR.Examples.Ex4.ex4_n2_substep_fires_early_and_conserves`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex4.ex4_n2_substep_fires_early_and_conserves</code>)</summary>

```lean
theorem OGMR.Examples.Ex4.ex4_n2_substep_fires_early_and_conserves :
  (0 < OGMR.Examples.Ex4.runEx4_substep_t3.world.laserEmitted ∧
      OGMR.Examples.Ex4.runEx4_substep_t3.world.laserEmitted < 10 ∧
        OGMR.Examples.Ex4.runEx4_fixed_t3.world.laserEmitted = 10 ∧
          (OGMR.Examples.Ex4.runEx4_substep_t3.run.ledger
                OGMR.Examples.Ex4.mFire).inflow =
            45) ∧
    OGMR.LedgerBalanced
      (OGMR.Examples.Ex4.runEx4_substep_t3.run.ledger OGMR.Examples.Ex4.mFire)
      (OGMR.Examples.Ex4.runEx4_substep_t3.held OGMR.Examples.Ex4.mFire)
```

</details>

<a id="thm-OGMR-Examples-Ex7-ex7_single_source_cheat_impossible"></a>
#### `OGMR.Examples.Ex7.ex7_single_source_cheat_impossible`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.Examples.Ex7.ex7_single_source_cheat_impossible</code>)</summary>

```lean
theorem OGMR.Examples.Ex7.ex7_single_source_cheat_impossible :
  (∀ (k : Nat),
      OGMR.Examples.Ex7.pulseIterate (OGMR.defaultDecayModel.eval (1 / 2) 5).fst k < 90) ∧
    OGMR.Examples.Ex7.runSingleSourceSpam.world.summonCount = 0
```

</details>

<a id="thm-OGMR-lexiconBuilderBuild_sound"></a>
#### `OGMR.lexiconBuilderBuild_sound`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.lexiconBuilderBuild_sound</code>)</summary>

```lean
theorem OGMR.lexiconBuilderBuild_sound :
  ∀ (b : OGMR.LexiconBuilderState) (res : OGMR.BuiltLexicon),
    OGMR.lexiconBuilderBuild b = Except.ok res →
      (∀ (i j : Fin res.nM), ↑i < ↑j → res.mIds i < res.mIds j) ∧
        (∀ (m : OGMR.RawMeasureDef),
            m ∈ b.measures →
              ∃ i, res.mIds i = m.id ∧ res.clex.lexicon.measureNames i = m.name) ∧
          (∀ (c : OGMR.RawConceptDef),
              c ∈ b.concepts →
                ∃ j,
                  res.cIds j = c.id ∧
                    (res.clex.lexicon.concepts j).name = c.name ∧
                      List.map res.mIds (res.clex.lexicon.concepts j).allowedMeasures =
                          c.allowedMeasures ∧
                        (res.clex.lexicon.concepts j).params = c.params ∧
                          (res.clex.lexicon.concepts j).valid = true) ∧
            (∀ (e : OGMR.ConvEdge res.nM Rat),
                e ∈ res.clex.lexicon.converts → OGMR.ValidEdge e) ∧
              OGMR.IsValidValuation res.clex.lexicon.converts
                (OGMR.bf res.clex.lexicon.converts res.nM)
```

</details>

<a id="thm-OGMR-lexiconBuilderImport_collision_iff"></a>
#### `OGMR.lexiconBuilderImport_collision_iff`

<details>
<summary>Lean 4 Signature (theorem <code>OGMR.lexiconBuilderImport_collision_iff</code>)</summary>

```lean
theorem OGMR.lexiconBuilderImport_collision_iff :
  ∀ (dst src : OGMR.LexiconBuilderState),
    dst.contextId = src.contextId →
      (OGMR.lexiconBuilderImport dst src = Except.error OGMR.ApiStatus.alreadyExists ↔
        (∃ sm,
            sm ∈ src.measures ∧
              ∃ dm, dm ∈ dst.measures ∧ dm.name = sm.name ∧ dm.id ≠ sm.id) ∨
          ∃ sc,
            sc ∈ src.concepts ∧
              ∃ dc, dc ∈ dst.concepts ∧ dc.name = sc.name ∧ dc.id ≠ sc.id)
```

</details>

### 3.6 Full Public Verified Theorem Index

<details>
<summary>All 651 public verified user theorems across 24 audited modules (grouped by module)</summary>

- **`OGMR.Bindings.AbiSpec`** (4): `OGMR.AbiSpec.CFuncGroup.all_complete`, `OGMR.AbiSpec.abi_all_enums_bijective_with_lean`, `OGMR.AbiSpec.abi_all_struct_layouts_verified`, `OGMR.AbiSpec.abi_tables_lockstep_with_interface_spec`
- **`OGMR.Interface.AdapterSpecialization`** (7): `OGMR.AdapterSpec.adapterSpec_bin64_projection_requires_outNone`, `OGMR.AdapterSpec.adapterSpec_handler_pinning_open_close_pairing`, `OGMR.AdapterSpec.adapterSpec_mergeLoci_locus_dispatch`, `OGMR.AdapterSpec.adapterSpec_strictFlags_and_precedence_monotone`, `OGMR.AdapterSpec.adapterSpec_strictLocusTotal_guarantees_runtime_total`, `OGMR.AdapterSpec.adapterSpec_unclassified_ignores_nonzero_locus_handlers`, `OGMR.AdapterSpec.adapterSpec_unhandledLocus_conservation`
- **`OGMR.Interface.ApiContract`** (20): `OGMR.ApiContract.api_cancelRun_isolates_other_runs`, `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks`, `OGMR.ApiContract.api_createRun_preserves_contextInv`, `OGMR.ApiContract.api_createRun_rejects_zero_entry_graph`, `OGMR.ApiContract.api_cross_context_token_isolation`, `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime`, `OGMR.ApiContract.api_outChannelPulse_close_noop`, `OGMR.ApiContract.api_outNone_has_no_writable_token`, `OGMR.ApiContract.api_perRun_nonReentrancy_guard`, `OGMR.ApiContract.api_releaseRun_preserves_contextInv`, `OGMR.ApiContract.api_runGetState_exact`, `OGMR.ApiContract.api_stepRun_and_cancelRun_terminal_rejected`, `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete`, `OGMR.ApiContract.api_stepRun_isolates_other_runs`, `OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv`, `OGMR.ApiContract.dispatchOutStepFrame_pulse_never_sets_shouldClose`, `OGMR.ApiContract.execCallbackProg_preserves_inv_and_monotone`, `OGMR.ApiContract.r6_retained_context_token`, `OGMR.ApiContract.scoped_callback_firewall_exact`, `OGMR.ApiContract.withCallbackGuard_preserves_inv_and_monotone`
- **`OGMR.Interface.Authoring`** (60): `OGMR.AuthoringOracle.modularity_composition_and_diamond_import_verified`, `OGMR.assemblyTotalNodes_prefix_bound`, `OGMR.assemblyTotalNodes_swap`, `OGMR.assembly_swap_instances_iso`, `OGMR.authoring_builder_and_composition_sound`, `OGMR.builder_lastError_contract_sound`, `OGMR.builders_clear_preserves_inv`, `OGMR.builders_status_matrix_sound`, `OGMR.compileCoreGraphOption_spec`, `OGMR.extension_lowering_soundness`, `OGMR.flattenGraphAssembly_autoIn_iff`, `OGMR.graphAsset_provenance_bidirectional_sound`, `OGMR.graphBuilderAddChannelWithDiag_ok_iff`, `OGMR.graphBuilderAddChannel_inv`, `OGMR.graphBuilderAddInstanceWithDiag_ok_iff`, `OGMR.graphBuilderAddInstance_inv`, `OGMR.graphBuilderAddInstance_sameLexicon_eq`, `OGMR.graphBuilderAddNode_inv`, `OGMR.graphBuilderBuildWithDiag_no_none_on_validationFailed`, `OGMR.graphBuilderBuild_inv`, `OGMR.graphBuilderBuild_sound`, `OGMR.graphBuilderClear_inv`, `OGMR.graphBuilderCreate_inv`, `OGMR.graph_flattening_runtime_equiv`, `OGMR.insertById_pairwise`, `OGMR.insertById_perm`, `OGMR.instListResolveEndpoint_injective`, `OGMR.instListTotalNodes_append`, `OGMR.lexiconBuilderBuildWithDiag_arbitrage`, `OGMR.lexiconBuilderBuildWithDiag_no_none_on_validationFailed`, `OGMR.lexiconBuilderBuildWithDiag_ok_iff`, `OGMR.lexiconBuilderBuild_perm_invariant`, `OGMR.lexiconBuilderBuild_sound`, `OGMR.lexiconBuilderImport_collision_iff`, `OGMR.lexiconBuilderImport_cross_context_err`, `OGMR.lexiconBuilderImport_diamond_idempotent`, `OGMR.lexiconBuilderImport_self_idempotent`, `OGMR.lexiconBuilder_import_and_build_sound`, `OGMR.remapFlowGraph_autoInNodes_eq`, `OGMR.resolveRawConcepts_length`, `OGMR.snapExitWeightsDown_sound`, `OGMR.snapFlowGraphExitWeightsWithDiag_err_spec`, `OGMR.snapFlowGraphExitWeightsWithDiag_ok_iff`, `OGMR.snapFlowGraphExitWeights_autoInNodes_eq`, `OGMR.snapFlowGraphExitWeights_id_of_valid`, `OGMR.snapFlowGraphExitWeights_preserves_shape`, `OGMR.sortById_perm`, `OGMR.sortById_perm_eq`, `OGMR.sortById_sorted`, `OGMR.sorted_distinct_perm_eq`, `OGMR.sorted_distinct_strict_lt`, `OGMR.stageSameLexiconInstance_inv`, `OGMR.swapAdjFin_inv`, `OGMR.validateAuthoringGraph_edges_validInternalBandwidth`, `OGMR.validateAuthoringGraph_nonempty`, `OGMR.validateAuthoringGraph_of_validatePattern`, `OGMR.validateFlowGraphWithDiag_no_none_on_validationFailed`, `OGMR.validateFlowGraphWithDiag_ok_iff`, `OGMR.validateRule4ZeroLatencyCyclesWithDiag_err_spec`, `OGMR.validateRule4ZeroLatencyCyclesWithDiag_ok_iff`
- **`OGMR.Interface.InterfaceSpec`** (3): `OGMR.Interface.Spec.abstractSanitizationFirewall_bijective`, `OGMR.Interface.Spec.abstractScopedMatrix_bijective`, `OGMR.Interface.Spec.abstractStatuses_bijective`
- **`OGMR.Interface.JsonCodec`** (10): `OGMR.JsonCodecOracle.recursive_dag_cycle_depth_and_zero_entry_verified`, `OGMR.graphBuilderAddInstance_embedById_symbol_preserving`, `OGMR.graph_json_roundtrip_complete`, `OGMR.json_bandwidth_lowering_sound`, `OGMR.json_builder_load_atomic_sound`, `OGMR.json_graph_lowering_sound`, `OGMR.lexicon_json_roundtrip_complete`, `OGMR.lowerJsonGraphForAsset_sound`, `OGMR.lowerJsonLexiconAsset_identity_preserving`, `OGMR.stageResolvedInstances_symbol_preserving`
- **`OGMR.Runtime.Adapter`** (6): `OGMR.channelId_allocSeq_valid_and_distinct`, `OGMR.maxWeightLocus_first_tie_break`, `OGMR.maxWeightLocus_mem_and_max`, `OGMR.maxWeightLocus_scale_invariant`, `OGMR.theorem_continuous_adapter_substep_invariance`, `OGMR.theorem_coupled_continuous_system_invariance`
- **`OGMR.Runtime.Engine.GlobalTheorems`** (14): `OGMR.bisectLifCrossing_bounds_and_zero_leak_exact`, `OGMR.engine_cancelRunCore_preserves_lyapunov`, `OGMR.engine_controlVolume_hold_and_close_unseal_exact`, `OGMR.engine_diag_activationLimitHit_iff`, `OGMR.engine_diag_bandwidthClamped_on_open`, `OGMR.engine_diag_outStep_consumed_and_matchGain_exact`, `OGMR.engine_diag_suppliedClamped_on_inStep`, `OGMR.engine_runStepsCore_global_lyapunov_bound`, `OGMR.engine_runStepsCore_preserves_lyapunov`, `OGMR.engine_stepRunCore_finite_bandwidth_compliance`, `OGMR.engine_stepRunCore_preserves_lyapunov`, `OGMR.engine_stepRunCore_preserves_unhandledNonneg`, `OGMR.ledgerConvertHop_preserves_lyapunov`, `OGMR.vrFlushPersistentUnhandled_exact_zero`
- **`OGMR.Runtime.Engine.Homogeneity`** (42): `OGMR.adapterScalePair_self_of_dimensionallySoundUnbound`, `OGMR.bandwidth_scale_eq_inf_iff`, `OGMR.bandwidth_scale_eq_zero_iff`, `OGMR.channelStep_scale`, `OGMR.clampBandwidth_scale`, `OGMR.controlVolume_scale`, `OGMR.coreExitEdges_scale`, `OGMR.coreOutEdges_scale`, `OGMR.corePositiveEdgesOf_scale`, `OGMR.coreReach_scaleCoreGraph`, `OGMR.coreTopoRank_scaleCoreGraph`, `OGMR.engine_cancelRunCore_scale_homogeneous`, `OGMR.engine_createRunCore_scale_homogeneous`, `OGMR.engine_runStepsCore_scale_homogeneous`, `OGMR.engine_stepRunCore_scale_homogeneous`, `OGMR.physicalHeld_scale`, `OGMR.pipeSchedule_scale`, `OGMR.rat_clampNonneg_mul_left`, `OGMR.rat_fclamp_mul_left`, `OGMR.rat_fclamp_zero_mul_left`, `OGMR.rat_fmax_mul_left`, `OGMR.rat_fmin_mul_left`, `OGMR.rat_mul_div_mul_left`, `OGMR.rat_mul_eq_mul_iff_left`, `OGMR.rat_mul_eq_zero_iff`, `OGMR.rat_mul_ge_mul_iff_left`, `OGMR.rat_mul_gt_zero_iff`, `OGMR.rat_mul_le_mul_iff_left`, `OGMR.rat_mul_le_zero_iff`, `OGMR.rat_mul_lt_zero_iff`, `OGMR.rat_mul_pos_iff`, `OGMR.rat_mul_sub`, `OGMR.runInv_scale`, `OGMR.sanitizedControlVolumeStep_scale`, `OGMR.scaleAdapter_pair`, `OGMR.scaleCoreNode_measure`, `OGMR.sliceQtyRemaining_scale`, `OGMR.sliceQty_scale`, `OGMR.sumIntBufs_scale`, `OGMR.sumNodesAcc_scale`, `OGMR.sumOutBufs_scale`, `OGMR.sumTokens_scale`
- **`OGMR.Runtime.Engine.State`** (53): `OGMR.VerifiedRun.ext`, `OGMR.allocateEdges_nonneg`, `OGMR.allocateEdges_sum`, `OGMR.channelIdInv_of_same_ids`, `OGMR.clampBandwidth_nonneg`, `OGMR.clampNonneg_nonneg`, `OGMR.clampNonneg_of_nonneg`, `OGMR.clampNonneg_of_nonpos`, `OGMR.foldl_add_shift`, `OGMR.foldl_ite_add_shift`, `OGMR.foldl_ite_nonneg`, `OGMR.foldl_map_mul_snd`, `OGMR.foldl_snoc_forall`, `OGMR.foldl_snoc_map_id`, `OGMR.foldl_snoc_sumByMeasure`, `OGMR.idsValid_bump`, `OGMR.idsValid_insert_mid`, `OGMR.idsValid_snoc_end`, `OGMR.idsValid_snoc_front`, `OGMR.idsValid_snoc_mid`, `OGMR.ledgerCancel_nonneg`, `OGMR.ledgerConvertHop_nonneg`, `OGMR.ledgerInflow_nonneg`, `OGMR.ledgerUnhandled_nonneg`, `OGMR.ledgerWorldSettle_nonneg`, `OGMR.nodup_drop_prefix`, `OGMR.nodup_insert_mid`, `OGMR.normalizeMatches_bounds`, `OGMR.pade03Den_rat`, `OGMR.pade03PolyP_rat`, `OGMR.physicalHeld_nonneg`, `OGMR.r_add_nonneg`, `OGMR.r_add_sub_cancel`, `OGMR.r_fclamp_bounds`, `OGMR.r_rearr4`, `OGMR.r_settle_lhs`, `OGMR.r_shift_d4`, `OGMR.r_shift_end4`, `OGMR.r_sub_add_cancel`, `OGMR.r_sub_eq_add_neg`, `OGMR.r_sub_nonneg`, `OGMR.sliceQty_bounds`, `OGMR.sumByMeasure_append`, `OGMR.sumByMeasure_cons`, `OGMR.sumByMeasure_map`, `OGMR.sumByMeasure_zero`, `OGMR.sumIntBufs_append`, `OGMR.sumIntBufs_cons`, `OGMR.sumNodesAcc_update`, `OGMR.sumOutBufs_append`, `OGMR.sumOutBufs_cons`, `OGMR.sumTokens_append`, `OGMR.sumTokens_cons`
- **`OGMR.Runtime.Engine.Step`** (28): `OGMR.addToIntBuf_nonneg`, `OGMR.addToIntBuf_sum`, `OGMR.allocateFlow_nonneg`, `OGMR.allocateFlow_sum`, `OGMR.boundPipe_valid`, `OGMR.cancelDrainFold_ledger`, `OGMR.cancelDrainItem_ledger`, `OGMR.cancelRunCore_ledger_eq`, `OGMR.cancelRunCore_physicalHeld_zero`, `OGMR.coalesceHeadTokens_meta`, `OGMR.emitUnhandled_idsValid`, `OGMR.emitUnhandled_preserves_unhandledNonneg`, `OGMR.pipeSchedule_valid`, `OGMR.pipeTokens_sum`, `OGMR.pred_letIn_snd`, `OGMR.refillOutCh_preserves_outLocus`, `OGMR.refillOutCh_sum_nonneg`, `OGMR.routeAllocated_nonneg`, `OGMR.routeAllocated_sum`, `OGMR.routeMatchList_nonneg`, `OGMR.routeMatchList_sum`, `OGMR.sliceQtyRemaining_bounds`, `OGMR.splitActiveOutCh_eq`, `OGMR.stepOneIntBufList_nonneg`, `OGMR.stepOneIntBufList_sum`, `OGMR.vrCoalesceWithHead_pendingTokens`, `OGMR.vrDecaySingleLifNode_pendingTokens`, `OGMR.vrSplitHeadToken_pendingTokens`
- **`OGMR.Runtime.Engine.Theorems`** (41): `OGMR.EngineStageInv.preserves_convertHeadAlong`, `OGMR.EngineStageInv.preserves_resolveCascade`, `OGMR.EngineStageInv.preserves_runStage2Wave`, `OGMR.EngineStageInv.preserves_stepRunBeforeTerm`, `OGMR.SameConv.refl`, `OGMR.SameConv.trans`, `OGMR.SameStatusConv.of_eq`, `OGMR.SameStatusConv.refl`, `OGMR.SameStatusConv.trans`, `OGMR.engine_cancelRun_all_closed`, `OGMR.engine_cancelRun_inv`, `OGMR.engine_cancelRun_zero_residual`, `OGMR.engine_createRunCore_channelIdInv`, `OGMR.engine_createRunCore_zero_callbacks`, `OGMR.engine_createRun_inv`, `OGMR.engine_createRun_zero_callbacks`, `OGMR.engine_dt_zero_no_decay_or_finite_drain`, `OGMR.engine_finished_all_closed`, `OGMR.engine_finished_zero_held`, `OGMR.engine_lifecycle_preserves_channelIdInv`, `OGMR.engine_out_locus_fiber_isolation`, `OGMR.engine_runSteps_preserves_inv`, `OGMR.engine_status_checks_exact`, `OGMR.engine_stepRunCore_finished_exact_conservation`, `OGMR.engine_stepRun_preserves_inv`, `OGMR.engine_terminal_state_rejects_invalid_state`, `OGMR.engine_unhandled_unrefusable_firewall`, `OGMR.engine_zero_step_no_internal_transfer`, `OGMR.mem_map_nodup_unique`, `OGMR.normalizeMatches_eq_self`, `OGMR.normalizeMatches_loci_eq`, `OGMR.normalizeMatches_sum_eq_one_of_gt_one`, `OGMR.pade03Alpha_strictAnti`, `OGMR.pade03Beta_eq_one_sub_alpha_div_x`, `OGMR.pade03Beta_eq_polyP_div_den`, `OGMR.pade03Beta_strictAnti`, `OGMR.pade03_bounds`, `OGMR.pade03_positive_real_bound`, `OGMR.vrCheckTerminationAndFlush_sameConv`, `OGMR.vrEnsureInEntriesOpened_inChannels_forall`, `OGMR.vrRunStage2Wave_zero_edges`
- **`OGMR.Runtime.Engine.TraceTheorems`** (16): `OGMR.engine_autoIn_reopen_zero_callbacks`, `OGMR.engine_blocked_feed_trace`, `OGMR.engine_blocked_pending_trace`, `OGMR.engine_cancelRun_exact_trace`, `OGMR.engine_conversion_terminal_trace`, `OGMR.engine_emitUnhandled_discrete_exact_trace`, `OGMR.engine_flushPersistentUnhandled_firewall_and_trace`, `OGMR.engine_openAutoInStep_exact_trace`, `OGMR.engine_resolvePoolLocus_exact_trace`, `OGMR.engine_router_terminal_trace`, `OGMR.engine_settleOutChAt_exact_trace`, `OGMR.engine_stepInChOne_exact_trace`, `OGMR.engine_unhandled_entry_ledger_exact`, `OGMR.runSteps_of_lowerGraph_eq`, `OGMR.traceAdapter_emitUnhandled_no_conceptStep`, `OGMR.traceAdapter_routeAllocated_no_conceptStep`
- **`OGMR.Runtime.Engine.UniversalLaws`** (24): `OGMR.LedgerMono.refl`, `OGMR.LedgerMono.trans`, `OGMR.engine_accumulate_rejected_clean_zero`, `OGMR.engine_accumulate_totalCleanCharge`, `OGMR.engine_bridge_rejection_history`, `OGMR.engine_clean_firing_progress`, `OGMR.engine_coalesceHeadTokens_exact`, `OGMR.engine_dt_zero_preserves_channels`, `OGMR.engine_final_decay_dust`, `OGMR.engine_fire_totalCleanCharge`, `OGMR.engine_lif_trickle_protection_exact`, `OGMR.engine_mergeRejections_mem_iff`, `OGMR.engine_normalizeMatches_ratio_exact`, `OGMR.engine_quantumEpsilon_cycle_vs_dag`, `OGMR.engine_route_totalCleanCharge`, `OGMR.engine_splitHeadToken_exact`, `OGMR.engine_stage3_keepAlive_and_flush`, `OGMR.engine_stepInChannel_supply_clamped`, `OGMR.engine_stepOneIntBuf_exact_law`, `OGMR.engine_streamKey_reuse_and_matchSlot_isolation`, `OGMR.engine_worldOut_coalesce_dust`, `OGMR.ledger_primitives_monotone`, `OGMR.normalizeMatches_getElem_gain`, `OGMR.normalizeMatches_length`
- **`OGMR.Runtime.Examples`** (31): `OGMR.Examples.Ex1.apsp_fire_to_ice_exact`, `OGMR.Examples.Ex1.ex1_continuous_2a1_verified`, `OGMR.Examples.Ex1.ex1_dt_zero_preserves_continuous_channels`, `OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact`, `OGMR.Examples.Ex1.ex1_throttled_sensor_p1_substep_invariant`, `OGMR.Examples.Ex1.graph_valid`, `OGMR.Examples.Ex1.lex_valid`, `OGMR.Examples.Ex2.ex2_same_concept_pulse_vs_continuous_verified`, `OGMR.Examples.Ex2.ex2a_bare_fireball_verified`, `OGMR.Examples.Ex2.ex2b_maxrange_verified`, `OGMR.Examples.Ex2.ex2b_partial_threshold_verified`, `OGMR.Examples.Ex2.ex2b_piercing_verified`, `OGMR.Examples.Ex2.ex2c_selfloop_piercing_verified`, `OGMR.Examples.Ex2.graphs2_valid`, `OGMR.Examples.Ex3.ex3_all_three_scenarios_verified`, `OGMR.Examples.Ex3.graph_valid`, `OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified`, `OGMR.Examples.Ex4.ex4_intbuf_boundary_empty_refill_zero_thrash`, `OGMR.Examples.Ex4.ex4_n2_substep_fires_early_and_conserves`, `OGMR.Examples.Ex4.graph_valid`, `OGMR.Examples.Ex5.ex5_echo_feedback_verified`, `OGMR.Examples.Ex5.graph_valid`, `OGMR.Examples.Ex6.ex6_reversible_modulation_verified`, `OGMR.Examples.Ex6.graph_valid`, `OGMR.Examples.Ex7.ex7_coincidence_join_verified`, `OGMR.Examples.Ex7.ex7_coincidence_summon_verified`, `OGMR.Examples.Ex7.ex7_single_source_cheat_impossible`, `OGMR.Examples.Ex7.graph_valid`, `OGMR.Examples.Ex7.theorem4_coincidence_anti_spam`, `OGMR.Examples.ExBwCycle.ex_contractive_finite_bw_cycle_verified`, `OGMR.Examples.ExBwCycle.graph_valid`
- **`OGMR.Runtime.Graph`** (49): `OGMR.bwAdd_zero_left_rat`, `OGMR.bwDivPos_one_rat`, `OGMR.bwMin_comm_rat`, `OGMR.bwScalePos_one_rat`, `OGMR.canonicalAutoInNodes_iso_equivariant`, `OGMR.clampParams_spec`, `OGMR.coreDrainCapExact_eq_of_valid`, `OGMR.coreDrainCapExact_fixedPoint_of_valid`, `OGMR.coreDrainCap_stabilizes_of_valid`, `OGMR.coreDrainCap_succ_eq`, `OGMR.coreDrainCap_zero`, `OGMR.coreReach_eq_rule4Reach`, `OGMR.coreReach_of_edge`, `OGMR.coreReach_refl`, `OGMR.coreReach_trans`, `OGMR.coreRouter_splice_cap_exact`, `OGMR.coreSupplyCapExact_fixedPoint_of_active`, `OGMR.coreSupplyCap_succ_eq`, `OGMR.coreSupplyCap_zero`, `OGMR.coreTopoRank_eq_filter`, `OGMR.coreTopoRank_strict_lt_of_interScc_edge`, `OGMR.insertBySig_comm_of_ne`, `OGMR.lexLeRat_antisymm`, `OGMR.lexLeRat_total`, `OGMR.lexLeRat_trans`, `OGMR.lowerGraph_congr`, `OGMR.lowerGraph_lifWorldOut_inCap_infinite`, `OGMR.lowerGraph_parallel_inf_merge`, `OGMR.lowerGraph_preserves_valid`, `OGMR.lowerGraph_topoBandwidth_and_clamped_params`, `OGMR.lowerGraph_wellTyped`, `OGMR.lowerGraph_zero_threshold_is_router`, `OGMR.lowerIntEdges_parallel_inf`, `OGMR.normalizeAuthoringBandwidth_valid`, `OGMR.rule4Reach_iff_walk`, `OGMR.rule4Reach_of_mem`, `OGMR.rule4Reach_trans`, `OGMR.sortBySig_isEmpty`, `OGMR.sortBySig_map_eq`, `OGMR.sortBySig_perm_eq_of_nodup`, `OGMR.topoSig_iso_eq`, `OGMR.validateGraph_eq_validatePattern_and_hasEntry`, `OGMR.validateGraph_zeroLatencyCycles_contractive`, `OGMR.validateGraph_zeroLatencyCycles_contractive_walk`, `OGMR.validatePattern_node_contracts_sound`, `OGMR.validatePattern_rejects_nonpos_bandwidth`, `OGMR.validateRule4ZeroLatencyCycles_sound`, `OGMR.validateRule4_and_walk_bound_of_dag`, `OGMR.zeroWalkLen_append`
- **`OGMR.Runtime.Ledger`** (12): `OGMR.add3_distribute`, `OGMR.add4_append_right`, `OGMR.add4_split_xy`, `OGMR.add5_append_right`, `OGMR.add5_split_xy`, `OGMR.ledgerCancel_balanced`, `OGMR.ledgerConvertHop_balanced`, `OGMR.ledgerInflow_balanced`, `OGMR.ledgerPureMove_balanced`, `OGMR.ledgerUnhandled_balanced`, `OGMR.ledgerWorldSettle_balanced`, `OGMR.zeroLedger_balanced`
- **`OGMR.Runtime.MetaTheorems`** (17): `OGMR.MetaTheorems.allocate_homogeneous`, `OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant`, `OGMR.MetaTheorems.bwAdd_zero_left`, `OGMR.MetaTheorems.bwDivPos_one`, `OGMR.MetaTheorems.bwMin_comm`, `OGMR.MetaTheorems.bwMin_inf_left`, `OGMR.MetaTheorems.bwMin_inf_right`, `OGMR.MetaTheorems.bwScalePos_one`, `OGMR.MetaTheorems.compiledLexicon_self_route`, `OGMR.MetaTheorems.contract_joint_satisfiability_witnesses`, `OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant`, `OGMR.MetaTheorems.parallel_edge_superposition_equiv`, `OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick`, `OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant`, `OGMR.MetaTheorems.stage2_causal_rank_strict_order`, `OGMR.MetaTheorems.stateless_router_splice_topoB_invariant`, `OGMR.MetaTheorems.two_stage_skorokhod_semigroup`
- **`OGMR.Spec.Attr`** (4): `OGMR.Spec.Attr.SpecItemSlot.all_complete`, `OGMR.Spec.Attr.SpecZone.all_complete`, `OGMR.Spec.Attr.TcbGate.all_complete`, `OGMR.Spec.Attr.ZhRegistryKind.all_complete`
- **`OGMR.Theory.Boundary`** (21): `OGMR.channelStep_scale_homogeneous`, `OGMR.channelStep_zero_bandwidth_close`, `OGMR.channelStep_zero_bandwidth_open`, `OGMR.controlVolume_adversarial_safety`, `OGMR.controlVolume_close_unsealing`, `OGMR.controlVolume_conservation`, `OGMR.controlVolume_hold_sealing`, `OGMR.controlVolume_nonneg`, `OGMR.controlVolume_open_discharge_cap`, `OGMR.controlVolume_scale_homogeneous`, `OGMR.normalizeGains_bounds`, `OGMR.normalizeGains_eq_self`, `OGMR.normalizeGains_sum_eq_one_of_gt_one`, `OGMR.theorem1_adversarial_open_safety`, `OGMR.theorem1_adversarial_safety`, `OGMR.theorem1_capacity_continuity_and_lipschitz`, `OGMR.theorem1_conservation`, `OGMR.theorem1_exact_limit_at_large_B`, `OGMR.theorem1_lipschitz_in_B`, `OGMR.theorem1_nonneg`, `OGMR.theorem1_open_bandwidth_cap`
- **`OGMR.Theory.Bridge`** (6): `OGMR.Theory.bridge_collision_close_discretization_bound`, `OGMR.Theory.bridge_lif_exact_semigroup`, `OGMR.Theory.bridge_pade03_local_error_and_damping`, `OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound`, `OGMR.Theory.bridge_skorokhod_refill_then_slice_exact`, `OGMR.Theory.pade03_pure_field_properties`
- **`OGMR.Theory.ContinuousFlow`** (15): `OGMR.Theory.contLifLeak_nonneg`, `OGMR.Theory.contLifState_nonneg`, `OGMR.Theory.contLifState_strictMono_of_lt_steady`, `OGMR.Theory.continuous_global_lyapunov_bound`, `OGMR.Theory.continuous_lexicon_conv_dissipative`, `OGMR.Theory.continuous_lexicon_global_lyapunov_bound`, `OGMR.Theory.continuous_lif_properties`, `OGMR.Theory.continuous_lif_threshold_split`, `OGMR.Theory.continuous_skorokhod_const_inflow_closed_form`, `OGMR.Theory.continuous_skorokhod_infinite_exact`, `OGMR.Theory.continuous_skorokhod_monotone_in_B`, `OGMR.Theory.continuous_skorokhod_unique`, `OGMR.Theory.continuous_skorokhod_unique_and_monotone`, `OGMR.Theory.skorokhod_outflow_le_supply`, `OGMR.Theory.sumFin_add`
- **`OGMR.Theory.Field`** (99): `OGMR.add_le_add`, `OGMR.add_le_add_right`, `OGMR.add_left_cancel`, `OGMR.add_mul`, `OGMR.add_pos_of_nonneg_of_pos`, `OGMR.add_pos_of_pos_of_nonneg`, `OGMR.add_right_cancel`, `OGMR.add_sub_add_left`, `OGMR.add_sub_cancel`, `OGMR.add_zero`, `OGMR.decay_antitone`, `OGMR.decay_le_one`, `OGMR.decay_lt_one`, `OGMR.decay_strictAnti`, `OGMR.div_add_div_same`, `OGMR.div_le_div_of_nonneg_right`, `OGMR.div_le_self_of_ge_one`, `OGMR.div_mul_cancel`, `OGMR.div_mul_comm`, `OGMR.div_nonneg`, `OGMR.div_pos`, `OGMR.div_sub_div_same`, `OGMR.expTaylor3_ge_one`, `OGMR.expTaylor3_ge_one_add`, `OGMR.expTaylor3_gt_one`, `OGMR.expTaylor3_pos`, `OGMR.fclampNonneg_nonneg`, `OGMR.fclamp_bounds`, `OGMR.fclamp_eq_self`, `OGMR.fmax_eq_left`, `OGMR.fmax_eq_right`, `OGMR.fmin_eq_left`, `OGMR.fmin_eq_right`, `OGMR.fmin_le_fmin`, `OGMR.fmin_le_left`, `OGMR.fmin_le_right`, `OGMR.fmin_mul_pos_left`, `OGMR.fmin_sub_fmin_le`, `OGMR.foldl_add_append_fn`, `OGMR.foldl_add_nonneg_fn`, `OGMR.foldl_add_shift_fn`, `OGMR.foldl_preserves`, `OGMR.inv_lt_inv_of_lt`, `OGMR.inv_mul_cancel`, `OGMR.inv_mul_rev`, `OGMR.inv_pos`, `OGMR.le_fmax_left`, `OGMR.le_fmax_right`, `OGMR.le_fmin`, `OGMR.le_of_mul_le_mul_right`, `OGMR.le_of_sub_nonneg`, `OGMR.lt_irrefl`, `OGMR.lt_of_le_of_lt`, `OGMR.lt_of_lt_of_le`, `OGMR.lt_trans`, `OGMR.mul_div_cancel`, `OGMR.mul_div_mul_right`, `OGMR.mul_le_mul_of_nonneg_left`, `OGMR.mul_le_mul_of_nonneg_right`, `OGMR.mul_lt_mul_of_pos_left`, `OGMR.mul_lt_mul_of_pos_right`, `OGMR.mul_neg`, `OGMR.mul_one`, `OGMR.mul_pos`, `OGMR.mul_sub`, `OGMR.mul_zero`, `OGMR.natCast_add`, `OGMR.natCast_mul`, `OGMR.natCast_nonneg`, `OGMR.natCast_succ_pos`, `OGMR.neg_add_cancel`, `OGMR.neg_mul`, `OGMR.neg_mul_neg`, `OGMR.neg_neg`, `OGMR.neg_nonneg_of_nonpos`, `OGMR.neg_zero`, `OGMR.one_sub_le_decay`, `OGMR.rat_div_pos`, `OGMR.rat_fpos_of_lt`, `OGMR.rat_lt_of_fpos`, `OGMR.rat_lt_of_le_ne`, `OGMR.rat_lt_trans`, `OGMR.rat_mul_lt_mul_iff_left`, `OGMR.rat_mul_pos`, `OGMR.sub_add_cancel`, `OGMR.sub_le_sub_left`, `OGMR.sub_le_sub_right`, `OGMR.sub_mul`, `OGMR.sub_nonneg_of_le`, `OGMR.sub_pos_of_lt`, `OGMR.sub_self`, `OGMR.sub_sub_cancel_left`, `OGMR.sub_sub_eq_sub_add`, `OGMR.sub_zero`, `OGMR.sumList_map_mul`, `OGMR.sumList_nonneg`, `OGMR.zero_le_one`, `OGMR.zero_lt_one`, `OGMR.zero_mul`
- **`OGMR.Theory.Lexicon`** (69): `OGMR.CompiledLexicon.route_rateProd_pos`, `OGMR.CompiledLexicon.routes_eq`, `OGMR.ConceptDef.acceptsMeasure_iff`, `OGMR.ConceptDef.acceptsMeasure_of_uniqueMeasure`, `OGMR.ConceptDef.valid_sound`, `OGMR.ParamRange.clamp_contains`, `OGMR.ParamRange.clamp_eq_of_contains`, `OGMR.ParamRange.clamp_idempotent`, `OGMR.allNonEmptyDistinct_sound`, `OGMR.bfFast_eq_bf`, `OGMR.bf_attained_by_walk`, `OGMR.bf_le_edge`, `OGMR.bf_le_prev`, `OGMR.bf_le_walkCost`, `OGMR.bf_pos`, `OGMR.bf_stabilizes`, `OGMR.compileApsp_canonical_optimal_and_invariant`, `OGMR.compileApsp_complete_and_optimal`, `OGMR.compileApsp_perm_invariant`, `OGMR.compileApsp_rateProd_pos`, `OGMR.compileApsp_self_identity`, `OGMR.compileApsp_self_identity.rat_lt_of_lt_le_helper`, `OGMR.compileApsp_sound`, `OGMR.compileApsp_unique`, `OGMR.edgeCost_pos`, `OGMR.edgeGain_mul_edgeCost`, `OGMR.edgeGain_pos`, `OGMR.filter_ne_length_lt`, `OGMR.foldl_min_le_edge`, `OGMR.foldl_min_le_init`, `OGMR.foldl_min_witness`, `OGMR.lexLtNat_append_not_true`, `OGMR.lexLtNat_asymm`, `OGMR.lexLtNat_eq_of_both_false`, `OGMR.lexLtNat_irrefl`, `OGMR.lexLtNat_trans`, `OGMR.one_sub_loss_pos`, `OGMR.pigeonhole_dup`, `OGMR.routeBetter_asymm`, `OGMR.routeBetter_irrefl`, `OGMR.routeBetter_trans`, `OGMR.routeOfWalk_append`, `OGMR.shorten_long_walk`, `OGMR.theorem2_apsp_no_gain_cycle`, `OGMR.theorem2_multihop_lyapunov_monotone`, `OGMR.theorem2_necessity`, `OGMR.theorem2_no_arbitrage_iff`, `OGMR.theorem2_rate_le_retention_le_one`, `OGMR.theorem2_sufficiency`, `OGMR.uniqueNonEmptyParamNames_sound`, `OGMR.validConvEdgeParams_iff`, `OGMR.validateConversions_complete`, `OGMR.validateConversions_iff`, `OGMR.validateConversions_sound`, `OGMR.validateLexicon_sound`, `OGMR.valuation_edge_iff_cost`, `OGMR.valuation_edge_iff_gain`, `OGMR.walkCost_append`, `OGMR.walkCost_pos`, `OGMR.walkEdges_append`, `OGMR.walkEdges_length`, `OGMR.walkGain_le_one_iff_one_le_walkCost`, `OGMR.walkGain_mul_walkCost`, `OGMR.walkGain_pos`, `OGMR.walkLen_append`, `OGMR.walkRateProd_append`, `OGMR.walkRetentionProd_append`, `OGMR.walkVerts_length`, `OGMR.walk_telescoping`

</details>

---

## 4. Table & C11 API Backing Matrix

Theorem and TCB traceability for backed structured tables and all 89 exported C11 functions.

<a id="backing-runtime"></a>
### 4.1 Tier 1 Runtime Tables (Zero TCB)

| Specification Item | Lean 4 Theorems |
|---|---|
| `IN` Supply Channel (conceptless, always `CONTINUOUS`) | `engine_openAutoInStep_exact_trace`, `engine_stepInChOne_exact_trace`, `engine_stepInChannel_supply_clamped` |
| `OUT(concept)` Control-Volume Channel (concept-bearing) | `engine_streamKey_reuse_and_matchSlot_isolation`, `engine_controlVolume_hold_and_close_unseal_exact`, `engine_out_locus_fiber_isolation`, `engine_normalizeMatches_ratio_exact` |
| Terminal `OUT(NONE)` Dissipation Sink (conceptless) | `engine_unhandled_unrefusable_firewall`, `engine_emitUnhandled_discrete_exact_trace`, `engine_flushPersistentUnhandled_firewall_and_trace` |
| Conservative Transport Conduit ($B \in (0, +\infty]$) | `bridge_skorokhod_refill_then_slice_exact`, `bridge_skorokhod_nonconstant_inflow_bound`, `validateGraph_zeroLatencyCycles_contractive`, `engine_stepOneIntBuf_exact_law` |
| Open-System Boundary Inflow Flux $J_{\text{in}}(t)$ | `autoIn_canonical_order_iso_equivariant`, `engine_openAutoInStep_exact_trace`, `engine_stepInChOne_exact_trace`, `engine_stepInChannel_supply_clamped` |
| Control-Volume 3-Exit Boundary Operator ($\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$) | `controlVolume_conservation`, `bridge_collision_close_discretization_bound`, `engine_controlVolume_hold_and_close_unseal_exact`, `engine_stepRunCore_finite_bandwidth_compliance`, `engine_out_locus_fiber_isolation` |
| Open-System Conservation Complement / Slack Flux $\Phi_{\text{diss}}(t)$ | `persistent_unhandled_at_most_one_step_per_tick`, `engine_flushPersistentUnhandled_firewall_and_trace`, `engine_stepRunCore_finished_exact_conservation` |
| Continuous LIF Accumulator ($\text{decay}(\gamma t)$ & first-passage $\tau_0$) | `bridge_pade03_local_error_and_damping`, `bisectLifCrossing_bounds_and_zero_leak_exact`, `engine_lif_trickle_protection_exact`, `engine_final_decay_dust`, `relative_quantumEpsilon_scale_invariant` |
| Simultaneous Continuous Multi-Stage Coupling | `stage2_causal_rank_strict_order`, `two_stage_skorokhod_semigroup`, `engine_diag_activationLimitHit_iff`, `engine_dt_zero_preserves_channels` |

<a id="backing-examples"></a>
### 4.2 Walkthrough Cross-References

| Scenario | Universal Supporting Theorems | Example Witness Theorems |
|---|---|---|
| **Conversion Diamond & Throttled Sensor** | `compileApsp_canonical_optimal_and_invariant`, `theorem1_capacity_continuity_and_lipschitz`, `engine_streamKey_reuse_and_matchSlot_isolation`, `engine_stepRunCore_finite_bandwidth_compliance`, `engine_dt_zero_preserves_channels` | `ex1_inf_equals_bigB_and_exact`, `ex1_continuous_2a1_verified`, `ex1_throttled_sensor_p1_substep_invariant`, `ex1_dt_zero_preserves_continuous_channels` |
| **Ballistic Carrier, Pierce & Pulse/Stream Duality** | `controlVolume_conservation`, `engine_out_locus_fiber_isolation`, `engine_streamKey_reuse_and_matchSlot_isolation` | `ex2b_piercing_verified`, `ex2a_bare_fireball_verified`, `ex2_same_concept_pulse_vs_continuous_verified`, `ex2c_selfloop_piercing_verified`, `ex2b_maxrange_verified`, `ex2b_partial_threshold_verified` |
| **Sealed Control-Volume Escrow** | `controlVolume_hold_sealing`, `engine_controlVolume_hold_and_close_unseal_exact`, `engine_stage3_keepAlive_and_flush` | `ex3_all_three_scenarios_verified` |
| **Charge-and-Beam LIF Laser** | `lowerGraph_topoBandwidth_and_clamped_params`, `bisectLifCrossing_bounds_and_zero_leak_exact`, `engine_stage3_keepAlive_and_flush` | `ex4_charge_laser_keepalive_verified`, `ex4_intbuf_boundary_empty_refill_zero_thrash`, `ex4_n2_substep_fires_early_and_conserves` |
| **Contractive Feedback Echo Loop** | `validateGraph_zeroLatencyCycles_contractive`, `engine_stepOneIntBuf_exact_law`, `engine_stepRunCore_finished_exact_conservation` | `ex5_echo_feedback_verified` |
| **Reversible Upkeep Shield & Rollback** | `engine_cancelRun_exact_trace`, `engine_cancelRun_zero_residual`, `controlVolume_close_unsealing`, `engine_controlVolume_hold_and_close_unseal_exact` | `ex6_reversible_modulation_verified` |
| **Dual-Stream Coincidence Gate** | `continuous_lif_properties`, `bridge_pade03_local_error_and_damping`, `engine_lif_trickle_protection_exact` | `ex7_coincidence_summon_verified`, `ex7_single_source_cheat_impossible` |

<a id="backing-interface"></a>
### 4.3 Tier 2 Interface Tables & Projection Rules

[interface.md](interface.md#11-interface-profiles) §1.1 (Interface Profiles), §3.1–§3.3 (Abstract API Reference, projected onto §4.4 below), and §5.2 (Scalar Input Domains, backed by `INVALID_ARGUMENT` and clamping entries) summarize the abstract surface; all five formally backed Tier 2 tables and projection rules appear below.

| Specification Item | Lean 4 Theorems | Audited Verification |
|---|---|---|
| `Context` | `api_createRun_preserves_contextInv` | `TCB-T2-01` (Host Conformance) |
| `Lexicon` | `validateLexicon_sound`, `compileApsp_canonical_optimal_and_invariant`, `lexicon_json_roundtrip_complete` | `TCB-T2-02` (Host Conformance) |
| `Graph` | `graphBuilderBuild_sound`, `graphAsset_provenance_bidirectional_sound`, `lowerGraph_wellTyped`, `graph_json_roundtrip_complete`, `api_createRun_rejects_zero_entry_graph` | `TCB-T2-02` (Host Conformance), `TCB-T2-03` (Host Conformance) |
| `Adapter` | `api_createRun_and_releaseRun_zero_callbacks`, `api_stepRun_preserves_all_runInv_and_contextInv`, `adapterSpec_strictFlags_and_precedence_monotone`, `adapterSpec_strictLocusTotal_guarantees_runtime_total`, `adapterSpec_handler_pinning_open_close_pairing` | `TCB-T2-02` (Host Conformance) |
| `Execution` | `channelId_allocSeq_valid_and_distinct`, `api_createRun_and_releaseRun_zero_callbacks`, `api_createRun_rejects_zero_entry_graph`, `api_perRun_nonReentrancy_guard`, `adapterSpec_handler_pinning_open_close_pairing` | `TCB-T2-04` (Host Conformance) |
| `OpenScope / InScope / OutScope / LocusSink` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `api_guardedDispatch_reentrancy_and_scope_lifetime` | `TCB-T2-05` (Host Conformance) |
| `LexiconBuilder / GraphBuilder / AdapterBuilder` | `builders_status_matrix_sound`, `builder_lastError_contract_sound`, `snapExitWeightsDown_sound`, `lexiconBuilder_import_and_build_sound`, `graphBuilderBuild_sound`, `graphAsset_provenance_bidirectional_sound`, `json_graph_lowering_sound`, `json_builder_load_atomic_sound` | `TCB-T2-06` (Host Conformance) |
| `OK` | `engine_status_checks_exact` | — |
| `INVALID_ARGUMENT` | `builders_status_matrix_sound`, `api_stepRun_cancelRun_guards_complete`, `scoped_callback_firewall_exact`, `api_cross_context_token_isolation` | `TCB-T2-07` (Host Conformance) |
| `INVALID_STATE` | `scoped_callback_firewall_exact`, `api_stepRun_and_cancelRun_terminal_rejected` | — |
| `VALIDATION_FAILED` | `lexiconBuilder_import_and_build_sound`, `graphBuilderBuild_sound`, `api_createRun_rejects_zero_entry_graph`, `adapterSpec_strictLocusTotal_guarantees_runtime_total`, `snapExitWeightsDown_sound`, `builders_status_matrix_sound`, `json_graph_lowering_sound` | — |
| `ALREADY_EXISTS` | `lexiconBuilderImport_collision_iff`, `lexiconBuilder_import_and_build_sound` | — |
| `REENTRANT_CALL` | `api_perRun_nonReentrancy_guard`, `api_guardedDispatch_reentrancy_and_scope_lifetime` | `TCB-T2-04` (Host Conformance) |
| `NOT_FOUND` | `builders_status_matrix_sound` | — |
| `OUT_OF_MEMORY` | — | `TCB-T2-08` (Host Conformance) |
| `OpenScope.SetBandwidth` | `scoped_callback_firewall_exact`, `engine_diag_bandwidthClamped_on_open` | — |
| `OpenScope.SetOutLocus` | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | — |
| `OpenScope.Close` | `scoped_callback_firewall_exact`, `engine_openAutoInStep_exact_trace` | — |
| `InScope.Supply` | `scoped_callback_firewall_exact`, `engine_stepInChannel_supply_clamped` | — |
| `InScope.SetOutLocus` | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | — |
| `InScope.Close` | `scoped_callback_firewall_exact`, `engine_stepInChOne_exact_trace` | — |
| `OutScope.Consume` | `scoped_callback_firewall_exact`, `controlVolume_conservation` | — |
| `OutScope.AddMatch` | `scoped_callback_firewall_exact` | `TCB-T2-09` (Host Conformance) |
| `OutScope.SetOutLocus` | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | — |
| `OutScope.Close` | `scoped_callback_firewall_exact`, `api_outChannelPulse_close_noop`, `engine_controlVolume_hold_and_close_unseal_exact` | — |
| `LocusSink.Write` | `scoped_callback_firewall_exact`, `api_guardedDispatch_reentrancy_and_scope_lifetime` | — |
| `BANDWIDTH_CLAMPED` | `engine_diag_bandwidthClamped_on_open` | `TCB-T2-10` (Host Conformance) |
| `SUPPLIED_CLAMPED` | `engine_diag_suppliedClamped_on_inStep`, `engine_stepInChannel_supply_clamped` | `TCB-T2-11` (Host Conformance) |
| `CONSUMED_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`, `controlVolume_adversarial_safety` | `TCB-T2-12` (Host Conformance) |
| `MATCH_GAIN_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`, `engine_normalizeMatches_ratio_exact` | — |
| `ACTIVATION_LIMIT_HIT` | `engine_diag_activationLimitHit_iff`, `engine_stage3_keepAlive_and_flush` | — |
| `UNHANDLED_LOCUS` | `adapterSpec_unhandledLocus_conservation`, `adapterSpec_handler_pinning_open_close_pairing`, `adapterSpec_strictLocusTotal_guarantees_runtime_total` | — |
| Faithful Core Semantics and Callback Surface | `channelId_allocSeq_valid_and_distinct`, `api_createRun_and_releaseRun_zero_callbacks`, `api_perRun_nonReentrancy_guard`, `adapterSpec_strictFlags_and_precedence_monotone`, `adapterSpec_strictLocusTotal_guarantees_runtime_total`, `adapterSpec_handler_pinning_open_close_pairing` | — |
| Graph Orthogonality and Locus Isolation | `authoring_builder_and_composition_sound`, `graphAsset_provenance_bidirectional_sound`, `engine_out_locus_fiber_isolation` | `TCB-T2-13` (Host Conformance) |
| Canonical JSON Interchange and Atomic Loading | `json_graph_lowering_sound`, `json_builder_load_atomic_sound`, `lexicon_json_roundtrip_complete`, `graph_json_roundtrip_complete` | `TCB-T2-06` (Host Conformance) |
| Observable Ownership, Borrowing, and Error Boundaries | `extension_lowering_soundness`, `api_guardedDispatch_reentrancy_and_scope_lifetime`, `builder_lastError_contract_sound` | `TCB-T2-03` (Host Conformance), `TCB-T2-05` (Host Conformance) |

<a id="backing-capi"></a>
### 4.4 Tier 3 C11 Clamping Table & Exported Functions

| Specification Item | Lean 4 Theorems | Audited Verification |
|---|---|---|
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | `engine_diag_bandwidthClamped_on_open` | `TCB-T3-14` (Host Conformance) |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | `engine_diag_suppliedClamped_on_inStep`, `engine_stepInChannel_supply_clamped` | `TCB-T3-15` (Host Conformance) |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`, `controlVolume_adversarial_safety` | `TCB-T3-16` (Host Conformance) |
| `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`, `engine_normalizeMatches_ratio_exact` | — |
| `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `engine_diag_activationLimitHit_iff`, `engine_stage3_keepAlive_and_flush` | — |
| `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS` | `adapterSpec_unhandledLocus_conservation`, `adapterSpec_handler_pinning_open_close_pairing`, `adapterSpec_strictLocusTotal_guarantees_runtime_total` | — |

#### Exported C11 Functions (89)

| Function | Lean 4 Theorems | Audited Verification |
|---|---|---|
| `ogmrContextCreate` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance), `TCB-T3-12` (Host Conformance) |
| `ogmrContextAddRef` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrContextRelease` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrLexiconBuilderCreate` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconBuilderImport` | `lexiconBuilder_import_and_build_sound`, `lexiconBuilderImport_collision_iff` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconBuilderAddMeasure` | `validateLexicon_sound`, `lexiconBuilder_import_and_build_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-18` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconBuilderAddConversion` | `builders_status_matrix_sound`, `validConvEdgeParams_iff` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconBuilderAddConcept` | `builders_status_matrix_sound`, `validateLexicon_sound`, `clamp_contains` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-18` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconBuilderLoadJson` | `json_builder_load_atomic_sound`, `lexicon_json_roundtrip_complete`, `builders_clear_preserves_inv`, `lexiconBuilder_import_and_build_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-18` (Host Conformance), `TCB-T3-08` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconBuilderClear` | `builders_clear_preserves_inv` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconBuilderBuild` | `lexiconBuilder_import_and_build_sound`, `builder_lastError_contract_sound`, `theorem2_no_arbitrage_iff`, `compileApsp_canonical_optimal_and_invariant` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconBuilderGetLastError` | `builder_lastError_contract_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconBuilderRelease` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrLexiconAddRef` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrLexiconRelease` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrLexiconFindMeasure` | `validateLexicon_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-18` (Host Conformance), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconFindConcept` | `validateLexicon_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-18` (Host Conformance), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconGetMeasureCount` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance) |
| `ogmrLexiconGetMeasureAt` | `lexiconBuilderBuild_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconGetMeasureInfo` | `lexiconBuilderBuild_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconGetConceptCount` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance) |
| `ogmrLexiconGetConceptAt` | `lexiconBuilderBuild_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconGetConceptInfo` | `lexiconBuilderBuild_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconGetConversionCount` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance) |
| `ogmrLexiconGetConversionAt` | `lexiconBuilderBuild_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconGetConversionRoute` | `compileApsp_canonical_optimal_and_invariant`, `compileApsp_self_identity` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrLexiconDumpJson` | `lexicon_json_roundtrip_complete` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-08` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderCreate` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderAddNode` | `builders_status_matrix_sound`, `builder_lastError_contract_sound`, `validatePattern_node_contracts_sound`, `graphAsset_provenance_bidirectional_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderAddInstance` | `builders_status_matrix_sound`, `builder_lastError_contract_sound`, `graphAsset_provenance_bidirectional_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderGetInstanceNode` | `builders_status_matrix_sound`, `graphAsset_provenance_bidirectional_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderAddChannel` | `builders_status_matrix_sound`, `validatePattern_rejects_nonpos_bandwidth`, `graphAsset_provenance_bidirectional_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderLoadJson` | `json_graph_lowering_sound`, `json_builder_load_atomic_sound`, `graph_json_roundtrip_complete`, `authoring_builder_and_composition_sound`, `builders_status_matrix_sound`, `builder_lastError_contract_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-18` (Host Conformance), `TCB-T3-08` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderClear` | `builders_clear_preserves_inv` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderBuild` | `graphBuilderBuild_sound`, `graphAsset_provenance_bidirectional_sound`, `authoring_builder_and_composition_sound`, `snapExitWeightsDown_sound`, `builder_lastError_contract_sound`, `builders_status_matrix_sound`, `lowerGraph_wellTyped`, `validateGraph_zeroLatencyCycles_contractive` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderGetLastError` | `builder_lastError_contract_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphBuilderRelease` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrGraphAddRef` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrGraphRelease` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrGraphGetNodeCount` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance) |
| `ogmrGraphGetNodeAt` | `graphBuilderBuild_sound`, `graphAsset_provenance_bidirectional_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphGetNodeInfo` | `graphBuilderBuild_sound`, `graphAsset_provenance_bidirectional_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphGetChannelCount` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance) |
| `ogmrGraphGetChannelAt` | `graphBuilderBuild_sound`, `graphAsset_provenance_bidirectional_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphGetInstanceCount` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance) |
| `ogmrGraphGetInstanceAt` | `graphAsset_provenance_bidirectional_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphGetInstanceInfo` | `graphAsset_provenance_bidirectional_sound` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphGetEntryCount` | `graphBuilderBuild_sound`, `lowerGraph_wellTyped` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance) |
| `ogmrGraphGetEntryAt` | `lowerGraph_topoBandwidth_and_clamped_params`, `autoIn_canonical_order_iso_equivariant` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrGraphDumpJson` | `graph_json_roundtrip_complete` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-08` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderCreate` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetInChannelOpen` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetInChannelStep` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetInChannelClose` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetOutChannelOpen` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetOutChannelPulse` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetOutChannelStream` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetOutChannelClose` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetMergeLoci` | `maxWeightLocus_mem_and_max`, `maxWeightLocus_first_tie_break` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetDiagnostic` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetCancelResidual` | `engine_cancelRun_exact_trace`, `engine_cancelRun_zero_residual` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetStrictFlags` | `adapterSpec_strictFlags_and_precedence_monotone` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetUnhandledLocusPolicy` | `adapterSpec_unhandledLocus_conservation` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetClassifyLocus` | `adapterSpec_unclassified_ignores_nonzero_locus_handlers` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetInHandler` | `adapterSpec_strictFlags_and_precedence_monotone`, `adapterSpec_handler_pinning_open_close_pairing` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetOutHandler` | `adapterSpec_strictFlags_and_precedence_monotone`, `adapterSpec_handler_pinning_open_close_pairing` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderSetMergeLociForLocus` | `adapterSpec_mergeLoci_locus_dispatch`, `maxWeightLocus_mem_and_max`, `maxWeightLocus_first_tie_break` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderClear` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterBuilderBuild` | `adapterSpec_strictFlags_and_precedence_monotone` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance), `TCB-T3-19` (Host Conformance) |
| `ogmrAdapterBuilderRelease` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrAdapterAddRef` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrAdapterValidateGraph` | `adapterSpec_strictLocusTotal_guarantees_runtime_total`, `adapterSpec_bin64_projection_requires_outNone`, `adapterSpec_unclassified_ignores_nonzero_locus_handlers` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-07` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrAdapterRelease` | — | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance) |
| `ogmrChannelOpenContextSetBandwidth` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `engine_diag_bandwidthClamped_on_open` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance) |
| `ogmrChannelOpenContextSetOutLocus` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `engine_out_locus_fiber_isolation` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrChannelOpenContextClose` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `engine_openAutoInStep_exact_trace` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance) |
| `ogmrInChannelContextSupply` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `engine_stepInChannel_supply_clamped`, `engine_diag_suppliedClamped_on_inStep` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance) |
| `ogmrInChannelContextSetOutLocus` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `engine_out_locus_fiber_isolation` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrInChannelContextClose` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `engine_stepInChOne_exact_trace` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance) |
| `ogmrOutChannelContextConsume` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `controlVolume_conservation`, `controlVolume_adversarial_safety`, `engine_diag_outStep_consumed_and_matchGain_exact` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance) |
| `ogmrOutChannelContextAddMatch` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `engine_normalizeMatches_ratio_exact`, `engine_diag_outStep_consumed_and_matchGain_exact` | `TCB-T3-13` (Host Conformance), `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrOutChannelContextSetOutLocus` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `engine_out_locus_fiber_isolation`, `api_guardedDispatch_reentrancy_and_scope_lifetime` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrOutChannelContextClose` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `api_outChannelPulse_close_noop`, `controlVolume_close_unsealing`, `engine_controlVolume_hold_and_close_unseal_exact` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance) |
| `ogmrLocusSinkWrite` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `api_guardedDispatch_reentrancy_and_scope_lifetime`, `maxWeightLocus_mem_and_max`, `maxWeightLocus_first_tie_break` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-20` (Host Conformance), `TCB-T3-17` (Host Conformance) |
| `ogmrExecutionCreate` | `api_createRun_and_releaseRun_zero_callbacks`, `api_createRun_rejects_zero_entry_graph`, `adapterSpec_strictLocusTotal_guarantees_runtime_total`, `engine_createRunCore_zero_callbacks`, `channelId_allocSeq_valid_and_distinct` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance) |
| `ogmrExecutionStep` | `engine_stepRun_preserves_inv`, `api_stepRun_preserves_all_runInv_and_contextInv`, `api_perRun_nonReentrancy_guard`, `api_stepRun_cancelRun_guards_complete` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance), `TCB-T3-21` (Host Conformance) |
| `ogmrExecutionCancel` | `engine_cancelRun_exact_trace`, `engine_cancelRun_zero_residual`, `api_perRun_nonReentrancy_guard`, `api_stepRun_cancelRun_guards_complete` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-17` (Host Conformance), `TCB-T3-21` (Host Conformance), `TCB-T3-10` (Host Conformance) |
| `ogmrExecutionGetState` | `api_runGetState_exact` | `TCB-T3-01` (C11 ABI Checks) |
| `ogmrExecutionRelease` | `api_createRun_and_releaseRun_zero_callbacks`, `api_perRun_nonReentrancy_guard` | `TCB-T3-01` (C11 ABI Checks), `TCB-T3-03` (Host Conformance), `TCB-T3-21` (Host Conformance) |

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`).*
