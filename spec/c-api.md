# OGMR C11 Surface API & Binary ABI Specification (v0.9)

> Tier 3 (C11 Binding Projection · Audited ABI/Host TCB) — Authoritative `native/include/ogmr/ogmr.h` Contract and Verified 64-Bit ABI

This document is the authoritative mechanical projection of [interface.md](interface.md) onto the C11 header [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (spec baseline `v0.9`), specifying all 12 opaque handles, 4 value IDs, C11 firewall mappings, 7 fixed-width 4-byte enumerations, 16 verified 64-bit standard-layout structs, and all 36 core exported functions.

See [theory.md](theory.md) for continuous mathematics, [runtime.md](runtime.md) for world-adapter semantics, and [interface.md](interface.md) for language-agnostic interface and isolation proofs.

## Table of Contents

- [Formal Verification Summary](#formal-verification-summary)
- [1. Header Conventions, General ABI Contracts, and Custom Allocator](#1-header-conventions-general-abi-contracts-and-custom-allocator)
- [2. Opaque Handle and Value Identifier Mapping](#2-opaque-handle-and-value-identifier-mapping)
- [3. C11 Scoped Callback Matrix and IEEE-754 Firewall Mapping](#3-c11-scoped-callback-matrix-and-ieee-754-firewall-mapping)
- [4. Authoritative Enumerations (7 `*_FORCE32` 4-Byte Enums)](#4-authoritative-enumerations-7-_force32-4-byte-enums)
- [5. Standard-Layout Structures and Verified 64-Bit Binary ABI (16 Structs)](#5-standard-layout-structures-and-verified-64-bit-binary-abi-16-structs)
- [6. Complete Core Exported Function Reference (36 Functions)](#6-complete-core-exported-function-reference-36-functions)
- [7. Minimal Complete C11 Usage Sketch](#7-minimal-complete-c11-usage-sketch)
- [8. Audited C11 Binding TCB Boundary Inventory](#8-audited-c11-binding-tcb-boundary-inventory)

## Formal Verification Summary

| Verification Dimension | Kernel-Reflected Result |
|---|---|
| Exported C11 Functions | `36` |
| Opaque Handles / Value IDs | `12` / `4` |
| Fixed-Width 4-Byte Enums (`*_FORCE32`) | `7` (`sizeof == 4`) |
| Standard-Layout Structs (64-Bit Model Size/Align/Padding Proved; Field Offsets Checked via C11 _Static_assert) | `16` |
| CompCert-Style Audited TCB Boundary (Tier 0-1 / Tier 2 / Tier 3) | Tier 0-1: `0` (strictly zero TCB) / Tier 2: `13` host boundary obligations / Tier 3: `19` ABI & host boundary obligations |
| Foundational Axioms Used | `propext`, `Classical.choice`, `Quot.sound` |

---

## 1. Header Conventions, General ABI Contracts, and Custom Allocator

- **Version Macros**: `OGMR_VERSION_MAJOR = 0` and `OGMR_VERSION_MINOR = 9` are locked by Gate 3A `_Static_assert` to spec baseline `v0.9`; `OGMR_VERSION_PATCH` is an independent 12-bit (`0..4095`) native implementation patch counter (starting at `0`, emitted from Tier 3 `AbiSpec.nativeVersionPatch` into `ogmr.h`) that advances for bug fixes and optimizations without modifying `formalRev`, Tiers 0–2 proofs, or `spec/*.md`.
- **Linkage & Calling Convention**: Every exported function uses `OGMR_API <ret> OGMR_CALL <name>(...)`.
- **Scalar Sentinels**: `OgmrBool` is a 4-byte `uint32_t` (`OGMR_FALSE = 0`, `OGMR_TRUE = 1`); `OGMR_STRLEN = SIZE_MAX` instructs `OgmrStringView` to measure a NUL-terminated C string via `strlen`.

### 1.1 General ABI Contracts

- **Output-Pointer Entry Clearing**: Every function accepting a non-NULL output handle or ID pointer (`out*`) unconditionally clears it to `NULL` or `0` (`OGMR_*_ID_NONE`) on entry before validating any other arguments.
- **NULL-Safe Release & Order Independence**: All eight `ogmr*Release` functions accept `NULL` as a safe no-op. Compiled immutable assets (`OgmrLexicon`, `OgmrPattern`, `OgmrGraph`) are retained internally by dependent objects and may be released in any order.
- **16-Byte Locus Alignment Guarantee**: Every non-empty `OgmrBytesView.data` passed by Core to an Adapter callback is aligned to at least `max(16, alignof(max_align_t))` bytes (16 bytes on 64-bit platforms; `data == NULL` when `size == 0`), satisfying C11 alignment prerequisites for standard-layout structs (host code remains responsible for effective-type, representation, and lifetime rules).
- **Count-Before-Pointer Spans**: All array spans follow the count-before-pointer convention (`count`, `ptr`), requiring `count == 0 || ptr != NULL`.
- **Concurrency & Thread-Safety Model**: Compiled immutable assets (`OgmrLexicon`, `OgmrPattern`, `OgmrGraph`) may be shared concurrently across threads without locks. Mutable builders, `OgmrContext` ID allocation, and each `OgmrRun` require external synchronization if shared across threads.
- **Compile-Time Exact Validation & Single-Rounding Materialization**: All build-time validation and graph compilation checks (`ogmrLexiconBuilderBuild`, `ogmrPatternBuilderBuild`, `ogmrPatternBuilderBuildGraph`, `ogmrCompositionBuilderBuildGraph`) — including sub-Markovian weight sums, no-arbitrage cycle detection, canonical APSP routes, parallel infinite-edge merging, strict zero-latency cycle contraction, and topology bandwidth solving — execute in exact rational arithmetic over the supplied IEEE-754 inputs, materializing finite positive `topologyBandwidth` values via single round-to-nearest-even clamped to `[DBL_TRUE_MIN, DBL_MAX]`.
- **Runtime IEEE-754 Binary64 ABI Boundary & Strict Non-Creation**: Real-time execution (`ogmrRunStep`) guarantees bounded per-step termination (governed by `maxActivationsPerStep` and finite graph/channel cardinality), unconditional strict measure non-creation (total observed payments never exceed supplied measure across all valid inputs via downward-safe internal debits and callback budgets), zero causal-prefix or published-capacity overpayment, and zero-allocation state commits after callbacks. At the callback boundary, `dTau` projects remaining sub-step time downward for infinite-bandwidth channels (`0.0` at exact tick end) and projects active service duration upward clamped to the step duration for finite-bandwidth channels, capping published `budget` so `budget <= effB * dTau` whenever `dTau > 0.0` while conserving any unserved remainder in the channel buffer (positive sub-`DBL_TRUE_MIN` durations that underflow `dTau` to `0.0` remain bounded by the internal step duration). Extreme unhandled sink overflows above `DBL_MAX` drain via bounded `DBL_MAX` chunks plus residual callbacks (`<= 20` callbacks total per sink per step, saturating above `16 * DBL_MAX`). Internal measure conservation is explicitly separated from IEEE-754 `double` callback payment quantization: (a) full-consumption or single-step payouts with `budget <= DBL_MAX` may round downward by `< 1 ULP` per callback without swallowing overflow; (b) sub-`DBL_TRUE_MIN` boundary amounts round downward at the callback boundary without altering internal routing; and (c) non-dyadic `double` inputs are evaluated at their exact IEEE-754 binary64 values.
- **Runtime Fixed-Width Precision & Analytical LIF Decay**: Real-time execution uses zero-heap fixed-width extended-precision arithmetic without dynamic arbitrary-precision integers. Within the fixed-width representable domain, internal node accumulators, internal pipe queues, and persistent channel buffers conserve representable remainders conservatively without creating measure or discarding positive buffered balances as dust. For positive-leak LIF nodes (`gamma > 0`), native runtimes evaluate analytical exponential decay (`exp(-gamma * dTau)`), whereas the Lean 4 reference evaluator uses a rational Pade `[0/3]` decay model. Consequently, tiny near-threshold firing differences between exponential and rational decay, as well as extreme out-of-domain precision edges (such as extreme-depth cancellation or arbitrarily deep non-dyadic reconvergence), are explicitly documented host-runtime TCB boundaries governed unconditionally by conservative downward non-creation.

### 1.2 Custom Memory Allocator Contract (`OgmrAllocator`)

- When `OgmrContextDesc.allocator` is non-NULL, all three callbacks (`allocate`, `reallocate`, `deallocate`) MUST be non-NULL; otherwise `ogmrContextCreate` returns `OGMR_STATUS_INVALID_ARGUMENT`.
- Core guarantees `alignment` is always a non-zero power of 2; `size` is NOT guaranteed to be a multiple of `alignment`.
- `allocate` and `reallocate` are never called with `size == 0` or `newSize == 0`. `reallocate` receives a non-NULL `ptr` with its original `(oldSize, alignment)` and MUST leave `ptr` untouched if it returns `NULL`. `deallocate` is never called with `NULL`.
- `allocator.userdata` MUST outlive `OgmrContext` and every Lexicon, Pattern, Graph, Builder, and Run derived from it.

---

## 2. Opaque Handle and Value Identifier Mapping

### 2.1 Opaque Pointer Handles (12)

| Handle Type | Category | Role & Lifetime |
|---|---|---|
| `OgmrContext` | Engine & Immutable Assets | Owns allocator configuration, numerical/activation guards, and Context-global Measure/Concept ID allocation. |
| `OgmrLexicon` | Engine & Immutable Assets | Compiled immutable arbitrage-free lexicon with canonical 4-tuple all-pairs conversion routes; thread-safe for concurrent reads. |
| `OgmrPattern` | Engine & Immutable Assets | Compiled immutable reusable subgraph G = (V, E) (zero automatic IN entries permitted); thread-safe for concurrent reads. |
| `OgmrGraph` | Engine & Immutable Assets | Compiled immutable executable Core IR graph with at least one automatic IN entry; thread-safe for concurrent reads. |
| `OgmrLexiconBuilder` | Authoring Builders | Single-owner mutable lexicon builder supporting atomic multi-source diamond import; left intact across Build calls. |
| `OgmrPatternBuilder` | Authoring Builders | Single-owner mutable pattern builder compiling to either an OgmrPattern or directly to an OgmrGraph. |
| `OgmrCompositionBuilder` | Authoring Builders | Single-owner mutable composition builder flattening multi-instance pattern wires into an OgmrGraph. |
| `OgmrRun` | Runtime & Channel | Single-owner mutable execution instance with zero-callback Create/Release and per-Run non-reentrancy. |
| `OgmrChannel` | Runtime & Channel | First-class arena-owned boundary channel handle (NULL = none; zero reference counting; valid until ogmrRunRelease). |
| `OgmrOpenContext` | Scoped Callback Tokens | Stack-frame-scoped non-owning token valid strictly during an active openChannel callback. |
| `OgmrStepContext` | Scoped Callback Tokens | Stack-frame-scoped non-owning token valid strictly during an active stepChannel callback. |
| `OgmrLocusSink` | Scoped Callback Tokens | Stack-frame-scoped non-owning output sink valid strictly during an active mergeLoci callback. |

### 2.2 Value Identifier Types (4)

| Type | Underlying C Type | Role & Lifetime |
|---|---|---|
| `OgmrMeasureId` | `uint32_t` | Context-global monotonic measure identifier (0 = OGMR_MEASURE_ID_NONE). |
| `OgmrConceptId` | `uint32_t` | Context-global monotonic concept identifier (0 = OGMR_CONCEPT_ID_NONE). |
| `OgmrNodeId` | `uint32_t` | 1-based local node identifier within an OgmrPattern (0 = OGMR_NODE_ID_NONE). |
| `OgmrInstanceId` | `uint32_t` | 1-based local instance identifier within an OgmrComposition (0 = OGMR_INSTANCE_ID_NONE). |

---

## 3. C11 Scoped Callback Matrix and IEEE-754 Firewall Mapping

The tables below are mechanically projected from [interface.md](interface.md) §4 onto exact C11 function names and `OgmrDiagnosticCode` enumerators (see [interface.md](interface.md) §4.4 for the formal non-reentrancy and sink firewall theorems).

### 3.1 C11 Scoped Callback Context Validity Matrix

| Function | `IN` Channel | `OUT(concept)` Channel | Terminal `OUT(NONE)` | Out of Scope | Formal Theorem / Gate Backing |
|---|---|---|---|---|---|
| `ogmrOpenContextSetLocus` | Allowed | Allowed | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `api_guardedDispatch_reentrancy_and_scope_lifetime` |
| `ogmrOpenContextClose` | Allowed (closes `BY_WORLD`) | Allowed (skips step → `REST`) | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `engine_out_openShouldClose_exact_trace_and_rest` |
| `ogmrStepContextSetLocus` | Allowed | Allowed | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `api_guardedDispatch_reentrancy_and_scope_lifetime` |
| `ogmrStepContextAddMatch` | `INVALID_STATE` | Allowed (finite gain $\ge 0$) | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; TCB (Gate 4 (Host Conformance Suite)) |
| `ogmrStepContextClose` | Allowed (closes `BY_WORLD`) | Allowed (unseals $q_{\text{after}}$) | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `theorem1_conservation` |
| `ogmrLocusSinkWrite` | N/A (`mergeLoci` only) | N/A (`mergeLoci` only) | N/A (`mergeLoci` only) | `INVALID_STATE` | `scoped_callback_firewall_exact`; `api_guardedDispatch_reentrancy_and_scope_lifetime` |

### 3.2 C11 IEEE-754 Sanitization and Diagnostic Firewall

| External Input Source | Out-of-Range / Invalid Input | Mandatory Core Action | C11 Diagnostic Code | Formal Theorem / Gate Backing |
|---|---|---|---|---|
| `openChannel` effective bandwidth $B_{\text{eff}}$ | `NaN` or $< 0$ | Clamped to $0$ (auto-`IN` closes immediately with `BY_WORLD`) | `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | `engine_diag_bandwidthClamped_on_outOpen`; `engine_openAutoInStep_exact_trace`; TCB (Gate 4 (Host Conformance Suite)) |
| `IN` `stepChannel` supplied amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite / $< 0 \to 0$; $> \text{budget} \to \text{budget}$ | `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | `engine_diag_suppliedClamped_on_inStep`; `engine_diag_suppliedClamped_on_inWake`; `engine_stepInChannel_supply_cap_clamped`; TCB (Gate 4 (Host Conformance Suite)) |
| `OUT(concept)` `stepChannel` consumed amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite / $< 0 \to 0$; $> \text{budget} \to \text{budget}$ | `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`; `theorem1_adversarial_safety`; TCB (Gate 4 (Host Conformance Suite)) |
| Cumulative per-step `AddMatch` gains | $\sum g_k > 1$ within a step | Proportionally normalized to sum to $1$ preserving pairwise ratios | `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`; `engine_normalizeMatches_ratio_exact` |
| Synchronous cascade / wave activations | Reaches `maxActivationsPerStep` with unfinished wave work remaining | Remaining ready tokens and LIF nodes preserved intact for next step | `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `engine_diag_activationLimitHit_iff`; `engine_stage3_keepAlive_and_flush` |

---

## 4. Authoritative Enumerations (7 `*_FORCE32` 4-Byte Enums)

Every enumeration includes a `0x7FFFFFFF` sentinel enumerator forcing a fixed 4-byte (`sizeof == 4`) representation on standard 64-bit LP64/LLP64 C11/C++ targets (statically verified via `_Static_assert(sizeof(...) == 4)`).

### `OgmrStatus`

Uniform C11 status codes across authoring, scoped callback, and runtime APIs.

| Enumerator | Integer Value | Normative Semantics |
|---|---|---|
| `OGMR_STATUS_OK` | `0` | Operation succeeded. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `1` | NULL pointer, empty name, NaN/invalid float, invalid range or arity, B <= 0, negative/non-finite dTau, cross-Context asset, or 0 sentinel ID. |
| `OGMR_STATUS_INVALID_STATE` | `2` | Expired callback context, non-ACTIVE Run, closed channel, or disallowed operation on IN / terminal OUT(NONE) channel. |
| `OGMR_STATUS_VALIDATION_FAILED` | `3` | Lexicon arbitrage cycle, sub-Markov weight sum > 1, unreachable measure conversion, non-contractive infinite-bandwidth cycle, or zero auto-IN entries. |
| `OGMR_STATUS_ALREADY_EXISTS` | `4` | Duplicate measure/concept name within a Lexicon namespace or conflicting Import distinct-ID name collision. |
| `OGMR_STATUS_REENTRANT_CALL` | `5` | Runtime call targeting a Run executing an Adapter callback, or same-thread allocator callback reentry into a mutable builder. |
| `OGMR_STATUS_NOT_FOUND` | `6` | Unknown non-zero measure/concept/node/instance ID. |
| `OGMR_STATUS_OUT_OF_MEMORY` | `7` | Memory allocation failed (allocator returned NULL). |
| `OGMR_STATUS_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrExitKind`

Outgoing edge exit discipline on internal channels and composition wires.

| Enumerator | Integer Value | Normative Semantics |
|---|---|---|
| `OGMR_EXIT_KIND_NONE` | `0` | Outgoing edge from an internal node without a concept (conceptId == 0). |
| `OGMR_EXIT_KIND_FLOW` | `1` | Static pre-split FLOW edge from a world-action node (conceptId != 0). |
| `OGMR_EXIT_KIND_MATCH` | `2` | Objective contact/target coupling MATCH edge from a world-action node. |
| `OGMR_EXIT_KIND_REST` | `3` | Residual complement REST edge from a world-action node. |
| `OGMR_EXIT_KIND_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrStepMode`

Intra-step LIF threshold-crossing timing mode.

| Enumerator | Integer Value | Normative Semantics |
|---|---|---|
| `OGMR_STEP_MODE_FIXED` | `0` | Single-step Refill-Then-Slice execution. The qualified semigroup law requires constant inflow, a stationary consumption fraction and a semigroup world action. |
| `OGMR_STEP_MODE_EXACT_SUBSTEP` | `1` | Splits intra-step LIF threshold crossings at crossing time tau0 and propagates the conservative remaining step time (dTau - tau0) downstream. Zero-leak crossings solve the linear root directly; for positive leak (gamma > 0), native runtimes compute the analytical exponential crossing time whereas the Lean 4 reference evaluator computes a 32-step rational bracket of width dTau / 2^32. Each finite-bandwidth channel receives at most 1 ordinary Stage-2 delivery per step in addition to any Stage-0 wake. |
| `OGMR_STEP_MODE_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrRunState`

Lifecycle state of an OgmrRun (0 = FINISHED for zero-initialized safety).

| Enumerator | Integer Value | Normative Semantics |
|---|---|---|
| `OGMR_RUN_STATE_FINISHED` | `0` | Naturally drained terminal state (also returned for NULL handle). |
| `OGMR_RUN_STATE_ACTIVE` | `1` | Live run accepting ogmrRunStep, ogmrRunCancel, and ogmrChannelWake. |
| `OGMR_RUN_STATE_CANCELLED` | `2` | Explicitly cancelled via ogmrRunCancel. |
| `OGMR_RUN_STATE_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrChannelDirection`

Boundary channel direction relative to the Core flow graph.

| Enumerator | Integer Value | Normative Semantics |
|---|---|---|
| `OGMR_CHANNEL_DIRECTION_IN` | `0` | Auto-opened concept-less World -> Graph supply channel. |
| `OGMR_CHANNEL_DIRECTION_OUT` | `1` | Graph -> World action channel (conceptId != 0) or terminal dissipation sink (conceptId == 0). |
| `OGMR_CHANNEL_DIRECTION_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrCloseReason`

Cause reported in closeChannel for every boundary channel teardown.

| Enumerator | Integer Value | Normative Semantics |
|---|---|---|
| `OGMR_CLOSE_REASON_DEPLETED` | `0` | Natural measure depletion or quiescent Run drain. |
| `OGMR_CLOSE_REASON_BY_WORLD` | `1` | Closed by Adapter (Open/StepContextClose) or IN openChannel returning B_eff == 0. |
| `OGMR_CLOSE_REASON_CANCELLED` | `2` | Host invoked ogmrRunCancel. |
| `OGMR_CLOSE_REASON_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrDiagnosticCode`

Runtime clamping and activation-budget diagnostic codes.

| Enumerator | Integer Value | Normative Semantics |
|---|---|---|
| `OGMR_DIAGNOSTIC_CODE_NONE` | `0` | Sentinel / no diagnostic. |
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | `1` | openChannel returned NaN or < 0.0; clamped to 0.0. |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | `2` | IN stepChannel returned NaN, +-INFINITY, < 0.0, or > budget; clamped. |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | `3` | OUT(concept) stepChannel returned NaN, +-INFINITY, < 0.0, or > budget; clamped. |
| `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` | `4` | Sum of step AddMatch gains exceeded 1.0; normalized proportionally. |
| `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `5` | Reached maxActivationsPerStep with unfinished ready wave work remaining; deferred work preserved for next step. |
| `OGMR_DIAGNOSTIC_CODE_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

---

## 5. Standard-Layout Structures and Verified 64-Bit Binary ABI (16 Structs)

All 16 public structs use C11 standard layout with zero hidden dependencies (natural platform packing required). Every `sizeof`, `alignof`, and padding count is proved in the `OGMR.AbiSpec` 64-bit layout model, and `sizeof`, `alignof`, and per-field `offsetof` are cross-checked against `ogmr.h` via C11 `_Static_assert` on 64-bit LP64/LLP64 targets.

### 5.1 64-Bit Layout Summary

| Structure | `sizeof` (64-bit) | `alignof` | Padding | Purpose |
|---|---|---|---|---|
| `OgmrBytesView` | `16` | `8` | `0` | Non-owning opaque byte slice representing a world Locus x (16-byte aligned when non-empty from Core). |
| `OgmrStringView` | `16` | `8` | `0` | Non-owning UTF-8 byte slice (pass OGMR_STRLEN for NUL-terminated C strings). |
| `OgmrRange` | `16` | `8` | `0` | Closed non-empty real interval [min, max] allowing -INFINITY and +INFINITY unbounded endpoints. |
| `OgmrAllocator` | `32` | `8` | `0` | Optional custom aligned memory allocator (copied by value into OgmrContext). |
| `OgmrContextDesc` | `24` | `8` | `4` | Engine-level numerical and DoS safety configuration (zero-init uses safe defaults). |
| `OgmrConceptDesc` | `32` | `8` | `0` | Lexicon concept descriptor (32 bytes, zero padding). |
| `OgmrNodeDesc` | `40` | `8` | `4` | Surface graph node descriptor (40 bytes). |
| `OgmrChannelDesc` | `32` | `8` | `4` | Pure internal directed measure queue descriptor (32 bytes). |
| `OgmrWireDesc` | `40` | `8` | `4` | Direct inter-pattern wire descriptor in a Composition (40 bytes). |
| `OgmrRunDesc` | `32` | `8` | `4` | Optional per-Run configuration copied by value on ogmrRunCreate (32 bytes). |
| `OgmrChannelOpen` | `64` | `8` | `0` | Pure channel creation payload (64 bytes single cache line, zero padding, zero graph origin IDs). |
| `OgmrChannelStep` | `72` | `8` | `0` | Unified measure transfer payload for all effective bandwidths in [0, +INFINITY] (72 bytes, zero padding). |
| `OgmrChannelClose` | `64` | `8` | `4` | Guaranteed channel teardown payload (64 bytes single cache line). |
| `OgmrLocusMergeEntry` | `24` | `8` | `0` | Weighted locus entry passed to N-ary mergeLoci (24 bytes, zero padding). |
| `OgmrDiagnostic` | `32` | `8` | `4` | Runtime clamping and activation-budget diagnostic payload (32 bytes). |
| `OgmrAdapter` | `48` | `8` | `0` | Pure-callback Adapter VTable copied by value on ogmrRunCreate (48 bytes, zero padding). |

### 5.2 Per-Structure Field & Offset Reference

#### `OgmrBytesView`

Non-owning opaque byte slice representing a world Locus x (16-byte aligned when non-empty from Core). (64-bit binary layout: `sizeof = 16`, `alignof = 8`, Padding = `0`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `data` | `const void*` | `8` | Pointer to bytes (NULL permitted iff size == 0). |
| `+8` | `size` | `size_t` | `8` | Byte length. |

#### `OgmrStringView`

Non-owning UTF-8 byte slice (pass OGMR_STRLEN for NUL-terminated C strings). (64-bit binary layout: `sizeof = 16`, `alignof = 8`, Padding = `0`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `data` | `const char*` | `8` | UTF-8 byte pointer (NULL permitted iff length == 0). |
| `+8` | `length` | `size_t` | `8` | UTF-8 byte count (not codepoints) or OGMR_STRLEN. |

#### `OgmrRange`

Closed non-empty real interval [min, max] allowing -INFINITY and +INFINITY unbounded endpoints. (64-bit binary layout: `sizeof = 16`, `alignof = 8`, Padding = `0`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `min` | `double` | `8` | Lower bound (not NaN, not +INFINITY, min <= max). |
| `+8` | `max` | `double` | `8` | Upper bound (not NaN, not -INFINITY, min <= max). |

#### `OgmrAllocator`

Optional custom aligned memory allocator (copied by value into OgmrContext). (64-bit binary layout: `sizeof = 32`, `alignof = 8`, Padding = `0`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `userdata` | `void*` | `8` | Opaque allocator context (must outlive OgmrContext and all derived objects). |
| `+8` | `allocate` | `OgmrAllocateFn` | `8` | Required aligned allocation callback. |
| `+16` | `reallocate` | `OgmrReallocateFn` | `8` | Required aligned reallocation callback. |
| `+24` | `deallocate` | `OgmrDeallocateFn` | `8` | Required aligned deallocation callback. |

#### `OgmrContextDesc`

Engine-level numerical and DoS safety configuration (zero-init uses safe defaults). (64-bit binary layout: `sizeof = 24`, `alignof = 8`, Padding = `4`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `allocator` | `const OgmrAllocator*` | `8` | Custom allocator or NULL for standard system heap. |
| `+8` | `maxActivationsPerStep` | `uint32_t` | `4` | Synchronous cascade/LIF activation cap per step (0 = default 65536). |
| `+16` | `quantumEpsilon` | `double` | `8` | Dimensionless relative dust ratio (<0/NaN/Inf invalid; 0.0 = default 1e-9). |

#### `OgmrConceptDesc`

Lexicon concept descriptor (32 bytes, zero padding). (64-bit binary layout: `sizeof = 32`, `alignof = 8`, Padding = `0`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | Required non-empty UTF-8 concept name unique within the Concept namespace. |
| `+16` | `measureId` | `OgmrMeasureId` | `4` | Optional bound measure (0 = unbound dimensionless operator; else must exist in builder). |
| `+20` | `paramRangeCount` | `uint32_t` | `4` | Concept parameter arity. |
| `+24` | `paramRanges` | `const OgmrRange*` | `8` | Parameter clamp ranges (count-before-pointer; NULL allowed iff paramRangeCount == 0). |

#### `OgmrNodeDesc`

Surface graph node descriptor (40 bytes). (64-bit binary layout: `sizeof = 40`, `alignof = 8`, Padding = `4`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | 0 = inherit from bound concept (required non-zero if conceptId == 0 or concept is unbound). |
| `+4` | `conceptId` | `OgmrConceptId` | `4` | 0 = internal/auto-IN node; non-zero = auto world-OUT action node. |
| `+8` | `threshold` | `double` | `8` | Finite LIF threshold Theta >= 0.0. |
| `+16` | `leak` | `double` | `8` | Finite LIF leak rate gamma >= 0.0 (permitted > 0 when Theta == 0; ignored on lowering). |
| `+24` | `paramCount` | `uint32_t` | `4` | Must equal 0 if conceptId == 0, else concept.paramRangeCount. |
| `+32` | `params` | `const double*` | `8` | Finite parameter values clamped to concept.paramRanges during compilation. |

#### `OgmrChannelDesc`

Pure internal directed measure queue descriptor (32 bytes). (64-bit binary layout: `sizeof = 32`, `alignof = 8`, Padding = `4`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | 1-based source node ID (must != 0). |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | 1-based target node ID (must != 0). |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | NONE for internal source; FLOW, MATCH, or REST for concept source. |
| `+16` | `weight` | `double` | `8` | Finite sub-Markovian weight in [0.0, 1.0]. |
| `+24` | `bandwidth` | `double` | `8` | Strictly positive channel capacity in (0.0, +INFINITY]. |

#### `OgmrWireDesc`

Direct inter-pattern wire descriptor in a Composition (40 bytes). (64-bit binary layout: `sizeof = 40`, `alignof = 8`, Padding = `4`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `fromInstanceId` | `OgmrInstanceId` | `4` | 1-based source instance ID. |
| `+4` | `fromNodeId` | `OgmrNodeId` | `4` | 1-based source node ID within source Pattern. |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | Validated against source node conceptId. |
| `+12` | `toInstanceId` | `OgmrInstanceId` | `4` | 1-based target instance ID. |
| `+16` | `toNodeId` | `OgmrNodeId` | `4` | 1-based target node ID within target Pattern. |
| `+24` | `weight` | `double` | `8` | Finite sub-Markovian weight in [0.0, 1.0]. |
| `+32` | `bandwidth` | `double` | `8` | Strictly positive wire capacity in (0.0, +INFINITY]. |

#### `OgmrRunDesc`

Optional per-Run configuration copied by value on ogmrRunCreate (32 bytes). (64-bit binary layout: `sizeof = 32`, `alignof = 8`, Padding = `4`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `initialLocus` | `OgmrBytesView` | `16` | Initial locus copied by Core and passed to canonical automatic IN opens. |
| `+16` | `sourceTag` | `uint64_t` | `8` | Opaque host owner/caster tag (0 is valid and uninterpreted by Core). |
| `+24` | `stepMode` | `OgmrStepMode` | `4` | FIXED (0) or EXACT_SUBSTEP (1). |

#### `OgmrChannelOpen`

Pure channel creation payload (64 bytes single cache line, zero padding, zero graph origin IDs). (64-bit binary layout: `sizeof = 64`, `alignof = 8`, Padding = `0`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channel` | `OgmrChannel` | `8` | First-class arena-owned channel handle. |
| `+8` | `direction` | `OgmrChannelDirection` | `4` | IN or OUT. |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | 0 = automatic IN or terminal OUT(NONE) sink. |
| `+20` | `paramCount` | `uint32_t` | `4` | Clamped parameter count (0 for IN and OUT(NONE)). |
| `+24` | `params` | `const double*` | `8` | Immutable clamped parameter array (NULL when paramCount == 0). |
| `+32` | `topologyBandwidth` | `double` | `8` | Core-derived transitive unit-consistent bottleneck in [0.0, +INFINITY] (strictly positive in (0.0, +INFINITY] on all IN entries and reachable OUT nodes; exact 0.0 on dead unfed cyclic router SCCs; non-zero finite bounds outside binary64 range clamp to [DBL_TRUE_MIN, DBL_MAX]; +INFINITY is reserved strictly for unbounded topological capacity). |
| `+40` | `locus` | `OgmrBytesView` | `16` | 16-byte aligned initial context locus. |
| `+56` | `sourceTag` | `uint64_t` | `8` | Run sourceTag. |

#### `OgmrChannelStep`

Unified measure transfer payload for all effective bandwidths in [0, +INFINITY] (72 bytes, zero padding). (64-bit binary layout: `sizeof = 72`, `alignof = 8`, Padding = `0`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channel` | `OgmrChannel` | `8` | First-class arena-owned channel handle. |
| `+8` | `direction` | `OgmrChannelDirection` | `4` | IN or OUT. |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | 0 = IN or terminal OUT(NONE) sink. |
| `+20` | `paramCount` | `uint32_t` | `4` | Clamped parameter count. |
| `+24` | `params` | `const double*` | `8` | Immutable clamped parameter array. |
| `+32` | `dTau` | `double` | `8` | Effective step duration in binary64 (0.0 on Stage-0 wake). For infinite-bandwidth channels, this is the remaining sub-step duration rounded downward (0.0 at exact tick end) so elapsed time never precedes the mathematical event time. For finite-bandwidth channels, this is the active service duration rounded upward and clamped to the step duration so published budget <= effB * dTau whenever dTau > 0.0. |
| `+40` | `budget` | `double` | `8` | Downward-safe maximum measure transferable in this callback (+INFINITY for unlimited IN; 0.0 on Stage-0 wake; finite and capped at DBL_MAX otherwise, never rounded upward). Persistent OUT(NONE) sinks coalesce to at most 1 step per tick within [DBL_TRUE_MIN, DBL_MAX] and carry positive remainders across ticks. Extreme OUT(NONE) overflows above DBL_MAX drain in bounded DBL_MAX chunks plus residual callbacks (<= 20 callbacks total per sink per step, saturating above 16 * DBL_MAX). |
| `+48` | `locus` | `OgmrBytesView` | `16` | 16-byte aligned live context locus. |
| `+64` | `sourceTag` | `uint64_t` | `8` | Run sourceTag. |

#### `OgmrChannelClose`

Guaranteed channel teardown payload (64 bytes single cache line). (64-bit binary layout: `sizeof = 64`, `alignof = 8`, Padding = `4`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channel` | `OgmrChannel` | `8` | First-class channel handle (remains arena-valid until ogmrRunRelease). |
| `+8` | `direction` | `OgmrChannelDirection` | `4` | IN or OUT. |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | 0 = IN or terminal OUT(NONE) sink. |
| `+20` | `reason` | `OgmrCloseReason` | `4` | DEPLETED, BY_WORLD, or CANCELLED. |
| `+24` | `paramCount` | `uint32_t` | `4` | Clamped parameter count. |
| `+32` | `params` | `const double*` | `8` | Immutable clamped parameter array. |
| `+40` | `locus` | `OgmrBytesView` | `16` | 16-byte aligned final context locus. |
| `+56` | `sourceTag` | `uint64_t` | `8` | Run sourceTag. |

#### `OgmrLocusMergeEntry`

Weighted locus entry passed to N-ary mergeLoci (24 bytes, zero padding). (64-bit binary layout: `sizeof = 24`, `alignof = 8`, Padding = `0`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `locus` | `OgmrBytesView` | `16` | 16-byte aligned incoming branch locus. |
| `+16` | `weight` | `double` | `8` | Unnormalized positive scalar measure weight (need not sum to 1). |

#### `OgmrDiagnostic`

Runtime clamping and activation-budget diagnostic payload (32 bytes). (64-bit binary layout: `sizeof = 32`, `alignof = 8`, Padding = `4`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `code` | `OgmrDiagnosticCode` | `4` | Diagnostic code (1..5). |
| `+8` | `channel` | `OgmrChannel` | `8` | Triggering channel handle (NULL for ACTIVATION_LIMIT_HIT). |
| `+16` | `reported` | `double` | `8` | Raw Adapter return value, gain sum, or activation cap. |
| `+24` | `clamped` | `double` | `8` | Sanitized value applied by Core. |

#### `OgmrAdapter`

Pure-callback Adapter VTable copied by value on ogmrRunCreate (48 bytes, zero padding). (64-bit binary layout: `sizeof = 48`, `alignof = 8`, Padding = `0`.)

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `userdata` | `void*` | `8` | Opaque host world pointer (never touched by ogmrRunCreate or ogmrRunRelease). |
| `+8` | `openChannel` | `OgmrOpenChannelFn` | `8` | Required: returns authoritative effective bandwidth B_eff in [0.0, +INFINITY]. |
| `+16` | `stepChannel` | `OgmrStepChannelFn` | `8` | Required: returns finite supplied/consumed amount in [0.0, budget]. |
| `+24` | `closeChannel` | `OgmrCloseChannelFn` | `8` | Required: guaranteed channel teardown (revert reversible world modulations here). |
| `+32` | `mergeLoci` | `OgmrMergeLociFn` | `8` | Optional: N-ary weighted barycenter (NULL = select max-weight locus). |
| `+40` | `onDiagnostic` | `OgmrDiagnosticFn` | `8` | Optional: receives runtime clamping and activation-limit diagnostics. |

---

## 6. Complete Core Exported Function Reference (36 Functions)

Exact C11 prototypes, parameter preconditions, behavioral contracts, `OgmrStatus` matrices, and formal/TCB backing for all 36 core exported functions in `ogmr.h` (read-only reflection/symbol queries and JSON helpers remain deferred non-core profiles).

### Context Management (2)

#### `ogmrContextCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrContextCreate(const OgmrContextDesc* desc, OgmrContext* outContext);
```

Creates a new `OgmrContext` owning allocator configuration, numerical/DoS safety guards, and global Measure/Concept ID allocation.

**Preconditions**

- `outContext` MUST be non-NULL (cleared to `NULL` on entry).
- `desc` may be `NULL` (uses default system heap, `maxActivationsPerStep = 65536`, `quantumEpsilon = 1e-9`).
- If `desc->allocator` is non-NULL, all three allocator callbacks MUST be non-NULL.
- `desc->quantumEpsilon` MUST be finite and `>= 0.0` (`0.0` selects default `1e-9`).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Context created and written to `*outContext`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `outContext == NULL`, incomplete custom allocator, or negative/NaN/infinite `quantumEpsilon`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocator failed to allocate the context. |

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling; Gate 4 (Host Conformance Suite): Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime

#### `ogmrContextRelease`

```c
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);
```

Releases an `OgmrContext` handle. Passing `NULL` is a safe no-op; dependent objects internally retain what they need.

**Preconditions**

- `context` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): NULL-safe release no-ops and order-independent internal refcounting

### Lexicon Authoring & Lifecycle (8)

#### `ogmrLexiconBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(OgmrContext context, OgmrLexiconBuilder* outBuilder);
```

Creates a mutable `OgmrLexiconBuilder` associated with `context`.

**Preconditions**

- `context` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Builder created. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `outBuilder == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrLexiconBuilderImport`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(OgmrLexiconBuilder builder, OgmrLexicon sourceLexicon);
```

Atomically imports all measures, concepts, and conversion edges from `sourceLexicon` into `builder`, preserving Context-unique IDs. Diamond re-imports of the same ID are idempotent; distinct IDs colliding on the same name within a namespace fail atomically without modifying `builder`.

**Preconditions**

- `builder` and `sourceLexicon` MUST be non-NULL and belong to the same `OgmrContext`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | All symbols and conversions merged. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, `sourceLexicon == NULL`, or cross-Context mismatch. |
| `OGMR_STATUS_ALREADY_EXISTS` | Distinct IDs share the same name within the Measure or Concept namespace (`builder` unmodified). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed (`builder` unmodified). |

**Formal Backing / TCB**: Proven: `lexiconBuilder_import_and_build_sound`, `lexiconBuilderImport_collision_iff` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrLexiconBuilderAddMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);
```

Registers a new measure with a non-empty unique UTF-8 name in the Measure namespace and allocates a Context-unique `OgmrMeasureId`.

**Preconditions**

- `builder` and `outMeasureId` MUST be non-NULL (`*outMeasureId` cleared to `0` on entry).
- `name` MUST be non-empty (`data != NULL`, resolved length `> 0`).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Measure registered and ID written to `*outMeasureId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL handle/output or empty/invalid `name`. |
| `OGMR_STATUS_ALREADY_EXISTS` | A measure with exact UTF-8 `name` already exists in `builder`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed or Context measure ID space (`UINT32_MAX`) exhausted. |

**Formal Backing / TCB**: Proven: `validateLexicon_sound`, `lexiconBuilder_import_and_build_sound` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): UTF-8 OgmrStringView length resolution (OGMR_STRLEN) and non-empty check; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrLexiconBuilderAddConversion`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(OgmrLexiconBuilder builder, OgmrMeasureId fromMeasureId, OgmrMeasureId toMeasureId, double rate, double loss);
```

Adds a directed conversion edge `(fromMeasureId -> toMeasureId)` with conversion rate `rate` and fractional waste `loss`. Parallel edges between the same measure pair are permitted; compilation selects the canonical optimal route.

**Preconditions**

- `builder != NULL`, `fromMeasureId != 0`, `toMeasureId != 0`.
- `rate` finite and `> 0.0`; `loss` finite and `0.0 <= loss < 1.0`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Conversion edge added. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, sentinel `0` ID, or out-of-domain `rate` / `loss`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | `fromMeasureId` or `toMeasureId` is not registered in `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `builders_status_matrix_sound`, `validConvEdgeParams_iff` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrLexiconBuilderAddConcept`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(OgmrLexiconBuilder builder, const OgmrConceptDesc* desc, OgmrConceptId* outConceptId);
```

Registers a new concept with a non-empty unique UTF-8 name in the Concept namespace, optional bound measure (`0` = unbound dimensionless operator), and validated parameter ranges (unbounded `-INFINITY`/`+INFINITY` endpoints allowed).

**Preconditions**

- `builder`, `desc`, and `outConceptId` MUST be non-NULL (`*outConceptId` cleared to `0` on entry).
- `desc->name` MUST be non-empty; `desc->paramRangeCount == 0 || desc->paramRanges != NULL`.
- Each `OgmrRange` MUST satisfy `!isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Concept registered and ID written to `*outConceptId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, empty or malformed UTF-8 `name`, NULL `paramRanges` with non-zero count, or invalid `OgmrRange`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `desc->measureId` is not registered in `builder`. |
| `OGMR_STATUS_ALREADY_EXISTS` | A concept with exact UTF-8 `desc->name` already exists in `builder`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed or Context concept ID space (`UINT32_MAX`) exhausted. |

**Formal Backing / TCB**: Proven: `validateLexicon_sound`, `clamp_contains` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): UTF-8 OgmrStringView length resolution (OGMR_STRLEN) and non-empty check; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrLexiconBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(OgmrLexiconBuilder builder, OgmrLexicon* outLexicon);
```

Runs global Bellman-Ford no-arbitrage validation (`prod(rate / (1 - loss)) <= 1` on every cycle) and compiles canonical 4-tuple all-pairs conversion routes into an immutable `OgmrLexicon`. Leaves `builder` intact for further edits.

**Preconditions**

- `builder` and `outLexicon` MUST be non-NULL (`*outLexicon` cleared to `NULL` on entry).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immutable `OgmrLexicon` built and written to `*outLexicon`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outLexicon == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | An arbitrage cycle (`prod(rate / (1 - loss)) > 1`) exists in the conversion graph. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `lexiconBuilder_import_and_build_sound`, `theorem2_no_arbitrage_iff`, `compileApsp_canonical_optimal_and_invariant` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrLexiconBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);
```

Releases a mutable `OgmrLexiconBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): NULL-safe release no-ops and order-independent internal refcounting

#### `ogmrLexiconRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);
```

Releases an immutable `OgmrLexicon` (`NULL`-safe no-op; retained internally by dependent Patterns, Graphs, and Builders).

**Preconditions**

- `lexicon` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): NULL-safe release no-ops and order-independent internal refcounting

### Pattern Authoring & Direct Compilation (7)

#### `ogmrPatternBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderCreate(OgmrLexicon lexicon, OgmrPatternBuilder* outBuilder);
```

Creates a pure `G = (V, E)` `OgmrPatternBuilder` bound to compiled `lexicon`.

**Preconditions**

- `lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Pattern builder created. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` or `outBuilder == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrPatternBuilderAddNode`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(OgmrPatternBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);
```

Adds a surface node to `builder`, enforcing strict measure agreement with any bound concept and exact parameter arity, and writes its 1-based local `OgmrNodeId`.

**Preconditions**

- `builder`, `desc`, and `outNodeId` MUST be non-NULL (`*outNodeId` cleared to `0` on entry).
- `threshold` and `leak` MUST be finite and `>= 0.0`.
- If `conceptId == 0`: `measureId != 0` and `paramCount == 0`. If `conceptId != 0`: `paramCount == concept.paramRangeCount`, and all `params[i]` MUST be finite (negative values are permitted and clamped to the declared `OgmrRange`). If `concept` is measure-bound, `measureId` MUST be `0` (inherit) or equal `concept.measureId`; if `concept` is unbound, `measureId` MUST be a non-zero registered measure ID.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Node added and 1-based ID written to `*outNodeId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, missing measure on internal or unbound-concept node, bound-measure mismatch, wrong `paramCount`, negative/non-finite `threshold` or `leak`, or non-finite concept `params[i]`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `measureId` or `conceptId` not found in the builder's `OgmrLexicon`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `builders_status_matrix_sound`, `validatePattern_node_contracts_sound` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrPatternBuilderAddChannel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddChannel(OgmrPatternBuilder builder, const OgmrChannelDesc* desc);
```

Adds a directed internal measure queue `(fromNodeId -> toNodeId)` with strictly positive bandwidth `B in (0, +INFINITY]` and finite sub-Markovian weight in `[0, 1]`.

**Preconditions**

- `builder` and `desc` MUST be non-NULL; `fromNodeId != 0` and `toNodeId != 0`.
- `exitKind == OGMR_EXIT_KIND_NONE` iff source node has `conceptId == 0`; otherwise `FLOW`, `MATCH`, or `REST`.
- `weight` finite in `[0.0, 1.0]`; `bandwidth > 0.0` (finite or `+INFINITY`, not `NaN`).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Internal channel added. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, sentinel `0` node ID, mismatched `exitKind`, invalid `weight`, or `bandwidth <= 0` / `NaN`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | `fromNodeId` or `toNodeId` does not exist in `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `builders_status_matrix_sound`, `validatePattern_rejects_nonpos_bandwidth` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrPatternBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuild(OgmrPatternBuilder builder, OgmrPattern* outPattern);
```

Validates and compiles a reusable immutable `OgmrPattern` (zero automatic `IN` entries permitted for composable sub-modules). Leaves `builder` intact.

**Preconditions**

- `builder` and `outPattern` MUST be non-NULL (`*outPattern` cleared to `NULL` on entry).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immutable `OgmrPattern` compiled. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outPattern == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | Empty pattern, outgoing weight sum `> 1.0`, unreachable measure conversion, or non-contractive infinite-bandwidth cycle. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `patternBuilderBuild_sound`, `authoring_builder_and_composition_sound` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrPatternBuilderBuildGraph`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuildGraph(OgmrPatternBuilder builder, OgmrGraph* outGraph);
```

Compiles a standalone pattern directly into an executable Core IR `OgmrGraph`: deduces canonical automatic `IN` entries (requiring `>= 1`) and automatic `OUT` nodes, validates weight sums, APSP reachability, and contractive zero-latency cycles, and derives transitive `topologyBandwidth`.

**Preconditions**

- `builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Executable `OgmrGraph` compiled. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outGraph == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | Zero automatic `IN` entries, outgoing weight sum `> 1.0`, unreachable conversion, or non-contractive infinite-bandwidth cycle. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `patternBuilderBuild_sound`, `lowerGraph_wellTyped`, `validateGraph_zeroLatencyCycles_contractive` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrPatternBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder);
```

Releases an `OgmrPatternBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): NULL-safe release no-ops and order-independent internal refcounting

#### `ogmrPatternRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternRelease(OgmrPattern pattern);
```

Releases a compiled `OgmrPattern` (`NULL`-safe no-op; retained internally by dependent Compositions).

**Preconditions**

- `pattern` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): NULL-safe release no-ops and order-independent internal refcounting

### Modular Composition & Graph Lifecycle (6)

#### `ogmrCompositionBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderCreate(OgmrLexicon lexicon, OgmrCompositionBuilder* outBuilder);
```

Creates a modular `OgmrCompositionBuilder` targeting unified compiled `lexicon`.

**Preconditions**

- `lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Composition builder created. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` or `outBuilder == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrCompositionBuilderAddInstance`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddInstance(OgmrCompositionBuilder builder, OgmrPattern pattern, OgmrInstanceId* outInstanceId);
```

Instantiates `pattern` inside `builder` and writes its 1-based local `OgmrInstanceId`. All Measure and Concept IDs referenced by `pattern` MUST belong to the same `OgmrContext` and be present in `builder`'s target `OgmrLexicon`.

**Preconditions**

- `builder`, `pattern`, and `outInstanceId` MUST be non-NULL (`*outInstanceId` cleared to `0` on entry).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Pattern instantiated and ID written to `*outInstanceId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer or cross-Context `pattern`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | A Measure or Concept ID used by `pattern` is absent from `builder`'s target `OgmrLexicon`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `builders_status_matrix_sound` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrCompositionBuilderAddWire`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddWire(OgmrCompositionBuilder builder, const OgmrWireDesc* desc);
```

Adds a direct inter-instance internal channel `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)` with strictly positive bandwidth `B > 0`.

**Preconditions**

- `builder` and `desc` MUST be non-NULL; all four instance/node IDs MUST be non-zero.
- `exitKind`, `weight in [0, 1]`, and `bandwidth > 0` follow the same rules as `ogmrPatternBuilderAddChannel`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Wire added. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, sentinel `0` ID, mismatched `exitKind`, invalid `weight`, or `bandwidth <= 0` / `NaN`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | Unknown instance ID or node ID within the referenced Pattern. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `builders_status_matrix_sound` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrCompositionBuilderBuildGraph`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderBuildGraph(OgmrCompositionBuilder builder, OgmrGraph* outGraph);
```

Flattens all instances and wires losslessly (with zero origin-ID leakage) into a pure Core IR `OgmrGraph`, re-validating combined weight sums, global APSP reachability, automatic `IN` entries (`>= 1`), and contractive zero-latency cycles. Leaves `builder` intact.

**Preconditions**

- `builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry).

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Executable `OgmrGraph` compiled. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outGraph == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | No instances, zero automatic `IN` entries, combined weight sum `> 1.0`, unreachable cross-instance conversion, or non-contractive infinite-bandwidth cycle. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `authoring_builder_and_composition_sound`, `builders_status_matrix_sound` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrCompositionBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrCompositionBuilderRelease(OgmrCompositionBuilder builder);
```

Releases an `OgmrCompositionBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): NULL-safe release no-ops and order-independent internal refcounting

#### `ogmrGraphRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);
```

Releases a compiled `OgmrGraph` (`NULL`-safe no-op; retained internally by active Runs).

**Preconditions**

- `graph` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): NULL-safe release no-ops and order-independent internal refcounting

### Scoped Callback Context Actions (6)

#### `ogmrOpenContextSetLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextSetLocus(OgmrOpenContext context, OgmrBytesView locus);
```

Updates the initial channel locus inside `openChannel` (Core copies bytes immediately; last write wins).

**Preconditions**

- `context` MUST be the live token of an active `openChannel` invocation for an `IN` or `OUT(concept)` channel.
- `locus.size == 0 || locus.data != NULL`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Initial locus updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `locus.size > 0 && locus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `openChannel` scope or on a terminal `OUT(NONE)` sink. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

**Formal Backing / TCB**: Proven: `scoped_callback_firewall_exact`, `api_guardedDispatch_reentrancy_and_scope_lifetime` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Stack-frame C pointer lifetime enforcement for scoped callback contexts; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrOpenContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextClose(OgmrOpenContext context);
```

Immediately closes an `IN` or `OUT(concept)` channel during `openChannel`. Ignores the returned bandwidth, skips `stepChannel` (zero `FLOW`, zero absorption), routes arriving `Q` directly to `REST`, and invokes `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`.

**Preconditions**

- `context` MUST be the live token of an active `openChannel` invocation for an `IN` or `OUT(concept)` channel.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immediate close scheduled. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `openChannel` scope or on an unrefusable terminal `OUT(NONE)` sink. |

**Formal Backing / TCB**: Proven: `scoped_callback_firewall_exact`, `engine_out_openShouldClose_exact_trace_and_rest` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Stack-frame C pointer lifetime enforcement for scoped callback contexts

#### `ogmrStepContextSetLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextSetLocus(OgmrStepContext context, OgmrBytesView locus);
```

Updates the live channel locus `x(tau)` inside `stepChannel` (Core copies bytes immediately; last write wins).

**Preconditions**

- `context` MUST be the live token of an active `stepChannel` invocation for an `IN` or `OUT(concept)` channel.
- `locus.size == 0 || locus.data != NULL`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Live locus updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `locus.size > 0 && locus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `stepChannel` scope or on a terminal `OUT(NONE)` sink. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

**Formal Backing / TCB**: Proven: `scoped_callback_firewall_exact`, `api_guardedDispatch_reentrancy_and_scope_lifetime` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Stack-frame C pointer lifetime enforcement for scoped callback contexts; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrStepContextAddMatch`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextAddMatch(OgmrStepContext context, OgmrBytesView hitLocus, double gain);
```

Appends a dimensionless contact/target coupling share (`gain >= 0`) on an `OUT(concept)` step (callable `0..N` times per step, preserving invocation order). Acts on `r_slice` while open, or `r_slice + q_after` when closing. If cumulative gains exceed `1.0`, Core normalizes them proportionally and emits `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`.

**Preconditions**

- `context` MUST be the live token of an active `stepChannel` invocation for an `OUT(concept)` channel.
- `hitLocus.size == 0 || hitLocus.data != NULL`; `gain` finite and `>= 0.0`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Match entry appended. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`, invalid `hitLocus`, or `gain` is `NaN`, `+-INFINITY`, or `< 0.0`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `stepChannel` scope, on an `IN` channel, or on a terminal `OUT(NONE)` sink. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to append match entry. |

**Formal Backing / TCB**: Proven: `scoped_callback_firewall_exact`, `engine_normalizeMatches_ratio_exact`, `engine_diag_outStep_consumed_and_matchGain_exact` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Stack-frame C pointer lifetime enforcement for scoped callback contexts; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrStepContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextClose(OgmrStepContext context);
```

Requests channel closure at the end of the current `stepChannel` invocation, unsealing buffered measure into `P = r_slice + q_after` on `OUT(concept)` channels and delivering `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`.

**Preconditions**

- `context` MUST be the live token of an active `stepChannel` invocation for an `IN` or `OUT(concept)` channel.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Close scheduled for end of step. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `stepChannel` scope or on an unrefusable terminal `OUT(NONE)` sink. |

**Formal Backing / TCB**: Proven: `scoped_callback_firewall_exact`, `theorem1_conservation` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Stack-frame C pointer lifetime enforcement for scoped callback contexts

#### `ogmrLocusSinkWrite`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);
```

Writes the merged barycenter locus inside `mergeLoci` (Core copies bytes immediately; last write wins). Ignored if `mergeLoci` returns `OGMR_FALSE`; if `mergeLoci` returns `OGMR_TRUE` without calling this function, Core falls back to the maximum-weight entry.

**Preconditions**

- `sink` MUST be the live token of an active `mergeLoci` invocation.
- `locus.size == 0 || locus.data != NULL`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Merged locus written. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `sink == NULL` or `locus.size > 0 && locus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `mergeLoci` scope. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

**Formal Backing / TCB**: Proven: `scoped_callback_firewall_exact`, `maxWeightLocus_mem_and_max`, `maxWeightLocus_first_tie_break` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Stack-frame C pointer lifetime enforcement for scoped callback contexts; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

### Runtime Execution & First-Class Channel Control (7)

#### `ogmrRunCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrRunCreate(OgmrGraph graph, const OgmrAdapter* adapter, const OgmrRunDesc* desc, OgmrRun* outRun);
```

Creates an `ACTIVE` `OgmrRun` by copying `*adapter` and `*desc` by value. NEVER invokes any Adapter callback during creation; automatic `IN` channels open in canonical topological order on the first `ogmrRunStep` call.

**Preconditions**

- `graph`, `adapter`, and `outRun` MUST be non-NULL (`*outRun` cleared to `NULL` on entry).
- `adapter->openChannel`, `adapter->stepChannel`, and `adapter->closeChannel` MUST be non-NULL (`mergeLoci` and `onDiagnostic` are optional).
- `desc` may be `NULL` (empty `initialLocus`, `sourceTag = 0`, `OGMR_STEP_MODE_FIXED`); if non-NULL, `initialLocus` and `stepMode` MUST be valid.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Active Run created and written to `*outRun`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL required pointer, missing required Adapter callback, invalid `initialLocus`, or unknown `stepMode`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

**Formal Backing / TCB**: Proven: `api_createRun_and_releaseRun_zero_callbacks`, `engine_createRunCore_zero_callbacks` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling

#### `ogmrRunStep`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrRunStep(OgmrRun run, double dTau);
```

Advances an `ACTIVE` Run by finite time increment `dTau >= 0.0` (`0.0` performs a pure event/wakeup drain) through deterministic Stages 0..3.

**Preconditions**

- `run != NULL`, `run` is `OGMR_RUN_STATE_ACTIVE`, and `dTau` is finite and `>= 0.0`.
- MUST NOT be called reentrantly from inside an Adapter callback executing on `run`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Step completed cleanly (Run may now be `ACTIVE` or `FINISHED`). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `run == NULL`, or `dTau` is `NaN`, negative, or infinite. |
| `OGMR_STATUS_INVALID_STATE` | `run` has already reached `FINISHED` or `CANCELLED`. |
| `OGMR_STATUS_REENTRANT_CALL` | Invoked from inside an Adapter callback executing on `run`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed during step. Core pre-reserves IN-step token staging before dispatching IN callbacks; if OOM occurs after one or more Adapter callbacks have already executed, committed world callbacks remain intact, the Run stays valid and ACTIVE for inspection, retry, or `ogmrRunCancel`, and a subsequent retry does not roll back already-dispatched world side effects. |

**Formal Backing / TCB**: Proven: `engine_stepRun_preserves_inv`, `api_stepRun_preserves_all_runInv_and_contextInv`, `api_perRun_nonReentrancy_guard`, `api_stepRun_cancelRun_guards_complete` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling; Gate 4 (Host Conformance Suite): Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit

#### `ogmrRunCancel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrRunCancel(OgmrRun run);
```

Explicitly cancels an `ACTIVE` Run: directly delivers `closeChannel(OGMR_CLOSE_REASON_CANCELLED)` to every open `IN`, `OUT(concept)`, and `OUT(NONE)` channel (zero `stepChannel` calls, zero cascades) and transitions to `OGMR_RUN_STATE_CANCELLED`.

**Preconditions**

- `run != NULL` and `run` is `OGMR_RUN_STATE_ACTIVE`.
- MUST NOT be called reentrantly from inside an Adapter callback executing on `run`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | All open channels closed with `CANCELLED` and Run transitioned to `CANCELLED`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `run == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | `run` has already reached `FINISHED` or `CANCELLED`. |
| `OGMR_STATUS_REENTRANT_CALL` | Invoked from inside an Adapter callback executing on `run`. |

**Formal Backing / TCB**: Proven: `engine_cancelRun_exact_trace`, `api_perRun_nonReentrancy_guard`, `api_stepRun_cancelRun_guards_complete` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling; Gate 4 (Host Conformance Suite): Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit

#### `ogmrRunRelease`

```c
OGMR_API void OGMR_CALL ogmrRunRelease(OgmrRun run);
```

Destroys `run` and its entire `OgmrChannel` arena (`NULL`-safe no-op). NEVER invokes any Adapter callbacks; call `ogmrRunCancel` beforehand if open channels require close notifications. Must not be called from inside an Adapter callback executing on `run`; if violated, Core enforces a defensive no-op leaving `run` and its channel arena intact.

**Preconditions**

- `run` may be `NULL`; MUST NOT be called from inside an Adapter callback executing on `run` (if violated, Core enforces a defensive no-op leaving `run` and its channel arena intact).

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Proven: `api_createRun_and_releaseRun_zero_callbacks`, `api_perRun_nonReentrancy_guard` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): NULL-safe release no-ops and order-independent internal refcounting; Gate 4 (Host Conformance Suite): Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit

#### `ogmrRunGetState`

```c
OGMR_API OgmrRunState OGMR_CALL ogmrRunGetState(OgmrRun run);
```

Returns `OGMR_RUN_STATE_FINISHED` (`0`) for `NULL` or naturally drained runs, `OGMR_RUN_STATE_ACTIVE` (`1`), or `OGMR_RUN_STATE_CANCELLED` (`2`).

**Preconditions**

- `run` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Proven: `api_runGetState_exact` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks

#### `ogmrChannelGetRun`

```c
OGMR_API OgmrRun OGMR_CALL ogmrChannelGetRun(OgmrChannel channel);
```

Resolves the owning `OgmrRun` of a first-class `OgmrChannel` handle in `O(1)`. Returns `NULL` iff `channel == NULL`.

**Preconditions**

- `channel` may be `NULL`; non-NULL handles remain valid until their owning `OgmrRun` is passed to `ogmrRunRelease`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

**Formal Backing / TCB**: Proven: `api_channelGetRun_exact` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Raw OgmrChannel arena memory validity until ogmrRunRelease and O(1) owning-Run pointer lookup

#### `ogmrChannelWake`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrChannelWake(OgmrChannel channel);
```

Delivers a payload-free 1-bit Stage-0 wakeup signal to `channel`'s owning `OgmrRun`. On the next `ogmrRunStep`, Stage 0 invokes `stepChannel(dTau = 0.0, budget = 0.0, context)` so all world/locus/close mutations occur strictly inside Core's callback.

**Preconditions**

- `channel != NULL`, its owning `OgmrRun` is `ACTIVE`, and `channel` is an open `IN` or `OUT(concept)` channel.
- MUST NOT be called reentrantly from inside an Adapter callback executing on `channel`'s owning Run.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Channel marked for Stage-0 wakeup on its owning Run. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `channel == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | `channel` is already closed, is a terminal `OUT(NONE)` sink, or its owning Run is not `ACTIVE` (arena-safe until `ogmrRunRelease`). |
| `OGMR_STATUS_REENTRANT_CALL` | Invoked from inside an Adapter callback executing on `channel`'s owning Run. |

**Formal Backing / TCB**: Proven: `api_channelWake_closed_or_unhandled_returns_invalidState`, `api_channelWake_rejects_closed_and_unhandled_concrete`, `api_perRun_nonReentrancy_guard` · Audited TCB: Gate 3A (C11 ABI checks): C11 macro, enum and layout assertions plus typed export and callback signature checks; Gate 4 (Host Conformance Suite): Raw OgmrChannel arena memory validity until ogmrRunRelease and O(1) owning-Run pointer lookup; Gate 4 (Host Conformance Suite): Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit

---

## 7. Minimal Complete C11 Usage Sketch

A minimal self-contained C11 example demonstrating context creation, lexicon registration, two-node graph compilation, a single-pulse step loop, and ordered resource cleanup.

```c
#include <math.h>
#include <ogmr/ogmr.h>

static double on_open(void* ud, const OgmrChannelOpen* info, OgmrOpenContext ctx) {
    (void)ud; (void)ctx;
    return info->topologyBandwidth; /* or any authoritative B_eff in [0.0, +INFINITY] */
}

static double on_step(void* ud, const OgmrChannelStep* info, OgmrStepContext ctx) {
    (void)ud;
    if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
        ogmrStepContextClose(ctx);
        return 100.0; /* supply a 100-unit pulse and close IN */
    }
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
        return 0.0;   /* terminal unhandled dissipation sink (return ignored) */
    }
    return info->budget; /* absorb full slice budget */
}

static void on_close(void* ud, const OgmrChannelClose* info) {
    (void)ud; (void)info; /* revert reversible modulations here */
}

void run_example(void) {
    OgmrContext ctx = NULL;
    OgmrLexiconBuilder lb = NULL;
    OgmrLexicon lex = NULL;
    OgmrPatternBuilder pb = NULL;
    OgmrGraph graph = NULL;
    OgmrRun run = NULL;

    if (ogmrContextCreate(NULL, &ctx) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrLexiconBuilderCreate(ctx, &lb) != OGMR_STATUS_OK) goto cleanup;
    OgmrMeasureId mMana = 0;
    if (ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ "mana", OGMR_STRLEN }, &mMana) != OGMR_STATUS_OK) goto cleanup;

    OgmrConceptDesc cDesc = { { "burn", OGMR_STRLEN }, mMana, 0, NULL };
    OgmrConceptId cBurn = 0;
    if (ogmrLexiconBuilderAddConcept(lb, &cDesc, &cBurn) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrLexiconBuilderBuild(lb, &lex) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrPatternBuilderCreate(lex, &pb) != OGMR_STATUS_OK) goto cleanup;
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    if (ogmrPatternBuilderAddNode(pb, &inDesc, &nIn) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrPatternBuilderAddNode(pb, &burnDesc, &nBurn) != OGMR_STATUS_OK) goto cleanup;

    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, (double)INFINITY };
    if (ogmrPatternBuilderAddChannel(pb, &edge) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrPatternBuilderBuildGraph(pb, &graph) != OGMR_STATUS_OK) goto cleanup;

    OgmrAdapter adapter = { NULL, on_open, on_step, on_close, NULL, NULL };
    if (ogmrRunCreate(graph, &adapter, NULL, &run) != OGMR_STATUS_OK) goto cleanup;
    while (ogmrRunGetState(run) == OGMR_RUN_STATE_ACTIVE) {
        if (ogmrRunStep(run, 1.0 / 60.0) != OGMR_STATUS_OK) {
            break; /* stop cleanly on OOM or error instead of spinning */
        }
    }

cleanup:
    ogmrRunRelease(run);
    ogmrGraphRelease(graph);
    ogmrPatternBuilderRelease(pb);
    ogmrLexiconRelease(lex);
    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
}
```

---

## 8. Audited C11 Binding TCB Boundary Inventory

> **Strict Zero-TCB Invariant in Tiers 0 & 1**: Tiers 0 and 1 contain zero explicit TCB obligations. The kernel checks the formal propositions of `@[ogmr_prop]` theorems under their stated hypotheses. The audit verifies references, tier provenance and axiom dependencies. It does not prove that every sentence or table covers all runtime behavior. Only the language-agnostic host interface (Tier 2) and concrete binding ABI (Tier 3) introduce the explicitly audited host/ABI obligations listed below.

| Affected Object / API | Host / ABI Boundary Obligation | Verification Gate |
|---|---|---|
| `ABI.header.versionMacros`, `ABI.header.linkageAndCallConv`, `ABI.header.scalarSentinels`, ... (39 total) | C11 macro, enum and layout assertions plus typed export and callback signature checks | Gate 3A (C11 ABI checks) |
| `ABI.outputClearing` | Output-pointer clearing to NULL / 0 on function entry | Gate 4 (Host Conformance Suite) |
| `ABI.nullSafeRelease`, `ogmrContextRelease`, `ogmrLexiconBuilderRelease`, ... (9 total) | NULL-safe release no-ops and order-independent internal refcounting | Gate 4 (Host Conformance Suite) |
| `ABI.locusAlignment` | Alignment >= max(16, alignof(max_align_t)) bytes for non-empty OgmrBytesView locus slices | Gate 4 (Host Conformance Suite) |
| `ABI.countBeforePtr` | Count-before-pointer span validation (count == 0 \|\| ptr != NULL) | Gate 4 (Host Conformance Suite) |
| `ABI.concurrency` | Host memory allocator & thread-safe immutable handle sharing | Gate 4 (Host Conformance Suite) |
| `ABI.compileTimeExactness` | Exact rational build-time validation, APSP, topology bandwidth solver, and single-rounding binary64 materialization | Gate 4 (Host Conformance Suite) |
| `ABI.runtimeBinary64Boundary` | Runtime binary64 ABI boundary: bounded termination, unconditional strict non-creation, causal-prefix and published-capacity safe dTau/budget projection, zero-allocation post-callback commit, <=20-callback overflow saturation, and <1 ULP callback payment quantization | Gate 4 (Host Conformance Suite) |
| `ABI.runtimePrecisionAndDecay` | Fixed-width zero-heap runtime arithmetic, conservative remainder conservation, analytical exponential LIF decay vs rational Pade [0/3] reference, and out-of-domain conservative non-creation | Gate 4 (Host Conformance Suite) |
| `OgmrAllocator.allThreeRequired`, `OgmrAllocator.powerOfTwoAlign`, `OgmrAllocator.nonZeroAndFailure`, ... (5 total) | Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime | Gate 4 (Host Conformance Suite) |
| `ogmrStepContextAddMatch` | IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT` | Gate 4 (Host Conformance Suite) |
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | IEEE-754 `NaN` bandwidth sanitized to `0` | Gate 4 (Host Conformance Suite) |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` supply sanitized to `0` | Gate 4 (Host Conformance Suite) |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` consumption sanitized to `0` | Gate 4 (Host Conformance Suite) |
| `ogmrContextCreate`, `ogmrLexiconBuilderCreate`, `ogmrLexiconBuilderImport`, ... (23 total) | Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling | Gate 4 (Host Conformance Suite) |
| `ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConcept` | UTF-8 OgmrStringView length resolution (OGMR_STRLEN) and non-empty check | Gate 4 (Host Conformance Suite) |
| `ogmrOpenContextSetLocus`, `ogmrOpenContextClose`, `ogmrStepContextSetLocus`, ... (6 total) | Stack-frame C pointer lifetime enforcement for scoped callback contexts | Gate 4 (Host Conformance Suite) |
| `ogmrRunStep`, `ogmrRunCancel`, `ogmrRunRelease`, `ogmrChannelWake` | Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit | Gate 4 (Host Conformance Suite) |
| `ogmrChannelGetRun`, `ogmrChannelWake` | Raw OgmrChannel arena memory validity until ogmrRunRelease and O(1) owning-Run pointer lookup | Gate 4 (Host Conformance Suite) |

---

*Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v0.9.0`).*
