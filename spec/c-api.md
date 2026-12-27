# OGMR C11 API and Binary ABI Reference (v1.0)

> Tier 3 — `native/include/ogmr/ogmr.h` Reference and 64-Bit Standard-Layout ABI

This document specifies [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (spec baseline `v1.0`): 14 opaque handles, 5 value IDs, 8 4-byte enums, 29 64-bit standard-layout structs, and 84 exported functions.

See [theory.md](theory.md) for continuous theory, [runtime.md](runtime.md) for runtime semantics, [interface.md](interface.md) for the abstract interface, and [verification.md](verification.md) for ABI proofs and TCB obligations.

## Table of Contents

- [1. Header Conventions, General Contracts, and Custom Allocator](#1-header-conventions-general-contracts-and-custom-allocator)
- [2. Opaque Handles and Value Identifiers](#2-opaque-handles-and-value-identifiers)
- [3. C11 Callback Permissions and Input Clamping](#3-c11-callback-permissions-and-input-clamping)
- [4. Enumerations (8 `*_FORCE32` 4-Byte Enums)](#4-enumerations-8-_force32-4-byte-enums)
- [5. Standard-Layout Structs and 64-Bit ABI (29 Structs)](#5-standard-layout-structs-and-64-bit-abi-29-structs)
- [6. Exported C11 Functions (84 Functions)](#6-exported-c11-functions-84-functions)
- [7. Minimal C11 Usage Example](#7-minimal-c11-usage-example)
- [8. Formal Verification and ABI TCB](#8-formal-verification-and-abi-tcb)

---

## 1. Header Conventions, General Contracts, and Custom Allocator

- **Version Macros**: `OGMR_VERSION_MAJOR = 1` and `OGMR_VERSION_MINOR = 0` are locked by C11 `_Static_assert` to spec baseline `v1.0`. `OGMR_VERSION_PATCH` is an independent 12-bit (`0..4095`) native patch counter starting at `0` (emitted from Tier 3 `AbiSpec.nativeVersionPatch` into `ogmr.h`). It advances for bug fixes and optimizations without modifying `formalRev`, Tiers 0-2 proofs, or `spec/*.md`.
- **Linkage & Calling Convention**: Every exported function uses `OGMR_API <ret> OGMR_CALL <name>(...)`.
- **Scalar Sentinels**: `OgmrBool` is a 4-byte `uint32_t` (`OGMR_FALSE = 0`, `OGMR_TRUE = 1`); `OGMR_STRLEN = SIZE_MAX` instructs `OgmrStringView` to measure a NUL-terminated C string via `strlen`; all five value ID types use `0` (`OGMR_*_ID_NONE`) as their absence sentinel (`OgmrChannelId` is 64-bit `uint64_t`).

### 1.1 General ABI Contracts

- **Output-Pointer Entry Clearing**: Every function accepting a non-NULL output handle, value ID, or output struct pointer (`out*`, including `*Info`, `OgmrConversionRoute`, and `OgmrJsonError`) clears or zero-initializes it on entry (`NULL`, `0` / `OGMR_*_ID_NONE`, or all-zero fields) before validating other arguments.
- **NULL-Safe AddRef/Release & Order Independence**: All `ogmr*AddRef` and `ogmr*Release` functions accept `NULL` as a safe no-op. Shared immutable handles (`OgmrContext`, `OgmrLexicon`, `OgmrPattern`, `OgmrGraph`, `OgmrAdapter`) use internal atomic reference counting, are retained internally by dependent objects, and may be released in any order.
- **16-Byte Locus Alignment**: Every non-empty `OgmrBytesView.data` passed by Core to an Adapter callback is aligned to at least `max(16, alignof(max_align_t))` bytes (16 bytes on 64-bit platforms; `data == NULL` when `size == 0`). This satisfies C11 alignment requirements for standard-layout structs; host code remains responsible for effective-type, representation, and lifetime rules.
- **Count-Before-Pointer Spans**: All array spans follow the count-before-pointer convention (`count`, `ptr`), requiring `count == 0 || ptr != NULL`.
- **Concurrency & Thread-Safety Model**: Shared immutable handles (`OgmrContext`, `OgmrLexicon`, `OgmrPattern`, `OgmrGraph`, `OgmrAdapter`) are thread-safe for concurrent reads without external locks (`OgmrAdapter` is stateless; world userdata is supplied per Step/Cancel call). Single-owner mutable builders (`OgmrLexiconBuilder`, `OgmrPatternBuilder`, `OgmrGraphBuilder`, `OgmrAdapterBuilder`) and each `OgmrExecution` require external synchronization if accessed across threads. World `void* userdata` passed to `ogmrExecutionStep` or `ogmrExecutionCancel` need only remain valid for the duration of that single call.
- **Borrowed Query & Sink View Lifetimes**: Read-only query outputs (`*Info` structs containing `OgmrStringView`, `const OgmrMeasureId*`, `const OgmrParamDesc*`, or `const double*`) perform no heap allocation and remain valid and thread-safe while the queried `OgmrLexicon` or `OgmrPattern` handle stays alive. Callback payload pointers and their embedded views (`inLocus`, `outLocus`, `params`, `entries`) are borrowed only for the duration of the enclosing callback. UTF-8 slices passed to `OgmrStringSinkFn` by `ogmrLexiconDumpJson` or `ogmrPatternDumpJson` are valid only during that synchronous callback and are freed via the `OgmrContext` allocator before return.
- **Compile-Time Exact Validation & Single-Rounding Materialization**: Build-time validation and compilation (`ogmrLexiconBuilderBuild`, `ogmrPatternBuilderBuild`, `ogmrPatternBuilderBuildGraph`, `ogmrGraphBuilderBuild`) run in exact rational arithmetic over the supplied IEEE-754 inputs. This covers sub-Markovian weight sums, no-arbitrage cycle checks, canonical APSP routes, parallel infinite-edge merging, zero-latency cycle contraction, and topology bandwidth solving. Finite positive `topologyBandwidth` values are materialized with a single round-to-nearest-even conversion clamped to `[DBL_TRUE_MIN, DBL_MAX]`.
- **Runtime IEEE-754 Binary64 ABI Boundary & Non-Creation**: Each `ogmrExecutionStep` terminates in bounded work (capped by `maxActivationsPerStep` and finite graph size), never creates measure, and commits post-callback state with zero heap allocation. Downward-safe internal debits ensure total flows, consumptions, matches, residuals, and dissipations never exceed supplied measure. At the callback boundary, `budget` reports the downward-safe post-`FLOW` budget (capped at `DBL_MAX`) on `OUT(concept)`, coalesced or discrete dissipation on `OUT(NONE)`, and the `inChannelStep` cap (`0.0` at `dTau == 0.0`, else `B_eff * dTau`, or `+INFINITY` when unbounded and `dTau > 0.0`) on `IN`. Sink overflows above `DBL_MAX` drain in `DBL_MAX` chunks plus a residual callback, capped at `20` callbacks per sink per step and saturating above `16 * DBL_MAX`. Payouts with `budget <= DBL_MAX` may round downward by `< 1 ULP` without dropping overflow, and sub-`DBL_TRUE_MIN` boundary amounts round downward without altering internal routing. All `double` inputs are evaluated at their exact IEEE-754 binary64 values.
- **Runtime Fixed-Width Precision & Analytical LIF Decay**: Runtime numerical arithmetic uses fixed-width, heap-free representations. Core reserves fallible staging storage before callback settlement and commits the resulting state without heap allocation (matching the `OUT_OF_MEMORY` contract). Within its representable domain, node accumulators, channel queues, and persistent buffers conserve remainders without creating measure or dropping positive balances as dust. For LIF nodes with `leak > 0.0`, native runtimes evaluate analytical exponential decay `exp(-leak * dTau)`, whereas the Lean 4 reference model uses rational Pade `[0/3]` decay. Near-threshold firing differences between these two decay formulas and out-of-domain precision edges (such as deep cancellation or non-dyadic reconvergence) are explicit host-runtime TCB boundaries kept downward-safe against measure creation. Fixed-width runtime arithmetic operates over a bounded relative exponent window; ultra-sparse sub-window remainders beyond that dynamic range remain conservatively buffered for subsequent-tick drain, preserving strict non-creation and causal capacity (with bounded downward-safe rounding on sub-window complements and remainders rather than unbounded exact-rational conservation).

### 1.2 Common Status Code Conventions

Unless noted otherwise in Section 6, `OgmrStatus`-returning functions share four common outcomes:

- **`OGMR_STATUS_OK`**: operation succeeded and output pointers were populated.
- **`OGMR_STATUS_INVALID_ARGUMENT`**: a required pointer is `NULL`, a span violates `count == 0 || ptr != NULL`, a scalar is `NaN` or out of range, an ID is sentinel `0`, or an asset belongs to another `OgmrContext`.
- **`OGMR_STATUS_REENTRANT_CALL`**: re-entering a mutable builder from its own allocator callback, or calling `Step`/`Cancel` on an `OgmrExecution` currently inside an Adapter callback.
- **`OGMR_STATUS_OUT_OF_MEMORY`**: the active `OgmrAllocator` returned `NULL`.

### 1.3 Custom Memory Allocator (`OgmrAllocator`)

- When `OgmrContextDesc.allocator` is non-NULL, all three callbacks (`allocate`, `reallocate`, `deallocate`) MUST be non-NULL; otherwise `ogmrContextCreate` returns `OGMR_STATUS_INVALID_ARGUMENT`.
- Core always passes a non-zero power-of-2 `alignment`; `size` is NOT required to be a multiple of `alignment`.
- `allocate` and `reallocate` are never called with `size == 0` or `newSize == 0`. `reallocate` receives a non-NULL `ptr` with its original `(oldSize, alignment)` and MUST leave `ptr` untouched if it returns `NULL`. `deallocate` is never called with `NULL`.
- `allocator.userdata` MUST outlive `OgmrContext` and every Lexicon, Pattern, Graph, Adapter, Builder, and Execution derived from it (including temporary JSON parse/dump buffers).

---

## 2. Opaque Handles and Value Identifiers

### 2.1 Opaque Pointer Handles (14)

| Handle Type | Category | Role |
|---|---|---|
| `OgmrContext` | Shared Immutable & Root | Root handle owning allocator policy, activation and precision settings, and Context-global Measure/Concept ID allocation. |
| `OgmrLexicon` | Shared Immutable & Root | Compiled immutable arbitrage-free lexicon with precomputed canonical optimal conversion routes, supporting read-only queries and canonical JSON export. |
| `OgmrPattern` | Shared Immutable & Root | Compiled immutable reusable subgraph G = (V, E) for composition in OgmrGraphBuilder, supporting read-only queries and canonical JSON export. |
| `OgmrGraph` | Shared Immutable & Root | Compiled immutable executable graph (requires >= 1 automatic IN entry), supporting read-only entry inspection. |
| `OgmrAdapter` | Shared Immutable & Root | Stateless immutable callback dispatch table reusable across Executions and worlds; world userdata is supplied per Step/Cancel call. |
| `OgmrLexiconBuilder` | Single-Owner Mutable | Lexicon builder supporting atomic diamond import, atomic LoadJson, Clear reuse, and intact-across-Build editing. |
| `OgmrPatternBuilder` | Single-Owner Mutable | Pattern builder supporting atomic LoadJson, Clear reuse, and compilation to OgmrPattern or directly to OgmrGraph. |
| `OgmrGraphBuilder` | Single-Owner Mutable | Graph composition builder supporting multi-instance wiring, atomic LoadJson, Clear reuse, and compilation into OgmrGraph. |
| `OgmrAdapterBuilder` | Single-Owner Mutable | Stateless adapter builder supporting callback setters, Clear reuse, and intact-across-Build compilation into OgmrAdapter. |
| `OgmrExecution` | Single-Owner Mutable | Execution instance receiving per-call world userdata on Step/Cancel, with callback-free Create/Release and per-Execution non-reentrancy. |
| `OgmrChannelOpenContext` | Scoped Callback Tokens | Stack-frame-scoped non-owning token valid only during an active inChannelOpen or outChannelOpen callback. |
| `OgmrInChannelContext` | Scoped Callback Tokens | Stack-frame-scoped non-owning token valid only during an active inChannelStep callback. |
| `OgmrOutChannelContext` | Scoped Callback Tokens | Stack-frame-scoped non-owning token valid only during an active outChannelPulse or outChannelStream callback on OUT(concept) (NULL on read-only OUT(NONE)). |
| `OgmrLocusSink` | Scoped Callback Tokens | Stack-frame-scoped non-owning write sink valid only during an active mergeLoci callback. |

### 2.2 Value Identifier Types (5)

| Type | Underlying C Type | Role |
|---|---|---|
| `OgmrMeasureId` | `uint32_t` | Context-global monotonic measure identifier (0 = OGMR_MEASURE_ID_NONE). |
| `OgmrConceptId` | `uint32_t` | Context-global monotonic concept identifier (0 = OGMR_CONCEPT_ID_NONE). |
| `OgmrNodeId` | `uint32_t` | 1-based local node identifier within an OgmrPattern (0 = OGMR_NODE_ID_NONE). |
| `OgmrInstanceId` | `uint32_t` | 1-based local instance identifier within an OgmrGraphBuilder (0 = OGMR_INSTANCE_ID_NONE). |
| `OgmrChannelId` | `uint64_t` | 1-based monotonic per-Execution channel correlation key (0 = OGMR_CHANNEL_ID_NONE). |

---

## 3. C11 Callback Permissions and Input Clamping

Projections of [interface.md](interface.md) §4 onto C11 functions and `OgmrDiagnosticCode` enumerators.

### 3.1 Scoped Callback Permissions

| Function | `IN` | `OUT(concept)` | `OUT(NONE)` | Out of Scope |
|---|---|---|---|---|
| `ogmrChannelOpenContextSetBandwidth` | Allowed (`inChannelOpen`; default $+\infty$; $0$ = hold) | Allowed (`outChannelOpen`; default $+\infty$; $0$ = hold) | Not called (no `outChannelOpen`) | `INVALID_STATE` |
| `ogmrChannelOpenContextSetOutLocus` | Allowed (`inChannelOpen`) | Allowed (`outChannelOpen`) | Not called (no `outChannelOpen`) | `INVALID_STATE` |
| `ogmrChannelOpenContextClose` | Allowed (`inChannelOpen`; closes `BY_WORLD`) | Allowed (`outChannelOpen`; routes to `REST`, closes `BY_WORLD`) | Not called (no `outChannelOpen`) | `INVALID_STATE` |
| `ogmrInChannelContextSupply` | Allowed (`inChannelStep`; clamped to `[0, budget]`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `INVALID_STATE` |
| `ogmrInChannelContextSetOutLocus` | Allowed (`inChannelStep`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `INVALID_STATE` |
| `ogmrInChannelContextClose` | Allowed (`inChannelStep`; closes `BY_WORLD`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `INVALID_STATE` |
| `ogmrOutChannelContextConsume` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (clamped to `[0, budget]`) | `NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL`; `OGMR_STATUS_INVALID_STATE` on expired handle) | `INVALID_STATE` |
| `ogmrOutChannelContextAddMatch` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (finite gain $\ge 0$) | `NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL`; `OGMR_STATUS_INVALID_STATE` on expired handle) | `INVALID_STATE` |
| `ogmrOutChannelContextSetOutLocus` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed | `NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL`; `OGMR_STATUS_INVALID_STATE` on expired handle) | `INVALID_STATE` |
| `ogmrOutChannelContextClose` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (`outChannelStream`: unseals $q_{\text{after}}$, closes `BY_WORLD`; `outChannelPulse`: no-op returning `OK`) | `NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL`; `OGMR_STATUS_INVALID_STATE` on expired handle) | `INVALID_STATE` |
| `ogmrLocusSinkWrite` | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | `INVALID_STATE` |

### 3.2 IEEE-754 Input Clamping and Diagnostics

| Input Source | Out-of-Range / Invalid Input | Mandatory Core Action | C11 Diagnostic Code |
|---|---|---|---|
| `IN` `inChannelOpen` or `OUT(concept)` `outChannelOpen` bandwidth $B_{\text{eff}}$ | `NaN`, $-\infty$, or $< 0$ | Clamped to $0$ (sealed hold); $+\infty$ and default remain unbounded | `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` |
| `IN` `inChannelStep` supplied amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite or $< 0 \to 0$; $> \text{budget} \to \text{budget}$ ($0$ when $\Delta\tau = 0$) | `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` |
| `OUT(concept)` `outChannelPulse` / `outChannelStream` consumed amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite or $< 0 \to 0$; $> \text{budget} \to \text{budget}$ | `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` |
| Cumulative per-step `ogmrOutChannelContextAddMatch` gains | $\sum g_k > 1$ within a step | Proportionally normalized to sum to $1$, preserving pairwise ratios | `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` |
| Synchronous cascade and wave activations | Reaches `maxActivationsPerStep` with wave work remaining | Remaining ready tokens and LIF nodes preserved for the next step | `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` |

---

## 4. Enumerations (8 `*_FORCE32` 4-Byte Enums)

Each enum includes a `0x7FFFFFFF` sentinel forcing a 4-byte (`sizeof == 4`) representation on 64-bit LP64/LLP64 C11/C++ targets.

### `OgmrStatus`

Uniform C11 status codes across authoring, JSON interchange, read-only query, scoped callback, and execution APIs.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_STATUS_OK` | `0` | Operation succeeded. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `1` | NULL required pointer, empty name, NaN/invalid float, invalid range/whitelist/arity, out-of-bounds index, bandwidth < 0.0, negative/non-finite dTau, cross-Context asset or live foreign callback token, or 0 sentinel ID. |
| `OGMR_STATUS_INVALID_STATE` | `2` | Expired callback token (regardless of former Context) or terminal Execution (FINISHED/CANCELLED). |
| `OGMR_STATUS_VALIDATION_FAILED` | `3` | Lexicon arbitrage cycle, sub-Markov weight sum > 1, unreachable measure conversion, non-contractive zero-latency cycle, missing automatic IN entry, missing required Adapter callback, or malformed/invalid JSON payload. |
| `OGMR_STATUS_ALREADY_EXISTS` | `4` | Duplicate measure/concept name within a Lexicon namespace or conflicting distinct-ID name collision during atomic Import. |
| `OGMR_STATUS_REENTRANT_CALL` | `5` | Execution call targeting an Execution executing an Adapter callback, or same-thread allocator callback reentry into a mutable builder. |
| `OGMR_STATUS_NOT_FOUND` | `6` | Unknown non-zero measure/concept/node/instance ID or absent symbol name in read-only lookup queries. |
| `OGMR_STATUS_OUT_OF_MEMORY` | `7` | Memory allocation failed (allocator returned NULL). |
| `OGMR_STATUS_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrExitKind`

Outgoing edge exit discipline on pattern channels and graph composition channels.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_EXIT_KIND_NONE` | `0` | Outgoing edge from an internal node without a concept (conceptId == 0). |
| `OGMR_EXIT_KIND_FLOW` | `1` | Static pre-split FLOW edge from a world-action node (conceptId != 0), sliced from dq (capped by Q and remaining per-tick B_eff * dTau). |
| `OGMR_EXIT_KIND_MATCH` | `2` | Objective contact/target coupling MATCH edge from a world-action node. |
| `OGMR_EXIT_KIND_REST` | `3` | Residual complement REST edge from a world-action node. |
| `OGMR_EXIT_KIND_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrStepMode`

Intra-step LIF threshold-crossing timing mode.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_STEP_MODE_FIXED` | `0` | Single-step Refill-Then-Slice execution with uniform start-of-step LIF decay. |
| `OGMR_STEP_MODE_EXACT_SUBSTEP` | `1` | Splits intra-step LIF threshold crossings at tau0 and propagates remaining step time (dTau - tau0) downstream (exact linear crossing for leak == 0.0; analytical exponential crossing for leak > 0.0). |
| `OGMR_STEP_MODE_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrExecutionState`

Lifecycle state of an OgmrExecution (0 = FINISHED for zero-initialized safety).

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_EXECUTION_STATE_FINISHED` | `0` | Naturally drained terminal state with no remaining buffered or in-flight measure (also returned for NULL). |
| `OGMR_EXECUTION_STATE_ACTIVE` | `1` | Live execution accepting ogmrExecutionStep and ogmrExecutionCancel. |
| `OGMR_EXECUTION_STATE_CANCELLED` | `2` | Explicitly cancelled via ogmrExecutionCancel. |
| `OGMR_EXECUTION_STATE_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrFlowKind`

Graph-derived delivery regime reported to outChannelOpen for OUT(concept) channels.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_FLOW_KIND_CONTINUOUS` | `0` | Continuous stream arriving from an IN entry, finite-bandwidth internal pipe, or streaming FLOW exit. |
| `OGMR_FLOW_KIND_PULSE` | `1` | Discrete quantum arriving from a .lif threshold firing or an unsealing OUT channel close. |
| `OGMR_FLOW_KIND_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrCloseReason`

Cause reported in inChannelClose / outChannelClose for every opened boundary channel teardown.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_CLOSE_REASON_DEPLETED` | `0` | Natural measure depletion, instantaneous pulse settlement, or quiescent Execution drain. |
| `OGMR_CLOSE_REASON_BY_WORLD` | `1` | Explicitly closed by Adapter via ogmrChannelOpenContextClose, ogmrInChannelContextClose, or ogmrOutChannelContextClose (in outChannelStream). |
| `OGMR_CLOSE_REASON_CANCELLED` | `2` | Host invoked ogmrExecutionCancel. |
| `OGMR_CLOSE_REASON_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrDiagnosticCode`

Runtime clamping and activation-budget diagnostic codes.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_DIAGNOSTIC_CODE_NONE` | `0` | Sentinel / no diagnostic. |
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | `1` | inChannelOpen or outChannelOpen bandwidth was NaN, -INFINITY, or < 0.0; clamped to 0.0 (sealed hold). |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | `2` | inChannelStep supplied amount was NaN, +-INFINITY, < 0.0, or > budget; clamped to [0.0, budget]. |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | `3` | outChannelPulse or outChannelStream consumed amount was NaN, +-INFINITY, < 0.0, or > budget; clamped to [0.0, budget]. |
| `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` | `4` | Sum of step ogmrOutChannelContextAddMatch gains exceeded 1.0; normalized proportionally preserving pairwise ratios. |
| `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `5` | Reached maxActivationsPerStep with unfinished ready wave work remaining; deferred work preserved for next step. |
| `OGMR_DIAGNOSTIC_CODE_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrJsonErrorCode`

Structured error codes reported in OgmrJsonError by builder LoadJson operations.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_JSON_ERROR_NONE` | `0` | No error (zero-initialized sentinel). |
| `OGMR_JSON_ERROR_SYNTAX` | `1` | RFC-8259 lexical or syntactic JSON parse error. |
| `OGMR_JSON_ERROR_SCHEMA_TYPE` | `2` | JSON value has an unexpected structural or primitive type. |
| `OGMR_JSON_ERROR_MISSING_FIELD` | `3` | Required JSON object field or non-inheritable measure/parameter is missing. |
| `OGMR_JSON_ERROR_UNKNOWN_FIELD` | `4` | Unrecognized JSON object field or unknown named concept parameter. |
| `OGMR_JSON_ERROR_UNRESOLVED_REF` | `5` | Unknown measure, concept, pattern, instance, or node index/name reference. |
| `OGMR_JSON_ERROR_DUPLICATE_NAME` | `6` | Duplicate measure, concept, whitelist entry, parameter, local node, or instance name. |
| `OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE` | `7` | Empty name, invalid range, non-finite scalar, weight outside [0, 1], bandwidth < 0, or negative threshold/leak. |
| `OGMR_JSON_ERROR_VALIDATION_FAILED` | `8` | Semantic graph/lexicon invariant violation (e.g., parameter count mismatch, incompatible exitKind, or static validation failure). |
| `OGMR_JSON_ERROR_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

---

## 5. Standard-Layout Structs and 64-Bit ABI (29 Structs)

All 29 public structs are C11 standard-layout types using natural platform alignment (do not include `ogmr.h` under `#pragma pack(1)`). Every 64-bit `sizeof`, `alignof`, padding count, and field `offsetof` is checked by Lean 4 and C11 `_Static_assert`.

### 5.1 64-Bit Layout Summary

| Structure | `sizeof` | `alignof` | Padding | Purpose |
|---|---|---|---|---|
| `OgmrBytesView` | `16` | `8` | `0` | Non-owning opaque byte slice representing a world locus (16-byte aligned when non-empty from Core). |
| `OgmrStringView` | `16` | `8` | `0` | Non-owning UTF-8 byte slice (pass OGMR_STRLEN for NUL-terminated C strings). |
| `OgmrRange` | `16` | `8` | `0` | Closed non-empty real interval [min, max] allowing -INFINITY and +INFINITY unbounded endpoints. |
| `OgmrAllocator` | `32` | `8` | `0` | Optional custom aligned memory allocator (copied by value into OgmrContext). |
| `OgmrContextDesc` | `24` | `8` | `4` | Engine-level step-activation budget and numerical precision configuration (zero-init uses safe defaults). |
| `OgmrParamDesc` | `32` | `8` | `0` | Concept parameter descriptor with optional UTF-8 name and closed clamp interval. |
| `OgmrConceptDesc` | `40` | `8` | `0` | Lexicon concept descriptor with static measure whitelist and parameter specs. |
| `OgmrNodeDesc` | `40` | `8` | `4` | Pattern node descriptor. |
| `OgmrChannelDesc` | `32` | `8` | `4` | Directed internal channel descriptor connecting two nodes in a Pattern. |
| `OgmrGraphChannelDesc` | `40` | `8` | `4` | Inter-instance internal channel descriptor for OgmrGraphBuilder. |
| `OgmrNamedPattern` | `24` | `8` | `0` | Named compiled Pattern entry supplied to ogmrGraphBuilderLoadJson. |
| `OgmrJsonError` | `24` | `8` | `4` | Pure-value JSON parse/validation diagnostic output. |
| `OgmrExecutionDesc` | `32` | `8` | `4` | Optional per-Execution configuration (Core copies *desc and any initialLocus bytes during ogmrExecutionCreate). |
| `OgmrMeasureInfo` | `24` | `8` | `4` | Read-only measure metadata borrowed from an OgmrLexicon. |
| `OgmrConceptInfo` | `48` | `8` | `4` | Read-only concept metadata borrowed from an OgmrLexicon. |
| `OgmrConversionInfo` | `24` | `8` | `0` | Read-only raw directed conversion edge metadata from an OgmrLexicon. |
| `OgmrConversionRoute` | `24` | `8` | `0` | Compiled canonical optimal all-pairs conversion route summary. |
| `OgmrNodeInfo` | `40` | `8` | `0` | Read-only node metadata borrowed from an OgmrPattern. |
| `OgmrChannelInfo` | `32` | `8` | `4` | Read-only internal channel metadata from an OgmrPattern. |
| `OgmrGraphEntryInfo` | `16` | `8` | `4` | Read-only canonical automatic IN entry preview from a compiled OgmrGraph. |
| `OgmrInChannelOpenInfo` | `48` | `8` | `4` | Automatic IN boundary channel opening payload delivered to optional inChannelOpen. |
| `OgmrInChannelStepInfo` | `72` | `8` | `4` | Continuous IN boundary supply step payload delivered to inChannelStep. |
| `OgmrInChannelCloseInfo` | `56` | `8` | `0` | IN boundary channel teardown payload delivered to optional inChannelClose. |
| `OgmrOutChannelOpenInfo` | `64` | `8` | `0` | OUT(concept) boundary channel creation payload delivered to outChannelOpen (never called for OUT(NONE)). |
| `OgmrOutChannelPulseInfo` | `88` | `8` | `4` | Instantaneous pulse settlement payload delivered to outChannelPulse (no dTau; conceptId == 0 denotes discrete read-only OUT(NONE) dissipation). |
| `OgmrOutChannelStreamInfo` | `96` | `8` | `4` | Time-stepped output payload delivered to outChannelStream (CONTINUOUS, PULSE with finite B_eff, or coalesced continuous OUT(NONE) when conceptId == 0). |
| `OgmrOutChannelCloseInfo` | `72` | `8` | `0` | OUT(concept) teardown payload delivered to outChannelClose (paired 1:1 with outChannelOpen under natural termination and cancellation; skipped on Release; never called for OUT(NONE)). |
| `OgmrLocusMergeEntry` | `24` | `8` | `0` | Weighted locus entry passed to N-ary mergeLoci. |
| `OgmrDiagnostic` | `32` | `8` | `4` | Runtime clamping and activation-budget diagnostic payload. |

### 5.2 Field Layouts

#### `OgmrBytesView`

Non-owning opaque byte slice representing a world locus (16-byte aligned when non-empty from Core).

*64-bit ABI layout*: `sizeof = 16`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `data` | `const void*` | `8` | Pointer to bytes (NULL permitted iff size == 0). |
| `+8` | `size` | `size_t` | `8` | Byte length. |

#### `OgmrStringView`

Non-owning UTF-8 byte slice (pass OGMR_STRLEN for NUL-terminated C strings).

*64-bit ABI layout*: `sizeof = 16`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `data` | `const char*` | `8` | UTF-8 byte pointer (NULL permitted iff length == 0). |
| `+8` | `length` | `size_t` | `8` | UTF-8 byte count (not codepoints) or OGMR_STRLEN. |

#### `OgmrRange`

Closed non-empty real interval [min, max] allowing -INFINITY and +INFINITY unbounded endpoints.

*64-bit ABI layout*: `sizeof = 16`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `min` | `double` | `8` | Lower bound (not NaN, not +INFINITY, min <= max). |
| `+8` | `max` | `double` | `8` | Upper bound (not NaN, not -INFINITY, min <= max). |

#### `OgmrAllocator`

Optional custom aligned memory allocator (copied by value into OgmrContext).

*64-bit ABI layout*: `sizeof = 32`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `userdata` | `void*` | `8` | Opaque allocator context (must outlive OgmrContext and all derived objects). |
| `+8` | `allocate` | `OgmrAllocateFn` | `8` | Required aligned allocation callback. |
| `+16` | `reallocate` | `OgmrReallocateFn` | `8` | Required aligned reallocation callback. |
| `+24` | `deallocate` | `OgmrDeallocateFn` | `8` | Required aligned deallocation callback. |

#### `OgmrContextDesc`

Engine-level step-activation budget and numerical precision configuration (zero-init uses safe defaults).

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `allocator` | `const OgmrAllocator*` | `8` | Custom allocator or NULL for standard system heap. |
| `+8` | `maxActivationsPerStep` | `uint32_t` | `4` | Synchronous cascade/LIF activation cap per step (0 = default 65536). |
| `+16` | `quantumEpsilon` | `double` | `8` | Dimensionless relative dust ratio (<0/NaN/Inf invalid; 0.0 = default 1e-9). |

#### `OgmrParamDesc`

Concept parameter descriptor with optional UTF-8 name and closed clamp interval.

*64-bit ABI layout*: `sizeof = 32`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | Optional UTF-8 parameter name (empty = positional only; non-empty names must be unique within a Concept). |
| `+16` | `range` | `OgmrRange` | `16` | Validated closed parameter clamp interval [min, max]. |

#### `OgmrConceptDesc`

Lexicon concept descriptor with static measure whitelist and parameter specs.

*64-bit ABI layout*: `sizeof = 40`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | Required non-empty UTF-8 concept name unique within the Concept namespace. |
| `+16` | `allowedMeasureCount` | `uint32_t` | `4` | Measure whitelist count (0 = accept any measure; 1 = unique bound measure with auto-inherit; >=2 = explicit whitelist). |
| `+20` | `paramCount` | `uint32_t` | `4` | Concept parameter arity. |
| `+24` | `allowedMeasures` | `const OgmrMeasureId*` | `8` | Distinct registered non-zero measure IDs (count-before-pointer; NULL allowed iff allowedMeasureCount == 0). |
| `+32` | `params` | `const OgmrParamDesc*` | `8` | Parameter descriptors (count-before-pointer; NULL allowed iff paramCount == 0). |

#### `OgmrNodeDesc`

Pattern node descriptor.

*64-bit ABI layout*: `sizeof = 40`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | 0 = auto-inherit when concept has exactly 1 allowed measure; otherwise explicit registered measure ID satisfying concept whitelist. |
| `+4` | `conceptId` | `OgmrConceptId` | `4` | 0 = internal node (becomes an automatic IN entry in OgmrGraph iff total in-degree is 0); non-zero = OUT(concept) action node. |
| `+8` | `threshold` | `double` | `8` | Finite LIF threshold >= 0.0. |
| `+16` | `leak` | `double` | `8` | Finite LIF leak rate >= 0.0 (permitted > 0.0 when threshold == 0.0; ignored on lowering). |
| `+24` | `paramCount` | `uint32_t` | `4` | Must equal 0 if conceptId == 0, else concept.paramCount. |
| `+32` | `params` | `const double*` | `8` | Finite parameter values clamped to concept.params[i].range during compilation. |

#### `OgmrChannelDesc`

Directed internal channel descriptor connecting two nodes in a Pattern.

*64-bit ABI layout*: `sizeof = 32`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | 1-based source node ID (must != 0). |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | 1-based target node ID (must != 0). |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | NONE for internal source; FLOW, MATCH, or REST for concept source. |
| `+16` | `weight` | `double` | `8` | Finite sub-Markovian weight in [0.0, 1.0]. |
| `+24` | `bandwidth` | `double` | `8` | Non-negative channel capacity in [0.0, +INFINITY] (0.0 and +INFINITY both denote infinite bandwidth). |

#### `OgmrGraphChannelDesc`

Inter-instance internal channel descriptor for OgmrGraphBuilder.

*64-bit ABI layout*: `sizeof = 40`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `fromInstanceId` | `OgmrInstanceId` | `4` | 1-based source instance ID (must != 0). |
| `+4` | `fromNodeId` | `OgmrNodeId` | `4` | 1-based source node ID within source Pattern (must != 0). |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | Validated against source node conceptId. |
| `+12` | `toInstanceId` | `OgmrInstanceId` | `4` | 1-based target instance ID (must != 0). |
| `+16` | `toNodeId` | `OgmrNodeId` | `4` | 1-based target node ID within target Pattern (must != 0). |
| `+24` | `weight` | `double` | `8` | Finite sub-Markovian weight in [0.0, 1.0]. |
| `+32` | `bandwidth` | `double` | `8` | Non-negative channel capacity in [0.0, +INFINITY] (0.0 and +INFINITY both denote infinite bandwidth). |

#### `OgmrNamedPattern`

Named compiled Pattern entry supplied to ogmrGraphBuilderLoadJson.

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | Required non-empty unique UTF-8 pattern identifier referenced by graph JSON instances. |
| `+16` | `pattern` | `OgmrPattern` | `8` | Required non-NULL compiled OgmrPattern handle from the same OgmrContext. |

#### `OgmrJsonError`

Pure-value JSON parse/validation diagnostic output.

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `byteOffset` | `size_t` | `8` | 0-based UTF-8 byte offset of the failure in the JSON input (0 if unavailable). |
| `+8` | `line` | `uint32_t` | `4` | 1-based source line number (0 if unavailable). |
| `+12` | `column` | `uint32_t` | `4` | 1-based source column number (0 if unavailable). |
| `+16` | `code` | `OgmrJsonErrorCode` | `4` | Structured error category (OGMR_JSON_ERROR_NONE on success). |

#### `OgmrExecutionDesc`

Optional per-Execution configuration (Core copies *desc and any initialLocus bytes during ogmrExecutionCreate).

*64-bit ABI layout*: `sizeof = 32`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `initialLocus` | `OgmrBytesView` | `16` | Initial locus copied by Core and passed as inLocus to canonical automatic IN opens. |
| `+16` | `sourceTag` | `uint64_t` | `8` | Opaque host owner/caster tag (0 is valid and uninterpreted by Core). |
| `+24` | `stepMode` | `OgmrStepMode` | `4` | OGMR_STEP_MODE_FIXED (0) or OGMR_STEP_MODE_EXACT_SUBSTEP (1). |

#### `OgmrMeasureInfo`

Read-only measure metadata borrowed from an OgmrLexicon.

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `id` | `OgmrMeasureId` | `4` | Context-unique measure identifier. |
| `+8` | `name` | `OgmrStringView` | `16` | Borrowed UTF-8 measure name valid while the owning OgmrLexicon is alive. |

#### `OgmrConceptInfo`

Read-only concept metadata borrowed from an OgmrLexicon.

*64-bit ABI layout*: `sizeof = 48`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `id` | `OgmrConceptId` | `4` | Context-unique concept identifier. |
| `+4` | `allowedMeasureCount` | `uint32_t` | `4` | Measure whitelist count (0 = any measure). |
| `+8` | `name` | `OgmrStringView` | `16` | Borrowed UTF-8 concept name valid while the owning OgmrLexicon is alive. |
| `+24` | `allowedMeasures` | `const OgmrMeasureId*` | `8` | Borrowed whitelist array (NULL when allowedMeasureCount == 0). |
| `+32` | `paramCount` | `uint32_t` | `4` | Concept parameter arity. |
| `+40` | `params` | `const OgmrParamDesc*` | `8` | Borrowed parameter descriptor array (NULL when paramCount == 0). |

#### `OgmrConversionInfo`

Read-only raw directed conversion edge metadata from an OgmrLexicon.

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `fromMeasureId` | `OgmrMeasureId` | `4` | Source measure identifier. |
| `+4` | `toMeasureId` | `OgmrMeasureId` | `4` | Target measure identifier. |
| `+8` | `rate` | `double` | `8` | Direct conversion rate (> 0.0). |
| `+16` | `loss` | `double` | `8` | Direct fractional conversion waste in [0.0, 1.0). |

#### `OgmrConversionRoute`

Compiled canonical optimal all-pairs conversion route summary.

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `reachable` | `OgmrBool` | `4` | OGMR_TRUE if a directed path exists from fromId to toId, else OGMR_FALSE. |
| `+4` | `hops` | `uint32_t` | `4` | Minimum-hop count along the canonical optimal route (0 for self-route or unreachable). |
| `+8` | `rate` | `double` | `8` | Cumulative optimal conversion rate product (1.0 for self-route; 0.0 if unreachable). |
| `+16` | `retention` | `double` | `8` | Cumulative retention product prod(1 - loss) in (0.0, 1.0] (1.0 for self-route; 0.0 if unreachable). |

#### `OgmrNodeInfo`

Read-only node metadata borrowed from an OgmrPattern.

*64-bit ABI layout*: `sizeof = 40`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `id` | `OgmrNodeId` | `4` | 1-based local node identifier within the Pattern. |
| `+4` | `measureId` | `OgmrMeasureId` | `4` | Resolved Context-unique measure identifier. |
| `+8` | `conceptId` | `OgmrConceptId` | `4` | 0 for internal node, else Context-unique concept identifier. |
| `+12` | `paramCount` | `uint32_t` | `4` | Parameter count (0 for internal node). |
| `+16` | `threshold` | `double` | `8` | LIF threshold >= 0.0. |
| `+24` | `leak` | `double` | `8` | LIF leak rate >= 0.0. |
| `+32` | `params` | `const double*` | `8` | Borrowed parameter array valid while the owning OgmrPattern is alive (NULL when paramCount == 0). |

#### `OgmrChannelInfo`

Read-only internal channel metadata from an OgmrPattern.

*64-bit ABI layout*: `sizeof = 32`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | 1-based source node identifier. |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | 1-based target node identifier. |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | Exit discipline (NONE, FLOW, MATCH, or REST). |
| `+16` | `weight` | `double` | `8` | Sub-Markovian edge weight in [0.0, 1.0]. |
| `+24` | `bandwidth` | `double` | `8` | Positive internal channel capacity in (0.0, +INFINITY]. |

#### `OgmrGraphEntryInfo`

Read-only canonical automatic IN entry preview from a compiled OgmrGraph.

*64-bit ABI layout*: `sizeof = 16`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure identifier of the automatic IN entry. |
| `+8` | `topologyBandwidth` | `double` | `8` | Core-derived positive transitive bottleneck bandwidth in (0.0, +INFINITY]. |

#### `OgmrInChannelOpenInfo`

Automatic IN boundary channel opening payload delivered to optional inChannelOpen.

*64-bit ABI layout*: `sizeof = 48`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+16` | `topologyBandwidth` | `double` | `8` | Core-derived transitive downstream drain capacity in (0.0, +INFINITY]. |
| `+24` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned initial Execution arrival locus (isolated from outLocus). |
| `+40` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrInChannelStepInfo`

Continuous IN boundary supply step payload delivered to inChannelStep.

*64-bit ABI layout*: `sizeof = 72`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+16` | `dTau` | `double` | `8` | Step duration in binary64 (>= 0.0). |
| `+24` | `budget` | `double` | `8` | Supply ceiling for this step: 0.0 when dTau == 0.0, else B_eff * dTau (+INFINITY when B_eff == +INFINITY and dTau > 0.0). |
| `+32` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned fixed initial arrival locus (never overwritten by outLocus). |
| `+48` | `outLocus` | `OgmrBytesView` | `16` | 16-byte aligned persistent world-owned outLocus (tracks inLocus until set via ogmrChannelOpenContextSetOutLocus or ogmrInChannelContextSetOutLocus). |
| `+64` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrInChannelCloseInfo`

IN boundary channel teardown payload delivered to optional inChannelClose.

*64-bit ABI layout*: `sizeof = 56`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+12` | `reason` | `OgmrCloseReason` | `4` | BY_WORLD or CANCELLED. |
| `+16` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned fixed arrival locus. |
| `+32` | `outLocus` | `OgmrBytesView` | `16` | 16-byte aligned final persistent world-owned outLocus. |
| `+48` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrOutChannelOpenInfo`

OUT(concept) boundary channel creation payload delivered to outChannelOpen (never called for OUT(NONE)).

*64-bit ABI layout*: `sizeof = 64`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `flowKind` | `OgmrFlowKind` | `4` | Graph-derived delivery regime: OGMR_FLOW_KIND_CONTINUOUS or OGMR_FLOW_KIND_PULSE. |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | Non-zero Context-unique concept ID. |
| `+20` | `paramCount` | `uint32_t` | `4` | Clamped parameter count. |
| `+24` | `params` | `const double*` | `8` | Immutable clamped parameter array (NULL when paramCount == 0). |
| `+32` | `topologyBandwidth` | `double` | `8` | Core-derived transitive unit-consistent bottleneck capacity in [0.0, +INFINITY]. |
| `+40` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned upstream arrival context locus (isolated from outLocus). |
| `+56` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrOutChannelPulseInfo`

Instantaneous pulse settlement payload delivered to outChannelPulse (no dTau; conceptId == 0 denotes discrete read-only OUT(NONE) dissipation).

*64-bit ABI layout*: `sizeof = 88`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for discrete read-only OUT(NONE). |
| `+16` | `paramCount` | `uint32_t` | `4` | Clamped parameter count (0 for OUT(NONE)). |
| `+24` | `params` | `const double*` | `8` | Immutable clamped parameter array (NULL when paramCount == 0). |
| `+32` | `budget` | `double` | `8` | Downward-safe post-FLOW budget (1 - flowWeight) * Q for OUT(concept), or Q for discrete OUT(NONE). |
| `+40` | `flowWeight` | `double` | `8` | Static pre-split FLOW fraction in [0.0, 1.0] (0.0 on OUT(NONE)). |
| `+48` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned upstream arrival locus (never overwritten by outLocus). |
| `+64` | `outLocus` | `OgmrBytesView` | `16` | 16-byte aligned persistent world-owned outLocus (equals inLocus on OUT(NONE)). |
| `+80` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrOutChannelStreamInfo`

Time-stepped output payload delivered to outChannelStream (CONTINUOUS, PULSE with finite B_eff, or coalesced continuous OUT(NONE) when conceptId == 0).

*64-bit ABI layout*: `sizeof = 96`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for continuous read-only OUT(NONE). |
| `+16` | `paramCount` | `uint32_t` | `4` | Clamped parameter count (0 for OUT(NONE)). |
| `+24` | `params` | `const double*` | `8` | Immutable clamped parameter array (NULL when paramCount == 0). |
| `+32` | `dTau` | `double` | `8` | Effective step duration in binary64 (>= 0.0; remaining sub-step duration under EXACT_SUBSTEP). |
| `+40` | `budget` | `double` | `8` | Downward-safe post-FLOW sliced budget (1 - flowWeight) * dq (capped by Q and remaining per-tick B_eff * dTau) for OUT(concept), or coalesced dissipation for OUT(NONE). |
| `+48` | `flowWeight` | `double` | `8` | Static pre-split FLOW fraction in [0.0, 1.0] (0.0 on OUT(NONE)). |
| `+56` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned upstream arrival locus (never overwritten by outLocus). |
| `+72` | `outLocus` | `OgmrBytesView` | `16` | 16-byte aligned persistent world-owned outLocus (tracks inLocus until set; equals inLocus on OUT(NONE)). |
| `+88` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrOutChannelCloseInfo`

OUT(concept) teardown payload delivered to outChannelClose (paired 1:1 with outChannelOpen under natural termination and cancellation; skipped on Release; never called for OUT(NONE)).

*64-bit ABI layout*: `sizeof = 72`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | Non-zero Context-unique concept ID. |
| `+16` | `reason` | `OgmrCloseReason` | `4` | DEPLETED, BY_WORLD, or CANCELLED. |
| `+20` | `paramCount` | `uint32_t` | `4` | Clamped parameter count. |
| `+24` | `params` | `const double*` | `8` | Immutable clamped parameter array (NULL when paramCount == 0). |
| `+32` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned final upstream arrival locus. |
| `+48` | `outLocus` | `OgmrBytesView` | `16` | 16-byte aligned final persistent world-owned outLocus. |
| `+64` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrLocusMergeEntry`

Weighted locus entry passed to N-ary mergeLoci.

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `locus` | `OgmrBytesView` | `16` | 16-byte aligned incoming branch locus. |
| `+16` | `weight` | `double` | `8` | Unnormalized positive scalar measure weight (need not sum to 1). |

#### `OgmrDiagnostic`

Runtime clamping and activation-budget diagnostic payload.

*64-bit ABI layout*: `sizeof = 32`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `code` | `OgmrDiagnosticCode` | `4` | Diagnostic code (1..5). |
| `+8` | `channelId` | `OgmrChannelId` | `8` | Triggering channel correlation ID (OGMR_CHANNEL_ID_NONE for ACTIVATION_LIMIT_HIT). |
| `+16` | `reported` | `double` | `8` | Raw Adapter submitted value, gain sum, or activation cap. |
| `+24` | `clamped` | `double` | `8` | Clamped value applied by Core. |

---

## 6. Exported C11 Functions (84 Functions)

Prototypes, preconditions, behavior, and `OgmrStatus` outcomes for all 84 exported functions in `ogmr.h`, grouped by subsystem. Per-function Lean 4 theorem and TCB traceability is listed in [verification.md#backing-capi](verification.md#backing-capi).

**Subsystems**: [Context Management (3)](#context-management-3) · [Lexicon Authoring, Inspection & Lifecycle (23)](#lexicon-authoring-inspection--lifecycle-23) · [Pattern Authoring, Inspection & Lifecycle (16)](#pattern-authoring-inspection--lifecycle-16) · [Graph Composition, Inspection & Lifecycle (11)](#graph-composition-inspection--lifecycle-11) · [Stateless Adapter Building & Lifecycle (15)](#stateless-adapter-building--lifecycle-15) · [Scoped Callback Context Actions (11)](#scoped-callback-context-actions-11) · [Execution Lifecycle (5)](#execution-lifecycle-5)

### Context Management (3)

#### `ogmrContextCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrContextCreate(const OgmrContextDesc* desc, OgmrContext* outContext);
```

Creates a reference-counted `OgmrContext` owning allocator configuration, activation-budget and precision settings, and global Measure/Concept ID allocation.

**Preconditions**

- `outContext` MUST be non-NULL (cleared to `NULL` on entry).
- `desc` may be `NULL` (uses default system heap, `maxActivationsPerStep = 65536`, `quantumEpsilon = 1e-9`).
- If `desc->allocator` is non-NULL, all three allocator callbacks MUST be non-NULL.
- `desc->quantumEpsilon` MUST be finite and `>= 0.0` (`0.0` selects default `1e-9`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Context created with reference count 1 and written to `*outContext`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `outContext == NULL`, incomplete custom allocator, or negative/NaN/infinite `quantumEpsilon`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocator failed to allocate the context. |

#### `ogmrContextAddRef`

```c
OGMR_API void OGMR_CALL ogmrContextAddRef(OgmrContext context);
```

Atomically increments the reference count of `context` (`NULL`-safe no-op).

**Preconditions**

- `context` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrContextRelease`

```c
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);
```

Atomically decrements the reference count of `context` and destroys it at zero (`NULL`-safe no-op; dependent objects retain internal references).

**Preconditions**

- `context` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

### Lexicon Authoring, Inspection & Lifecycle (23)

#### `ogmrLexiconBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(OgmrContext context, OgmrLexiconBuilder* outBuilder);
```

Creates a single-owner mutable `OgmrLexiconBuilder` associated with `context`.

**Preconditions**

- `context` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Builder created. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `outBuilder == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrLexiconBuilderImport`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(OgmrLexiconBuilder builder, OgmrLexicon sourceLexicon);
```

Atomically imports all measures, concepts, and conversions from `sourceLexicon`, preserving IDs. Repeated imports of the same ID are idempotent; distinct-ID name collisions fail atomically.

**Preconditions**

- `builder` and `sourceLexicon` MUST be non-NULL and belong to the same `OgmrContext`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | All symbols and conversions merged. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, `sourceLexicon == NULL`, or cross-Context mismatch. |
| `OGMR_STATUS_ALREADY_EXISTS` | Distinct IDs share the same name within the Measure or Concept namespace (`builder` unmodified). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed (`builder` unmodified). |

#### `ogmrLexiconBuilderAddMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);
```

Registers a new measure with a non-empty unique UTF-8 name in the Measure namespace and allocates a Context-unique `OgmrMeasureId`.

**Preconditions**

- `builder` and `outMeasureId` MUST be non-NULL (`*outMeasureId` cleared to `0` on entry).
- `name` MUST be non-empty (`data != NULL`, resolved length `> 0`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Measure registered and ID written to `*outMeasureId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL handle/output or empty/invalid `name`. |
| `OGMR_STATUS_ALREADY_EXISTS` | A measure with the same UTF-8 `name` already exists in `builder`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed or Context measure ID space (`UINT32_MAX`) exhausted. |

#### `ogmrLexiconBuilderAddConversion`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(OgmrLexiconBuilder builder, OgmrMeasureId fromId, OgmrMeasureId toId, double rate, double loss);
```

Adds a directed conversion edge `(fromId -> toId)` with conversion `rate` and fractional `loss`. Parallel edges are permitted; compilation selects the canonical optimal route.

**Preconditions**

- `builder != NULL`, `fromId != 0`, `toId != 0`.
- `rate` finite and `> 0.0`; `loss` finite and `0.0 <= loss < 1.0`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Conversion edge added. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, sentinel `0` ID, or out-of-domain `rate` / `loss`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | `fromId` or `toId` is not registered in `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrLexiconBuilderAddConcept`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(OgmrLexiconBuilder builder, const OgmrConceptDesc* desc, OgmrConceptId* outConceptId);
```

Registers a named concept in `builder` with an optional measure whitelist and validated parameter range descriptors, writing its Context-unique `OgmrConceptId`.

**Preconditions**

- `builder`, `desc`, and `outConceptId` MUST be non-NULL (`*outConceptId` cleared to `0` on entry).
- `desc->name` MUST be non-empty; `desc->allowedMeasureCount == 0 || desc->allowedMeasures != NULL`; `desc->paramCount == 0 || desc->params != NULL`.
- Every entry in `desc->allowedMeasures` MUST be non-zero, distinct, and already registered in `builder`.
- Each `desc->params[i].range` MUST satisfy `!isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max`, and all non-empty parameter names MUST be unique within the concept.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Concept registered and ID written to `*outConceptId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, empty/invalid `name`, NULL span with non-zero count, sentinel `0` or duplicate entry in `allowedMeasures`, invalid `OgmrRange`, or duplicate non-empty parameter name. |
| `OGMR_STATUS_NOT_FOUND` | A non-zero measure ID in `desc->allowedMeasures` is not registered in `builder`. |
| `OGMR_STATUS_ALREADY_EXISTS` | A concept with the same UTF-8 `desc->name` already exists in `builder`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed or Context concept ID space (`UINT32_MAX`) exhausted. |

#### `ogmrLexiconBuilderLoadJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderLoadJson(OgmrLexiconBuilder builder, uint32_t importCount, const OgmrLexicon* imports, OgmrStringView json, OgmrJsonError* outError);
```

Parses and validates a Lexicon JSON document (optionally importing `imports` first) and atomically replaces `builder` on success. Leaves `builder` untouched on failure and fills `*outError`.

**Preconditions**

- `builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).
- `importCount == 0 || imports != NULL`; every `imports[i]` MUST be non-NULL and belong to the same `OgmrContext` as `builder`.
- `json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | JSON parsed, validated, and atomically loaded into `builder`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, invalid `imports` span or NULL/cross-Context import handle, or invalid `json` view (`length > 0 && data == NULL`). |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON syntax, schema, reference, duplicate-name, range, or semantic validation error (`*outError` populated if non-NULL; `builder` unmodified). |
| `OGMR_STATUS_ALREADY_EXISTS` | Distinct-ID name collision across `imports` (`builder` unmodified). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed (`builder` unmodified). |

#### `ogmrLexiconBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderClear(OgmrLexiconBuilder builder);
```

Clears all staged measures, concepts, and conversions while keeping capacity and `OgmrContext` binding. Context IDs are never recycled and previously built lexicons stay unaffected.

**Preconditions**

- `builder` MUST be non-NULL.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Builder cleared for reuse. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrLexiconBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(OgmrLexiconBuilder builder, OgmrLexicon* outLexicon);
```

Validates global no-arbitrage (`prod(rate / (1 - loss)) <= 1` on every cycle) and compiles canonical optimal conversion routes into an immutable `OgmrLexicon`. Leaves `builder` intact.

**Preconditions**

- `builder` and `outLexicon` MUST be non-NULL (`*outLexicon` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immutable `OgmrLexicon` built and written to `*outLexicon`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outLexicon == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | An arbitrage cycle (`prod(rate / (1 - loss)) > 1`) exists in the conversion graph. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrLexiconBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);
```

Releases a single-owner mutable `OgmrLexiconBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrLexiconAddRef`

```c
OGMR_API void OGMR_CALL ogmrLexiconAddRef(OgmrLexicon lexicon);
```

Atomically increments the reference count of an immutable `OgmrLexicon` (`NULL`-safe no-op).

**Preconditions**

- `lexicon` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrLexiconRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);
```

Atomically decrements the reference count of an immutable `OgmrLexicon` (`NULL`-safe no-op; retained internally by dependent Patterns, Graphs, and Builders).

**Preconditions**

- `lexicon` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrLexiconFindMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindMeasure(OgmrLexicon lexicon, OgmrStringView name, OgmrMeasureId* outId);
```

Looks up a measure by UTF-8 `name` in `lexicon` and writes its Context-unique `OgmrMeasureId` to `*outId`.

**Preconditions**

- `lexicon` and `outId` MUST be non-NULL (`*outId` cleared to `0` on entry).
- `name` MUST be non-empty (`data != NULL`, resolved length `> 0`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Measure found and ID written to `*outId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`, `outId == NULL`, or empty/invalid `name`. |
| `OGMR_STATUS_NOT_FOUND` | No measure named `name` exists in `lexicon`. |

#### `ogmrLexiconFindConcept`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindConcept(OgmrLexicon lexicon, OgmrStringView name, OgmrConceptId* outId);
```

Looks up a concept by UTF-8 `name` in `lexicon` and writes its Context-unique `OgmrConceptId` to `*outId`.

**Preconditions**

- `lexicon` and `outId` MUST be non-NULL (`*outId` cleared to `0` on entry).
- `name` MUST be non-empty (`data != NULL`, resolved length `> 0`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Concept found and ID written to `*outId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`, `outId == NULL`, or empty/invalid `name`. |
| `OGMR_STATUS_NOT_FOUND` | No concept named `name` exists in `lexicon`. |

#### `ogmrLexiconGetMeasureCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrLexiconGetMeasureCount(OgmrLexicon lexicon);
```

Returns the number of measures in `lexicon`, or `0` if `lexicon == NULL`.

**Preconditions**

- `lexicon` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrLexiconGetMeasureAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetMeasureAt(OgmrLexicon lexicon, uint32_t index, OgmrMeasureInfo* outInfo);
```

Writes read-only metadata for the `index`-th measure (0-based, ascending by `OgmrMeasureId`) into `*outInfo`. Borrowed `outInfo->name` stays valid while `lexicon` is alive.

**Preconditions**

- `lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `index < ogmrLexiconGetMeasureCount(lexicon)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Measure metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`, `outInfo == NULL`, or `index` out of bounds. |

#### `ogmrLexiconGetMeasureInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetMeasureInfo(OgmrLexicon lexicon, OgmrMeasureId id, OgmrMeasureInfo* outInfo);
```

Writes read-only metadata for measure `id` into `*outInfo`. Borrowed `outInfo->name` stays valid while `lexicon` is alive.

**Preconditions**

- `lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `id != OGMR_MEASURE_ID_NONE`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Measure metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`, `outInfo == NULL`, or `id == OGMR_MEASURE_ID_NONE`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `id` is not present in `lexicon`. |

#### `ogmrLexiconGetConceptCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrLexiconGetConceptCount(OgmrLexicon lexicon);
```

Returns the number of concepts in `lexicon`, or `0` if `lexicon == NULL`.

**Preconditions**

- `lexicon` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrLexiconGetConceptAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConceptAt(OgmrLexicon lexicon, uint32_t index, OgmrConceptInfo* outInfo);
```

Writes metadata for the 0-based `index`-th concept (ascending by `OgmrConceptId`) into `*outInfo`. Borrowed views (`name`, `allowedMeasures`, `params`) live as long as `lexicon`.

**Preconditions**

- `lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `index < ogmrLexiconGetConceptCount(lexicon)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Concept metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`, `outInfo == NULL`, or `index` out of bounds. |

#### `ogmrLexiconGetConceptInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConceptInfo(OgmrLexicon lexicon, OgmrConceptId id, OgmrConceptInfo* outInfo);
```

Writes read-only metadata for concept `id` into `*outInfo`. Borrowed views stay valid while `lexicon` is alive.

**Preconditions**

- `lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `id != OGMR_CONCEPT_ID_NONE`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Concept metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`, `outInfo == NULL`, or `id == OGMR_CONCEPT_ID_NONE`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `id` is not present in `lexicon`. |

#### `ogmrLexiconGetConversionCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrLexiconGetConversionCount(OgmrLexicon lexicon);
```

Returns the number of raw directed conversion edges stored in `lexicon`, or `0` if `lexicon == NULL`.

**Preconditions**

- `lexicon` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrLexiconGetConversionAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConversionAt(OgmrLexicon lexicon, uint32_t index, OgmrConversionInfo* outInfo);
```

Writes read-only metadata for the `index`-th raw conversion edge (0-based) into `*outInfo`.

**Preconditions**

- `lexicon` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `index < ogmrLexiconGetConversionCount(lexicon)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Conversion edge metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`, `outInfo == NULL`, or `index` out of bounds. |

#### `ogmrLexiconGetConversionRoute`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConversionRoute(OgmrLexicon lexicon, OgmrMeasureId fromId, OgmrMeasureId toId, OgmrConversionRoute* outRoute);
```

Queries the compiled canonical optimal conversion route from `fromId` to `toId`. Unreachable pairs return `reachable == OGMR_FALSE`; self-routes return `hops == 0, rate == 1.0, retention == 1.0`.

**Preconditions**

- `lexicon` and `outRoute` MUST be non-NULL (`*outRoute` zero-initialized on entry).
- `fromId != OGMR_MEASURE_ID_NONE` and `toId != OGMR_MEASURE_ID_NONE`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Route summary written to `*outRoute` (`reachable` is `OGMR_TRUE` or `OGMR_FALSE`). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`, `outRoute == NULL`, or sentinel `0` measure ID. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `fromId` or `toId` is not present in `lexicon`. |

#### `ogmrLexiconDumpJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconDumpJson(OgmrLexicon lexicon, OgmrStringSinkFn sink, void* userdata);
```

Serializes `lexicon` to canonical UTF-8 JSON using its `OgmrContext` allocator, delivers it synchronously to `sink(userdata, text)`, and frees temporary buffers before returning.

**Preconditions**

- `lexicon` and `sink` MUST be non-NULL (`userdata` is forwarded uninterpreted to `sink`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Canonical JSON delivered synchronously to `sink`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` or `sink == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed while serializing JSON (`sink` not called). |

### Pattern Authoring, Inspection & Lifecycle (16)

#### `ogmrPatternBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderCreate(OgmrLexicon lexicon, OgmrPatternBuilder* outBuilder);
```

Creates an `OgmrPatternBuilder` bound to `lexicon`.

**Preconditions**

- `lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Pattern builder created. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` or `outBuilder == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrPatternBuilderAddNode`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(OgmrPatternBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);
```

Adds a node to `builder`, validating its measure against the concept whitelist and checking parameter arity, and writes its 1-based local `OgmrNodeId`.

**Preconditions**

- `builder`, `desc`, and `outNodeId` MUST be non-NULL (`*outNodeId` cleared to `0` on entry).
- `threshold` and `leak` MUST be finite and `>= 0.0`.
- If `conceptId == 0`: `measureId != 0` and `paramCount == 0`. If `conceptId != 0`: `paramCount == concept.paramCount`, all `params[i]` MUST be finite (clamped to `concept.params[i].range` on build), and `measureId` MUST satisfy the concept's `allowedMeasures` whitelist (`0` permitted iff `allowedMeasureCount == 1`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Node added and 1-based ID written to `*outNodeId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, missing measure when not uniquely auto-inheritable, measure excluded by concept whitelist, wrong `paramCount`, negative/non-finite `threshold` or `leak`, or non-finite concept `params[i]`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `measureId` or `conceptId` not found in the builder's `OgmrLexicon`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrPatternBuilderAddChannel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddChannel(OgmrPatternBuilder builder, const OgmrChannelDesc* desc);
```

Adds a directed internal channel `(fromNodeId -> toNodeId)` with `bandwidth >= 0.0` (`0.0` and `+INFINITY` both denote unbounded infinite capacity) and finite sub-Markovian `weight` in `[0.0, 1.0]`.

**Preconditions**

- `builder` and `desc` MUST be non-NULL; `fromNodeId != 0` and `toNodeId != 0`.
- `exitKind == OGMR_EXIT_KIND_NONE` iff source node has `conceptId == 0`; otherwise `FLOW`, `MATCH`, or `REST`.
- `weight` finite in `[0.0, 1.0]`; `bandwidth >= 0.0` (`0.0` and `+INFINITY` lower to infinite bandwidth; `< 0.0` or `NaN` rejected).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Internal channel added. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, sentinel `0` node ID, mismatched `exitKind`, invalid `weight`, or `bandwidth < 0` / `NaN`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | `fromNodeId` or `toNodeId` does not exist in `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrPatternBuilderLoadJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderLoadJson(OgmrPatternBuilder builder, OgmrStringView json, OgmrJsonError* outError);
```

Parses and validates a Pattern JSON document against `builder`'s bound `OgmrLexicon` and atomically replaces `builder` on success. Leaves `builder` untouched on failure and fills `*outError`.

**Preconditions**

- `builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).
- `json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | JSON parsed, validated, and atomically loaded into `builder`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or invalid `json` view (`length > 0 && data == NULL`). |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON syntax, schema, reference, duplicate-name, range, or semantic validation error (`*outError` populated if non-NULL; `builder` unmodified). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed (`builder` unmodified). |

#### `ogmrPatternBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderClear(OgmrPatternBuilder builder);
```

Clears all staged nodes and channels while keeping capacity and `OgmrLexicon` binding, restarting `OgmrNodeId` numbering at `1`. Previously built patterns and graphs stay unaffected.

**Preconditions**

- `builder` MUST be non-NULL.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Pattern builder cleared for reuse. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrPatternBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuild(OgmrPatternBuilder builder, OgmrPattern* outPattern);
```

Validates and compiles a reusable immutable `OgmrPattern` fragment for graph composition. Leaves `builder` intact.

**Preconditions**

- `builder` and `outPattern` MUST be non-NULL (`*outPattern` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immutable `OgmrPattern` compiled. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outPattern == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | Empty pattern, outgoing weight sum `> 1.0`, unreachable measure conversion, or non-contractive infinite-bandwidth cycle. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrPatternBuilderBuildGraph`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuildGraph(OgmrPatternBuilder builder, OgmrGraph* outGraph);
```

Compiles a standalone pattern directly into an executable `OgmrGraph`, validating weights, conversion reachability, zero-latency cycles, and at least one automatic `IN` entry. Leaves `builder` intact.

**Preconditions**

- `builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Executable `OgmrGraph` compiled. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outGraph == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | Missing automatic `IN` entry, outgoing weight sum `> 1.0`, unreachable conversion, or non-contractive infinite-bandwidth cycle. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrPatternBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder);
```

Releases a single-owner mutable `OgmrPatternBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrPatternAddRef`

```c
OGMR_API void OGMR_CALL ogmrPatternAddRef(OgmrPattern pattern);
```

Atomically increments the reference count of an immutable `OgmrPattern` (`NULL`-safe no-op).

**Preconditions**

- `pattern` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrPatternRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternRelease(OgmrPattern pattern);
```

Atomically decrements the reference count of an immutable `OgmrPattern` (`NULL`-safe no-op; retained internally by dependent GraphBuilders).

**Preconditions**

- `pattern` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrPatternGetNodeCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrPatternGetNodeCount(OgmrPattern pattern);
```

Returns the number of nodes in `pattern`, or `0` if `pattern == NULL`.

**Preconditions**

- `pattern` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrPatternGetNodeAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternGetNodeAt(OgmrPattern pattern, uint32_t index, OgmrNodeInfo* outInfo);
```

Writes read-only metadata for the `index`-th node (0-based, `id = index + 1`) into `*outInfo`. Borrowed `outInfo->params` stays valid while `pattern` is alive.

**Preconditions**

- `pattern` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `index < ogmrPatternGetNodeCount(pattern)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Node metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `pattern == NULL`, `outInfo == NULL`, or `index` out of bounds. |

#### `ogmrPatternGetNodeInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternGetNodeInfo(OgmrPattern pattern, OgmrNodeId nodeId, OgmrNodeInfo* outInfo);
```

Writes read-only metadata for 1-based `nodeId` into `*outInfo`. Borrowed `outInfo->params` stays valid while `pattern` is alive.

**Preconditions**

- `pattern` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `nodeId != OGMR_NODE_ID_NONE`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Node metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `pattern == NULL`, `outInfo == NULL`, or `nodeId == OGMR_NODE_ID_NONE`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `nodeId` exceeds `ogmrPatternGetNodeCount(pattern)`. |

#### `ogmrPatternGetChannelCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrPatternGetChannelCount(OgmrPattern pattern);
```

Returns the number of internal channels in `pattern`, or `0` if `pattern == NULL`.

**Preconditions**

- `pattern` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrPatternGetChannelAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternGetChannelAt(OgmrPattern pattern, uint32_t index, OgmrChannelInfo* outInfo);
```

Writes read-only metadata for the `index`-th internal channel (0-based) into `*outInfo`.

**Preconditions**

- `pattern` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `index < ogmrPatternGetChannelCount(pattern)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Channel metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `pattern == NULL`, `outInfo == NULL`, or `index` out of bounds. |

#### `ogmrPatternDumpJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternDumpJson(OgmrPattern pattern, OgmrStringSinkFn sink, void* userdata);
```

Serializes `pattern` to canonical UTF-8 JSON using its `OgmrContext` allocator, delivers it synchronously to `sink(userdata, text)`, and frees temporary buffers before returning.

**Preconditions**

- `pattern` and `sink` MUST be non-NULL (`userdata` is forwarded uninterpreted to `sink`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Canonical JSON delivered synchronously to `sink`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `pattern == NULL` or `sink == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed while serializing JSON (`sink` not called). |

### Graph Composition, Inspection & Lifecycle (11)

#### `ogmrGraphBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderCreate(OgmrLexicon lexicon, OgmrGraphBuilder* outBuilder);
```

Creates a single-owner mutable `OgmrGraphBuilder` targeting unified compiled `lexicon`.

**Preconditions**

- `lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Graph builder created. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` or `outBuilder == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrGraphBuilderAddInstance`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddInstance(OgmrGraphBuilder builder, OgmrPattern pattern, OgmrInstanceId* outInstanceId);
```

Instantiates `pattern` in `builder` and writes its 1-based `OgmrInstanceId`. All Measure and Concept IDs in `pattern` must share `builder`'s `OgmrContext` and target `OgmrLexicon`.

**Preconditions**

- `builder`, `pattern`, and `outInstanceId` MUST be non-NULL (`*outInstanceId` cleared to `0` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Pattern instantiated and ID written to `*outInstanceId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer or cross-Context `pattern`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | A Measure or Concept ID used by `pattern` is absent from `builder`'s target `OgmrLexicon`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrGraphBuilderAddChannel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddChannel(OgmrGraphBuilder builder, const OgmrGraphChannelDesc* desc);
```

Adds an inter-instance internal channel `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)` with `bandwidth >= 0.0` (`0.0` and `+INFINITY` denote infinite capacity) and `weight` in `[0.0, 1.0]`.

**Preconditions**

- `builder` and `desc` MUST be non-NULL; all four instance/node IDs MUST be non-zero.
- `exitKind`, `weight in [0, 1]`, and `bandwidth >= 0` (`0.0` == `+INFINITY`) follow the same rules as `ogmrPatternBuilderAddChannel`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Inter-instance channel added. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, sentinel `0` ID, mismatched `exitKind`, invalid `weight`, or `bandwidth < 0` / `NaN`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | Unknown instance ID or node ID within the referenced Pattern. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrGraphBuilderLoadJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderLoadJson(OgmrGraphBuilder builder, uint32_t patternCount, const OgmrNamedPattern* patterns, OgmrStringView json, OgmrJsonError* outError);
```

Parses and validates a Graph JSON document referencing `patterns` and atomically replaces `builder` on success. Leaves `builder` untouched on failure and fills `*outError` if non-NULL.

**Preconditions**

- `builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).
- `patternCount == 0 || patterns != NULL`; every `patterns[i]` MUST have a non-empty unique UTF-8 `name` and a non-NULL `pattern` from the same `OgmrContext`.
- `json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | JSON parsed, validated, and atomically loaded into `builder`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, invalid `patterns` span, empty/duplicate pattern name, NULL/cross-Context pattern handle, or invalid `json` view. |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON syntax, schema, reference, duplicate-name, range, or semantic validation error (`*outError` populated if non-NULL; `builder` unmodified). |
| `OGMR_STATUS_NOT_FOUND` | A Measure or Concept ID used by a referenced pattern is absent from `builder`'s target `OgmrLexicon` (`builder` unmodified). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed (`builder` unmodified). |

#### `ogmrGraphBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderClear(OgmrGraphBuilder builder);
```

Clears all staged instances and channels while keeping capacity and `OgmrLexicon` binding, restarting `OgmrInstanceId` numbering at `1`. Previously built graphs stay unaffected.

**Preconditions**

- `builder` MUST be non-NULL.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Graph builder cleared for reuse. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrGraphBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderBuild(OgmrGraphBuilder builder, OgmrGraph* outGraph);
```

Flattens instances and channels into an executable `OgmrGraph` with unified node topology, validating weights, reachability, at least one automatic `IN` entry, and zero-latency cycles. Leaves `builder` intact.

**Preconditions**

- `builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Executable `OgmrGraph` compiled. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outGraph == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | No instances, missing automatic `IN` entry, combined weight sum `> 1.0`, unreachable cross-instance conversion, or non-contractive infinite-bandwidth cycle. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrGraphBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphBuilderRelease(OgmrGraphBuilder builder);
```

Releases a single-owner mutable `OgmrGraphBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrGraphAddRef`

```c
OGMR_API void OGMR_CALL ogmrGraphAddRef(OgmrGraph graph);
```

Atomically increments the reference count of an immutable `OgmrGraph` (`NULL`-safe no-op).

**Preconditions**

- `graph` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrGraphRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);
```

Atomically decrements the reference count of an immutable `OgmrGraph` (`NULL`-safe no-op; retained internally by active Executions).

**Preconditions**

- `graph` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrGraphGetEntryCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetEntryCount(OgmrGraph graph);
```

Returns the number of canonical automatic `IN` entries in `graph`, or `0` if `graph == NULL`.

**Preconditions**

- `graph` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrGraphGetEntryAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetEntryAt(OgmrGraph graph, uint32_t index, OgmrGraphEntryInfo* outInfo);
```

Writes read-only metadata (`measureId` and Core-derived `topologyBandwidth`) for the `index`-th canonical automatic `IN` entry (0-based, in canonical opening order) into `*outInfo`.

**Preconditions**

- `graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `index < ogmrGraphGetEntryCount(graph)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Automatic IN entry metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`, `outInfo == NULL`, or `index` out of bounds. |

### Stateless Adapter Building & Lifecycle (15)

#### `ogmrAdapterBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderCreate(OgmrContext context, OgmrAdapterBuilder* outBuilder);
```

Creates a single-owner mutable `OgmrAdapterBuilder` associated with `context` (all callbacks initialized to `NULL`).

**Preconditions**

- `context` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Adapter builder created. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `outBuilder == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrAdapterBuilderSetInChannelOpen`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelOpen(OgmrAdapterBuilder builder, OgmrInChannelOpenFn fn);
```

Configures or clears (`NULL` = default `+INFINITY` bandwidth, `outLocus = inLocus`, stay open) the optional `inChannelOpen` callback on `builder`.

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` for default open behavior).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetInChannelStep`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelStep(OgmrAdapterBuilder builder, OgmrInChannelStepFn fn);
```

Configures or clears (`NULL`) the required `inChannelStep` callback on `builder`.

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to clear).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetInChannelClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelClose(OgmrAdapterBuilder builder, OgmrInChannelCloseFn fn);
```

Configures or clears (`NULL` = no-op) the optional `inChannelClose` callback on `builder`.

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to ignore IN close events).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetOutChannelOpen`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelOpen(OgmrAdapterBuilder builder, OgmrOutChannelOpenFn fn);
```

Configures or clears (`NULL`) the required `outChannelOpen` callback on `builder` (invoked only for `OUT(concept)` with `conceptId != 0`).

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to clear).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetOutChannelPulse`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelPulse(OgmrAdapterBuilder builder, OgmrOutChannelPulseFn fn);
```

Configures or clears (`NULL`) the required `outChannelPulse` callback on `builder` (handles instantaneous `PULSE` with `B_eff == +INFINITY` and discrete `OUT(NONE)`).

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to clear).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetOutChannelStream`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelStream(OgmrAdapterBuilder builder, OgmrOutChannelStreamFn fn);
```

Configures or clears (`NULL`) the required `outChannelStream` callback on `builder` (handles `CONTINUOUS`, `PULSE` with finite `B_eff`, and coalesced continuous `OUT(NONE)`).

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to clear).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetOutChannelClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelClose(OgmrAdapterBuilder builder, OgmrOutChannelCloseFn fn);
```

Configures or clears (`NULL`) the required `outChannelClose` callback on `builder` (paired 1:1 with `outChannelOpen` under natural termination and cancellation; `ogmrExecutionRelease` skips callbacks; never called for `OUT(NONE)`).

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to clear).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetMergeLoci`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetMergeLoci(OgmrAdapterBuilder builder, OgmrMergeLociFn fn);
```

Configures or clears (`NULL` = maximum-weight fallback) the optional N-ary `mergeLoci` callback on `builder`.

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` for default max-weight fallback).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetDiagnostic`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetDiagnostic(OgmrAdapterBuilder builder, OgmrDiagnosticFn fn);
```

Configures or clears (`NULL`) the optional runtime clamping and activation-limit `diagnostic` callback on `builder`.

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to disable diagnostics).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderClear(OgmrAdapterBuilder builder);
```

Clears all configured callbacks on `builder` back to `NULL` while retaining its `OgmrContext` binding. Previously built `OgmrAdapter` handles are unaffected.

**Preconditions**

- `builder` MUST be non-NULL.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Adapter builder cleared for reuse. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderBuild(OgmrAdapterBuilder builder, OgmrAdapter* outAdapter);
```

Validates that `inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, and `outChannelClose` are set and compiles a stateless immutable `OgmrAdapter` reusable across Executions and worlds. Leaves `builder` intact.

**Preconditions**

- `builder` and `outAdapter` MUST be non-NULL (`*outAdapter` cleared to `NULL` on entry).
- `inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, and `outChannelClose` MUST be configured (`inChannelOpen`, `inChannelClose`, `mergeLoci`, and `diagnostic` are optional).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immutable stateless `OgmrAdapter` compiled and written to `*outAdapter`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outAdapter == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | One or more required callbacks (`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`) is `NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrAdapterBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrAdapterBuilderRelease(OgmrAdapterBuilder builder);
```

Releases a single-owner mutable `OgmrAdapterBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrAdapterAddRef`

```c
OGMR_API void OGMR_CALL ogmrAdapterAddRef(OgmrAdapter adapter);
```

Atomically increments the reference count of a stateless immutable `OgmrAdapter` (`NULL`-safe no-op).

**Preconditions**

- `adapter` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrAdapterRelease`

```c
OGMR_API void OGMR_CALL ogmrAdapterRelease(OgmrAdapter adapter);
```

Atomically decrements the reference count of a stateless immutable `OgmrAdapter` (`NULL`-safe no-op; retained internally by active Executions).

**Preconditions**

- `adapter` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

### Scoped Callback Context Actions (11)

#### `ogmrChannelOpenContextSetBandwidth`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextSetBandwidth(OgmrChannelOpenContext context, double bandwidth);
```

Sets the effective boundary bandwidth `B_eff` on an opening `IN` or `OUT(concept)` channel (last write wins; default `+INFINITY`; explicit `0.0` holds buffer sealed). Values `< 0.0`, `-INFINITY`, or `NaN` clamp to `0.0` with `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED`.

**Preconditions**

- `context` MUST be the live token of an active `inChannelOpen` or `outChannelOpen` invocation.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Effective bandwidth recorded (clamped to `0.0` if `< 0.0`, `-INFINITY`, or `NaN`). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `inChannelOpen` / `outChannelOpen` scope. |

#### `ogmrChannelOpenContextSetOutLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextSetOutLocus(OgmrChannelOpenContext context, OgmrBytesView outLocus);
```

Initializes the persistent world-owned `outLocus` inside `inChannelOpen` or `outChannelOpen` (copied immediately; last write wins), isolated from `inLocus`.

**Preconditions**

- `context` MUST be the live token of an active `inChannelOpen` or `outChannelOpen` invocation.
- `outLocus.size == 0 || outLocus.data != NULL`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Initial persistent `outLocus` recorded. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `outLocus.size > 0 && outLocus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `inChannelOpen` / `outChannelOpen` scope. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

#### `ogmrChannelOpenContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextClose(OgmrChannelOpenContext context);
```

Requests immediate closure of the opening channel with `OGMR_CLOSE_REASON_BY_WORLD`. On `inChannelOpen`, skips stepping and delivers `inChannelClose`; on `outChannelOpen`, skips stepping, routes arriving measure to `REST` preserving `flowKind`, and delivers `outChannelClose`.

**Preconditions**

- `context` MUST be the live token of an active `inChannelOpen` or `outChannelOpen` invocation.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immediate close scheduled. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `inChannelOpen` / `outChannelOpen` scope. |

#### `ogmrInChannelContextSupply`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextSupply(OgmrInChannelContext context, double amount);
```

Submits continuous external supply measure on an `IN` channel during `inChannelStep` (last write wins; default `0.0`). Values `< 0.0`, non-finite, or `> budget` clamp to `[0.0, budget]` with `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED`.

**Preconditions**

- `context` MUST be the live token of an active `inChannelStep` invocation.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Supply amount recorded (clamped to `[0.0, budget]` if out of range or non-finite). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `inChannelStep` scope. |

#### `ogmrInChannelContextSetOutLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextSetOutLocus(OgmrInChannelContext context, OgmrBytesView outLocus);
```

Updates the persistent world-owned `outLocus` inside `inChannelStep` (copied immediately; last write wins), isolated from `inLocus` and propagated on emitted tokens.

**Preconditions**

- `context` MUST be the live token of an active `inChannelStep` invocation.
- `outLocus.size == 0 || outLocus.data != NULL`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Persistent `outLocus` updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `outLocus.size > 0 && outLocus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `inChannelStep` scope. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

#### `ogmrInChannelContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextClose(OgmrInChannelContext context);
```

Schedules `IN` channel closure at the end of `inChannelStep` and delivers optional `inChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`.

**Preconditions**

- `context` MUST be the live token of an active `inChannelStep` invocation.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Close scheduled for end of step. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `inChannelStep` scope. |

#### `ogmrOutChannelContextConsume`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextConsume(OgmrOutChannelContext context, double amount);
```

Records external consumption drawn from `budget` on an `OUT(concept)` channel during `outChannelPulse` or `outChannelStream` (last write wins; default `0.0`). Values `< 0.0`, non-finite, or `> budget` clamp to `[0.0, budget]` with `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED`.

**Preconditions**

- `context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)` (`NULL` is passed on read-only `OUT(NONE)`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Consumed amount recorded (clamped to `[0.0, budget]` if out of range or non-finite). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` (including read-only `OUT(NONE)` invocations). |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `outChannelPulse` / `outChannelStream` scope. |

#### `ogmrOutChannelContextAddMatch`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextAddMatch(OgmrOutChannelContext context, OgmrBytesView hitLocus, double gain);
```

Appends a target coupling share (`gain >= 0.0`) on an `OUT(concept)` `outChannelPulse` or `outChannelStream` call, applied to the unconsumed residual pool (plus unsealed remainder on close); gains summing above `1.0` normalize proportionally with `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`.

**Preconditions**

- `context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`.
- `hitLocus.size == 0 || hitLocus.data != NULL`; `gain` finite and `>= 0.0`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Match entry appended. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`, invalid `hitLocus`, or `gain` is `NaN`, `+-INFINITY`, or `< 0.0`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `outChannelPulse` / `outChannelStream` scope. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to append match entry. |

#### `ogmrOutChannelContextSetOutLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextSetOutLocus(OgmrOutChannelContext context, OgmrBytesView outLocus);
```

Updates the persistent world-owned `outLocus` inside `outChannelPulse` or `outChannelStream` on `OUT(concept)` (copied immediately; last write wins), isolated from `inLocus` and carried on subsequent callbacks and downstream exits.

**Preconditions**

- `context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`.
- `outLocus.size == 0 || outLocus.data != NULL`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Persistent `outLocus` updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `outLocus.size > 0 && outLocus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `outChannelPulse` / `outChannelStream` scope. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

#### `ogmrOutChannelContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextClose(OgmrOutChannelContext context);
```

During `outChannelStream`, schedules channel closure at the end of the step, unsealing buffered remainder `q_after` into the `MATCH`/`REST` pool (`PULSE` origin) and delivering `outChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`. During `outChannelPulse`, performs a pure no-op returning `OGMR_STATUS_OK` (pulse channels always close with `OGMR_CLOSE_REASON_DEPLETED`).

**Preconditions**

- `context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Close scheduled (`outChannelStream`) or no-op accepted (`outChannelPulse`). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` (including read-only `OUT(NONE)` invocations). |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `outChannelPulse` / `outChannelStream` scope. |

#### `ogmrLocusSinkWrite`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);
```

Copies a merged locus payload into an active `OgmrLocusSink` during `mergeLoci` (last write wins; ignored if `mergeLoci` returns `OGMR_FALSE`).

**Preconditions**

- `sink` MUST be the live non-NULL token of an active `mergeLoci` invocation.
- `locus.size == 0 || locus.data != NULL`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Locus written to sink. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `sink == NULL` or `locus.size > 0 && locus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Called outside active `mergeLoci` scope. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

### Execution Lifecycle (5)

#### `ogmrExecutionCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCreate(OgmrGraph graph, OgmrAdapter adapter, const OgmrExecutionDesc* desc, OgmrExecution* outExecution);
```

Creates an `ACTIVE` `OgmrExecution` binding `graph` and `adapter` (copying `*desc` and `initialLocus` bytes). Invokes no Adapter callbacks; automatic `IN` channels open on the first step.

**Preconditions**

- `graph`, `adapter`, and `outExecution` MUST be non-NULL (`*outExecution` cleared to `NULL` on entry), and `graph` and `adapter` MUST belong to the same `OgmrContext`.
- `desc` may be `NULL` (empty `initialLocus`, `sourceTag = 0`, `OGMR_STEP_MODE_FIXED`); if non-NULL, `initialLocus` and `stepMode` MUST be valid.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Active Execution created and written to `*outExecution`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL required pointer, cross-Context `graph` / `adapter`, invalid `initialLocus`, or unknown `stepMode`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrExecutionStep`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionStep(OgmrExecution execution, double dTau, void* userdata);
```

Advances an `ACTIVE` Execution by `dTau >= 0.0` (`0.0` runs an instantaneous pulse step without draining finite channels), forwarding `userdata` to every Adapter callback invoked during the call.

**Preconditions**

- `execution != NULL`, `execution` is `OGMR_EXECUTION_STATE_ACTIVE`, and `dTau` is finite and `>= 0.0`.
- `userdata` is forwarded uninterpreted to Adapter callbacks and only needs to remain valid during this call.
- MUST NOT be called reentrantly from inside an Adapter callback executing on `execution`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Step completed cleanly (Execution may now be `ACTIVE` or `FINISHED`). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `execution == NULL`, or `dTau` is `NaN`, negative, or infinite. |
| `OGMR_STATUS_INVALID_STATE` | `execution` has already reached `FINISHED` or `CANCELLED`. |
| `OGMR_STATUS_REENTRANT_CALL` | Invoked from inside an Adapter callback executing on `execution`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed during step. Core pre-reserves IN-step token staging before dispatching IN callbacks. If OOM occurs after one or more Adapter callbacks have already executed, those world side effects are not rolled back, and the Execution remains valid and ACTIVE for inspection, retry, or `ogmrExecutionCancel`. |

#### `ogmrExecutionCancel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCancel(OgmrExecution execution, void* userdata);
```

Cancels an `ACTIVE` Execution, delivering `inChannelClose` / `outChannelClose` with `OGMR_CLOSE_REASON_CANCELLED` and `userdata` to all open `IN` and `OUT(concept)` channels (without stepping or cascading) and transitioning to `CANCELLED`.

**Preconditions**

- `execution != NULL` and `execution` is `OGMR_EXECUTION_STATE_ACTIVE`.
- `userdata` is forwarded uninterpreted to `inChannelClose` / `outChannelClose` callbacks for the duration of this call.
- MUST NOT be called reentrantly from inside an Adapter callback executing on `execution`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | All open channels closed with `CANCELLED` and Execution transitioned to `CANCELLED`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `execution == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | `execution` has already reached `FINISHED` or `CANCELLED`. |
| `OGMR_STATUS_REENTRANT_CALL` | Invoked from inside an Adapter callback executing on `execution`. |

#### `ogmrExecutionGetState`

```c
OGMR_API OgmrExecutionState OGMR_CALL ogmrExecutionGetState(OgmrExecution execution);
```

Returns `OGMR_EXECUTION_STATE_FINISHED` (`0`) for `NULL` or naturally drained Executions, `OGMR_EXECUTION_STATE_ACTIVE` (`1`), or `OGMR_EXECUTION_STATE_CANCELLED` (`2`).

**Preconditions**

- `execution` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrExecutionRelease`

```c
OGMR_API void OGMR_CALL ogmrExecutionRelease(OgmrExecution execution);
```

Destroys `execution` (`NULL`-safe no-op) without invoking Adapter callbacks. Call `ogmrExecutionCancel` beforehand if open channels require close notifications.

**Preconditions**

- `execution` may be `NULL`; MUST NOT be called from inside an Adapter callback executing on `execution` (if violated, Core treats the call as a no-op leaving `execution` intact).

**Return**: Non-`OgmrStatus` function (see prototype and description above).

---

## 7. Minimal C11 Usage Example

Self-contained C11 example covering context creation, lexicon registration, two-node graph compilation, stateless adapter setup, a single-step execution loop, and cleanup.

```c
#include <ogmr/ogmr.h>

static void on_in_channel_step(void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ctx) {
    (void)ud; (void)info;
    ogmrInChannelContextSupply(ctx, 100.0); /* supply 100 units into the continuous IN stream */
    ogmrInChannelContextClose(ctx);         /* and close IN */
}

static void on_out_channel_open(void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
    (void)ud; (void)info; (void)ctx;
    /* Optional: inspect info->flowKind (CONTINUOUS vs PULSE) and configure B_eff or outLocus */
}

static void on_out_channel_pulse(void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* discrete read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void on_out_channel_stream(void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* continuous read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void on_out_channel_close(void* ud, const OgmrOutChannelCloseInfo* info) {
    (void)ud; (void)info; /* revert reversible modulations using info->channelId / info->outLocus */
}

void run_example(void) {
    OgmrContext ctx = NULL;
    OgmrLexiconBuilder lb = NULL;
    OgmrLexicon lex = NULL;
    OgmrPatternBuilder pb = NULL;
    OgmrGraph graph = NULL;
    OgmrAdapterBuilder ab = NULL;
    OgmrAdapter adapter = NULL;
    OgmrExecution exec = NULL;

    if (ogmrContextCreate(NULL, &ctx) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrLexiconBuilderCreate(ctx, &lb) != OGMR_STATUS_OK) goto cleanup;
    OgmrMeasureId mMana = 0;
    if (ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ "mana", OGMR_STRLEN }, &mMana) != OGMR_STATUS_OK) goto cleanup;

    OgmrConceptDesc cDesc = { { "burn", OGMR_STRLEN }, 1, 0, &mMana, NULL };
    OgmrConceptId cBurn = 0;
    if (ogmrLexiconBuilderAddConcept(lb, &cDesc, &cBurn) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrLexiconBuilderBuild(lb, &lex) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrPatternBuilderCreate(lex, &pb) != OGMR_STATUS_OK) goto cleanup;
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    if (ogmrPatternBuilderAddNode(pb, &inDesc, &nIn) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrPatternBuilderAddNode(pb, &burnDesc, &nBurn) != OGMR_STATUS_OK) goto cleanup;

    /* bandwidth = 0.0 lowers to infinite (+INFINITY) capacity */
    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, 0.0 };
    if (ogmrPatternBuilderAddChannel(pb, &edge) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrPatternBuilderBuildGraph(pb, &graph) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrAdapterBuilderCreate(ctx, &ab) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetInChannelStep(ab, on_in_channel_step) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelOpen(ab, on_out_channel_open) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelPulse(ab, on_out_channel_pulse) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelStream(ab, on_out_channel_stream) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelClose(ab, on_out_channel_close) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderBuild(ab, &adapter) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrExecutionCreate(graph, adapter, NULL, &exec) != OGMR_STATUS_OK) goto cleanup;
    while (ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE) {
        if (ogmrExecutionStep(exec, 1.0 / 60.0, NULL) != OGMR_STATUS_OK) {
            break; /* stop cleanly on OOM or error instead of spinning */
        }
    }

cleanup:
    ogmrExecutionRelease(exec);
    ogmrAdapterRelease(adapter);
    ogmrAdapterBuilderRelease(ab);
    ogmrGraphRelease(graph);
    ogmrPatternBuilderRelease(pb);
    ogmrLexiconRelease(lex);
    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
}
```

---

## 8. Formal Verification and ABI TCB

All `84` exported C11 functions, 13 callback signatures, 8 enum widths, and 29 struct layouts are checked by Lean 4 and C11 `_Static_assert`, with `20` audited ABI and host boundary obligations.

- [Tier 3 C11 ABI TCB Inventory → verification.md#tcb-tier3](verification.md#tcb-tier3)
- [Per-Function Proof & TCB Matrix → verification.md#backing-capi](verification.md#backing-capi)

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`).*
