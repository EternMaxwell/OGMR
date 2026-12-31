# OGMR C11 API and Binary ABI Reference (v1.0)

> Tier 3 — `native/include/ogmr/ogmr.h` Reference and 64-Bit Standard-Layout ABI

This document specifies [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (spec baseline `v1.0`): 12 opaque handles, 5 value IDs, 15 callback typedefs, 11 4-byte enums, 33 64-bit standard-layout structs, and 89 exported functions.

See [theory.md](theory.md) for continuous theory, [runtime.md](runtime.md) for runtime semantics, [interface.md](interface.md) for the abstract interface, and [verification.md](verification.md) for ABI proofs and TCB obligations.

## Table of Contents

- [1. Header Conventions, General Contracts, and Custom Allocator](#1-header-conventions-general-contracts-and-custom-allocator)
- [2. Opaque Handles, Value Identifiers, and Callback Typedefs](#2-opaque-handles-value-identifiers-and-callback-typedefs)
- [3. Scoped Callback Contexts and C11 Clamping Delta](#3-scoped-callback-contexts-and-c11-clamping-delta)
- [4. Enumerations (11 `*_FORCE32` 4-Byte Enums)](#4-enumerations-11-_force32-4-byte-enums)
- [5. Standard-Layout Structs and 64-Bit ABI (33 Structs)](#5-standard-layout-structs-and-64-bit-abi-33-structs)
- [6. Exported C11 Functions (89 Functions)](#6-exported-c11-functions-89-functions)
- [7. Minimal C11 Usage Example](#7-minimal-c11-usage-example)
- [8. Formal Verification and ABI TCB](#8-formal-verification-and-abi-tcb)

---

## 1. Header Conventions, General Contracts, and Custom Allocator

- **Version Macros**: `OGMR_VERSION_MAJOR = 1` and `OGMR_VERSION_MINOR = 0` lock the C11 header to specification baseline `v1.0`. `OGMR_VERSION_PATCH` is an independent 12-bit (`0..4095`) native implementation patch counter starting at `0` for bug fixes and optimizations without changing protocol semantics or binary ABI. `OGMR_MAKE_VERSION(major, minor, patch)` packs `(major:10 | minor:10 | patch:12)` into a `uint32_t` (`OGMR_VERSION`). Freestanding C11 `_Static_assert` checks macro values, enum widths and values, and 64-bit struct `sizeof`/`alignof`/`offsetof`; typed function-pointer assignments check exported-function and callback signature compatibility.
- **Linkage & Calling Convention**: Every exported function uses `OGMR_API <ret> OGMR_CALL <name>(...)`, and every callback function pointer uses `OGMR_CALL`. `OGMR_API` selects static linkage (`OGMR_STATIC`), Windows DLL import/export (`__declspec(dllimport)` / `__declspec(dllexport)` via `OGMR_EXPORTS`), or ELF/Mach-O default symbol visibility; `OGMR_CALL` selects `__cdecl` on Windows/Cygwin and the default C ABI elsewhere. Natural platform struct packing is required (do not include `ogmr.h` under `#pragma pack(1)`).
- **Scalar Sentinels**: `OgmrBool` is a 4-byte `uint32_t` (`OGMR_FALSE = 0`, `OGMR_TRUE = 1`); `OGMR_STRLEN = SIZE_MAX` instructs `OgmrStringView` to measure a NUL-terminated C string via `strlen`; all five value ID types use `0` (`OGMR_*_ID_NONE`) as their absence sentinel (`OgmrChannelId` is 64-bit `uint64_t`).

```c
#define OGMR_VERSION_MAJOR 1u
#define OGMR_VERSION_MINOR 0u
#define OGMR_VERSION_PATCH 0u
#define OGMR_MAKE_VERSION(major, minor, patch) \
    ((((uint32_t)(major) & 0x3FFu) << 22) | (((uint32_t)(minor) & 0x3FFu) << 12) | ((uint32_t)(patch) & 0xFFFu))
#define OGMR_VERSION OGMR_MAKE_VERSION(OGMR_VERSION_MAJOR, OGMR_VERSION_MINOR, OGMR_VERSION_PATCH)

#ifndef OGMR_API
#  if defined(OGMR_STATIC)
#    define OGMR_API
#  elif defined(_WIN32) || defined(__CYGWIN__)
#    if defined(OGMR_EXPORTS)
#      define OGMR_API __declspec(dllexport)
#    else
#      define OGMR_API __declspec(dllimport)
#    endif
#  elif (defined(__GNUC__) && __GNUC__ >= 4) || defined(__clang__)
#    define OGMR_API __attribute__((visibility("default")))
#  else
#    define OGMR_API
#  endif
#endif

#ifndef OGMR_CALL
#  if defined(_WIN32) || defined(__CYGWIN__)
#    define OGMR_CALL __cdecl
#  else
#    define OGMR_CALL
#  endif
#endif

typedef uint32_t OgmrBool;
#define OGMR_FALSE  ((OgmrBool)0u)
#define OGMR_TRUE   ((OgmrBool)1u)
#define OGMR_STRLEN SIZE_MAX
```

### 1.1 General ABI Contracts

- **Output-Pointer Entry Clearing**: Every function accepting a non-NULL output handle, value ID, or output struct pointer (`out*`, including `*Info`, `OgmrConversionRoute`, `OgmrJsonError`, and `OgmrValidationError`) clears or zero-initializes it on entry (`NULL`, `0` / `OGMR_*_ID_NONE`, or all-zero fields) before validating other arguments.
- **NULL-Safe AddRef/Release & Order Independence**: All `ogmr*AddRef` and `ogmr*Release` functions accept `NULL` as a safe no-op. Shared immutable handles (`OgmrContext`, `OgmrLexicon`, `OgmrGraph`, `OgmrAdapter`) use internal atomic reference counting, are retained internally by dependent objects, and may be released in any order. Once a handle's last reference is released (or a single-owner builder or `OgmrExecution` is passed to `ogmr*Release`), its usable lifetime ends and the pointer MUST NOT be passed to any API function (for example, `ogmrExecutionGetState` accepts `NULL` or a live `OgmrExecution`, never a released handle).
- **16-Byte Locus Alignment**: Every non-empty `OgmrBytesView.data` passed by Core to an Adapter callback is aligned to at least `max(16, alignof(max_align_t))` bytes (16 bytes on 64-bit platforms; `data == NULL` when `size == 0`). This satisfies C11 alignment requirements for standard-layout structs; host code remains responsible for effective-type, representation, and lifetime rules.
- **Count-Before-Pointer Spans**: All array spans follow the count-before-pointer convention (`count`, `ptr`), requiring `count == 0 || ptr != NULL`.
- **Concurrency & Thread-Safety Model**: Shared immutable handles (`OgmrContext`, `OgmrLexicon`, `OgmrGraph`, `OgmrAdapter`) are thread-safe for concurrent reads without external locks (`OgmrAdapter` is stateless; world userdata is supplied per Step/Cancel call). Single-owner mutable builders (`OgmrLexiconBuilder`, `OgmrGraphBuilder`, `OgmrAdapterBuilder`) and each `OgmrExecution` require external synchronization if accessed across threads. World `void* userdata` passed to `ogmrExecutionStep` or `ogmrExecutionCancel` need only remain valid for the duration of that single call.
- **Borrowed Query & Sink View Lifetimes**: Read-only query outputs (`*Info` structs containing `OgmrStringView`, `const OgmrMeasureId*`, `const OgmrParamDesc*`, `const double*`, or the borrowed child `OgmrGraph` handle in `OgmrInstanceInfo.graph`) perform no heap allocation and remain valid and thread-safe while the queried `OgmrLexicon` or `OgmrGraph` handle stays alive (call `ogmrGraphAddRef` to retain a borrowed child `OgmrGraph` independently). Callback payload pointers and their embedded views (`inLocus`, `outLocus`, `locus`, `params`, `entries`) are borrowed only for the duration of the enclosing callback. UTF-8 slices passed to `OgmrStringSinkFn` by `ogmrLexiconDumpJson` or `ogmrGraphDumpJson` are valid only during that synchronous callback and are freed via the `OgmrContext` allocator before return.
- **Compile-Time Exact Validation & Single-Rounding Materialization**: Build-time validation and compilation (`ogmrLexiconBuilderBuild`, `ogmrGraphBuilderBuild`) run in exact rational arithmetic over the supplied IEEE-754 inputs. This covers sub-Markovian weight sums, no-arbitrage cycle checks, canonical APSP routes, parallel infinite-edge merging, zero-latency cycle contraction, and topology bandwidth solving. Outgoing `(node, exit)` binary64 weight sums in `(1, 1 + n * 2^-52]` (for example, `0.1 + 0.9`, whose exact IEEE-754 binary64 sum is `1 + 2^-55`) are accepted and lowered into Core IR via a deterministic water-filling projection that repeatedly decrements the largest current positive weight by 1 representable binary64 ULP, breaking equal-weight ties by smallest edge index, until the exact rational sum is `<= 1`, preserving strictly positive weights and exact authored weights in `OgmrGraph`. Finite positive `topologyBandwidth` values are materialized with a single round-to-nearest-even conversion clamped to `[DBL_TRUE_MIN, DBL_MAX]`.
- **Runtime IEEE-754 Binary64 ABI Boundary & Non-Creation**: Each `ogmrExecutionStep` terminates in bounded work (capped by `maxActivationsPerStep` and finite graph size), enforces non-creation, and commits post-callback state with zero heap allocation. All `double` inputs are evaluated at their exact IEEE-754 binary64 values, and downward-safe internal debits ensure total flows, consumptions, matches, residuals, and dissipations never exceed supplied measure. At the callback boundary, `budget` reports the downward-safe post-`FLOW` budget (capped at `DBL_MAX`) on `OUT(concept)`, coalesced or discrete dissipation on `OUT(NONE)`, and the `inChannelStep` ceiling on `IN` (`0.0` when `dTau == 0.0`, `+INFINITY` when unbounded `B_eff == +INFINITY` and `dTau > 0.0`, and for finite `B_eff` with `dTau > 0.0`, the downward-safe binary64 projection of the mathematical product `B_eff * dTau` saturated at `DBL_MAX` on finite overflow, e.g., `B_eff = DBL_MAX, dTau = 2.0` publishes `DBL_MAX`). For any `OUT(NONE)` output sink or `ogmrExecutionCancel` residual slot, values exceeding `DBL_MAX` drain in at most `16` finite `DBL_MAX` callbacks plus up to `4` representable residual parts (capped at `20` callbacks per sink per step or per cancelled slot, never emitting `INFINITY`); any excess above `16 * DBL_MAX` saturates in the authoritative internal ledger without further callback dispatch. Finite payouts (`<= DBL_MAX`) project downward (`<= exact`, within `<= 1 ULP`). Positive internal remainders below `DBL_TRUE_MIN` (`2^-1074`) are retained or omitted without emitting zero-valued callbacks on continuous `OUT(NONE)` flushes and `ogmrExecutionCancel` residual slots; on discrete `OUT(NONE)` spills, a positive sub-`DBL_TRUE_MIN` remainder projects downward to `0.0` at the C11 callback boundary.
- **Runtime Fixed-Width Precision & Analytical LIF Decay**: Runtime numerical arithmetic uses fixed-width, heap-free representations. Core reserves fallible staging storage before callback settlement and commits the resulting state with zero heap allocation (matching the `OGMR_STATUS_OUT_OF_MEMORY` contract). For LIF nodes with `leak > 0.0`, the C11 runtime evaluates analytical exponential decay `exp(-leak * dTau)` (and analytical exponential threshold crossing under `OGMR_STEP_MODE_EXACT_SUBSTEP`). Within its bounded relative exponent window, node accumulators, channel queues, and persistent buffers conserve remainders without creating measure or dropping positive balances as dust. Ultra-sparse sub-window remainders beyond that dynamic range (as well as deep cancellation or non-dyadic reconvergence) remain conservatively buffered for subsequent-tick drain with downward-safe rounding, preserving non-creation and causal capacity. See [verification.md#tcb-tier3](verification.md#tcb-tier3) for formal reference-model and TCB comparisons.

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
- `allocator.userdata` MUST outlive `OgmrContext` and every Lexicon, Graph, Adapter, Builder, and Execution derived from it (including temporary JSON parse/dump buffers).

---

## 2. Opaque Handles, Value Identifiers, and Callback Typedefs

### 2.1 Opaque Pointer Handles (12)

| Handle Type | Category | Role |
|---|---|---|
| `OgmrContext` | Shared Immutable & Root | Root handle owning allocator policy, activation and precision settings, and Context-global Measure/Concept ID allocation. |
| `OgmrLexicon` | Shared Immutable & Root | Compiled immutable arbitrage-free lexicon with precomputed canonical optimal conversion routes, supporting read-only queries and canonical JSON export. |
| `OgmrGraph` | Shared Immutable & Root | Compiled immutable flow graph G = (V, E) retaining its lossless authored surface, direct child subgraph instance DAG, node/channel provenance, and compiled Core IR (when entryCount >= 1); reusable in OgmrGraphBuilder for any entryCount >= 0, executable in ogmrExecutionCreate when entryCount >= 1, supporting read-only introspection and canonical flat JSON export. |
| `OgmrAdapter` | Shared Immutable & Root | Stateless immutable callback dispatch table (global fallbacks plus optional (locusTag, measureId, conceptId) specializations, strictFlags, classifyLocus, and unhandledLocusPolicy) reusable across Executions and worlds; world userdata is supplied per Step/Cancel call. |
| `OgmrLexiconBuilder` | Single-Owner Mutable | Lexicon builder supporting atomic diamond import, atomic LoadJson, Clear reuse, and intact-across-Build editing. |
| `OgmrGraphBuilder` | Single-Owner Mutable | Unified graph authoring and nested subgraph composition builder supporting direct nodes, child OgmrGraph instances, unified channels, atomic LoadJson, Clear reuse, structured GetLastError diagnostics, and compilation into OgmrGraph. |
| `OgmrAdapterBuilder` | Single-Owner Mutable | Stateless adapter builder supporting global callback setters, specialized IN/OUT/mergeLoci handlers, strictFlags, classifyLocus, unhandledLocusPolicy, Clear reuse, and intact-across-Build compilation into OgmrAdapter. |
| `OgmrExecution` | Single-Owner Mutable | Execution instance receiving per-call world userdata on Step/Cancel, with zero Adapter callbacks on Create/Release and per-Execution non-reentrancy. |
| `OgmrChannelOpenContext` | Scoped Callback Tokens | Stack-frame-scoped non-owning token valid only during an active inChannelOpen or outChannelOpen callback. |
| `OgmrInChannelContext` | Scoped Callback Tokens | Stack-frame-scoped non-owning token valid only during an active inChannelStep callback. |
| `OgmrOutChannelContext` | Scoped Callback Tokens | Stack-frame-scoped non-owning token valid only during an active outChannelPulse or outChannelStream callback on OUT(concept) (NULL on read-only OUT(NONE)). |
| `OgmrLocusSink` | Scoped Callback Tokens | Stack-frame-scoped non-owning write sink valid only during an active mergeLoci callback. |

### 2.2 Value Identifier Types (5)

| Type | Underlying C Type | Role |
|---|---|---|
| `OgmrMeasureId` | `uint32_t` | Context-global monotonic measure identifier (0 = OGMR_MEASURE_ID_NONE). |
| `OgmrConceptId` | `uint32_t` | Context-global monotonic concept identifier (0 = OGMR_CONCEPT_ID_NONE). |
| `OgmrNodeId` | `uint32_t` | 1-based local node identifier within an OgmrGraph or OgmrGraphBuilder (0 = OGMR_NODE_ID_NONE). |
| `OgmrInstanceId` | `uint32_t` | 1-based local child subgraph instance identifier within an OgmrGraph or OgmrGraphBuilder (0 = OGMR_INSTANCE_ID_NONE). |
| `OgmrChannelId` | `uint64_t` | 1-based monotonic per-Execution channel correlation key (0 = OGMR_CHANNEL_ID_NONE). |

### 2.3 Callback Typedefs (15)

#### `OgmrAllocateFn`

```c
typedef void* (OGMR_CALL *OgmrAllocateFn)(void* userdata, size_t size, size_t alignment);
```

Custom allocator callback (required when OgmrContextDesc.allocator is non-NULL). Allocates at least size bytes (never 0) aligned to non-zero power-of-two alignment (size need not be a multiple of alignment), returning NULL on failure; userdata must outlive OgmrContext and all derived objects.

#### `OgmrReallocateFn`

```c
typedef void* (OGMR_CALL *OgmrReallocateFn)(void* userdata, void* ptr, size_t oldSize, size_t newSize, size_t alignment);
```

Custom allocator callback (required when OgmrContextDesc.allocator is non-NULL). Resizes non-NULL ptr from oldSize to non-zero newSize with the original power-of-two alignment, returning the new pointer or NULL on failure while leaving ptr untouched; userdata must outlive OgmrContext and all derived objects.

#### `OgmrDeallocateFn`

```c
typedef void (OGMR_CALL *OgmrDeallocateFn)(void* userdata, void* ptr, size_t size, size_t alignment);
```

Custom allocator callback (required when OgmrContextDesc.allocator is non-NULL). Frees non-NULL ptr previously allocated with (size, alignment); Core never passes NULL; userdata must outlive OgmrContext and all derived objects.

#### `OgmrInChannelOpenFn`

```c
typedef void (OGMR_CALL *OgmrInChannelOpenFn)(void* userdata, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext context);
```

Optional Adapter callback (NULL defaults to +INFINITY bandwidth, outLocus = inLocus, and remaining open). Invoked once per automatic IN entry on the first step to configure B_eff, initial outLocus, or immediate close via context; info, its borrowed inLocus view, and context are valid only during the call, and userdata is the per-call ogmrExecutionStep pointer.

#### `OgmrInChannelStepFn`

```c
typedef void (OGMR_CALL *OgmrInChannelStepFn)(void* userdata, const OgmrInChannelStepInfo* info, OgmrInChannelContext context);
```

IN supply callback (required inside OgmrInHandler and when configuring the global IN fallback). Invoked once per active IN channel each step to submit supply via ogmrInChannelContextSupply, update outLocus, or close; info, its borrowed locus views, and context are valid only during the call, and userdata is the per-call ogmrExecutionStep pointer.

#### `OgmrInChannelCloseFn`

```c
typedef void (OGMR_CALL *OgmrInChannelCloseFn)(void* userdata, const OgmrInChannelCloseInfo* info);
```

Optional Adapter callback (NULL ignores IN close notifications). Invoked once when an open IN channel closes (BY_WORLD or CANCELLED; skipped on ogmrExecutionRelease); info and its borrowed inLocus/outLocus views are valid only during the call.

#### `OgmrOutChannelOpenFn`

```c
typedef void (OGMR_CALL *OgmrOutChannelOpenFn)(void* userdata, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext context);
```

OUT(concept) open callback (required when configuring the global OUT fallback or a specialized OUT(concept) OgmrOutHandler; MUST be NULL for OUT(NONE) OgmrOutHandler). Invoked when an OUT(concept) channel opens (never for OUT(NONE)) to configure B_eff, initial outLocus, or immediate close via context; info, borrowed params/inLocus views, and context are valid only during the call.

#### `OgmrOutChannelPulseFn`

```c
typedef void (OGMR_CALL *OgmrOutChannelPulseFn)(void* userdata, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext context);
```

OUT pulse callback (required inside OgmrOutHandler and when configuring the global OUT fallback). Delivers instantaneous OUT(concept) pulses (B_eff == +INFINITY, non-NULL context) and discrete read-only OUT(NONE) dissipations (conceptId == 0, context == NULL); info, borrowed params/locus views, and context are valid only during the call.

#### `OgmrOutChannelStreamFn`

```c
typedef void (OGMR_CALL *OgmrOutChannelStreamFn)(void* userdata, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext context);
```

OUT stream callback (required inside OgmrOutHandler and when configuring the global OUT fallback). Delivers time-stepped OUT(concept) slices (non-NULL context) and coalesced continuous read-only OUT(NONE) dissipations (conceptId == 0, context == NULL); info, borrowed params/locus views, and context are valid only during the call.

#### `OgmrOutChannelCloseFn`

```c
typedef void (OGMR_CALL *OgmrOutChannelCloseFn)(void* userdata, const OgmrOutChannelCloseInfo* info);
```

OUT(concept) close callback (required when configuring the global OUT fallback or a specialized OUT(concept) OgmrOutHandler; MUST be NULL for OUT(NONE) OgmrOutHandler). Paired 1:1 with outChannelOpen under natural termination (DEPLETED/BY_WORLD) and cancellation (CANCELLED), skipped on ogmrExecutionRelease, and never called for OUT(NONE); info and its borrowed params/locus views are valid only during the call.

#### `OgmrMergeLociFn`

```c
typedef OgmrBool (OGMR_CALL *OgmrMergeLociFn)(void* userdata, uint32_t entryCount, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink);
```

Optional Adapter callback (NULL selects deterministic first-maximum-weight fallback; may also be registered per non-zero locusTag via ogmrAdapterBuilderSetMergeLociForLocus). Merges entryCount >= 2 loci whose internal logical weights are positive by writing via ogmrLocusSinkWrite and returning OGMR_TRUE; returning OGMR_FALSE or omitting a successful write triggers the deterministic first-maximum-weight fallback computed over internal logical positive weights. Core may commonly rescale entries[i].weight to fit binary64 so extremely small relative weights can project to 0.0; custom mergeLoci callbacks must tolerate 0.0 weight entries. Entries, nested locus views, and sink are valid only during the call.

#### `OgmrDiagnosticFn`

```c
typedef void (OGMR_CALL *OgmrDiagnosticFn)(void* userdata, const OgmrDiagnostic* diagnostic);
```

Optional Adapter callback (NULL disables runtime diagnostics). Receives read-only clamping, activation-limit, and unhandled-locus notifications during stepping; diagnostic is borrowed only for the duration of the call.

#### `OgmrCancelResidualFn`

```c
typedef void (OGMR_CALL *OgmrCancelResidualFn)(void* userdata, const OgmrCancelResidualInfo* info);
```

Optional Adapter callback (NULL suppresses residual notifications only; open-channel close callbacks still run during ogmrExecutionCancel). Receives topology-agnostic positive held residuals drained during ogmrExecutionCancel; info and its borrowed locus view are valid only during the call.

#### `OgmrClassifyLocusFn`

```c
typedef uint32_t (OGMR_CALL *OgmrClassifyLocusFn)(void* userdata, OgmrBytesView locus);
```

Optional stateless locus classifier callback (NULL disables locus classification and treats every locus as tag 0). Invoked with the live per-call ogmrExecutionStep or ogmrExecutionCancel userdata under the Execution non-reentrancy guard to map a 16-byte aligned locus view to a uint32_t locusTag (0 = wildcard/unclassified; non-zero selects locus-specialized handlers and mergeLociForLocus overrides); locus is borrowed only for the duration of the call.

#### `OgmrStringSinkFn`

```c
typedef void (OGMR_CALL *OgmrStringSinkFn)(void* userdata, OgmrStringView text);
```

Required synchronous JSON output callback passed to ogmrLexiconDumpJson and ogmrGraphDumpJson (MUST be non-NULL). Receives a borrowed UTF-8 JSON slice text valid only during the call (allocated via the owning OgmrContext allocator and freed before the dump function returns); userdata is forwarded uninterpreted.

---

## 3. Scoped Callback Contexts and C11 Clamping Delta

C11 function and diagnostic-code projections of [interface.md](interface.md#53-scoped-callback-permission-matrix) §5.3 and [runtime.md](runtime.md#input-clamping-and-diagnostics) §4. The eleven scoped callback operations listed below reject `NULL` or a live token from another `OgmrContext` with `OGMR_STATUS_INVALID_ARGUMENT`, and reject expired or wrong-scope tokens with `OGMR_STATUS_INVALID_STATE`.

### 3.1 Scoped Callback Context Mapping

| Function | `IN` | `OUT(concept)` | `OUT(NONE)` | Out of Scope |
|---|---|---|---|---|
| `ogmrChannelOpenContextSetBandwidth` | Allowed (`inChannelOpen`; default $+\infty$; $0$ = hold) | Allowed (`outChannelOpen`; default $+\infty$; $0$ = hold) | Not called (no `outChannelOpen`) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrChannelOpenContextSetOutLocus` | Allowed (`inChannelOpen`) | Allowed (`outChannelOpen`) | Not called (no `outChannelOpen`) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrChannelOpenContextClose` | Allowed (`inChannelOpen`; closes `BY_WORLD`) | Allowed (`outChannelOpen`; routes to `REST`, closes `BY_WORLD`) | Not called (no `outChannelOpen`) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrInChannelContextSupply` | Allowed (`inChannelStep`; clamped to `[0, budget]`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrInChannelContextSetOutLocus` | Allowed (`inChannelStep`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrInChannelContextClose` | Allowed (`inChannelStep`; closes `BY_WORLD`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrOutChannelContextConsume` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (clamped to `[0, budget]`) | `NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token; `OGMR_STATUS_INVALID_STATE` on expired token) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrOutChannelContextAddMatch` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (finite gain $\ge 0$) | `NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token; `OGMR_STATUS_INVALID_STATE` on expired token) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrOutChannelContextSetOutLocus` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed | `NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token; `OGMR_STATUS_INVALID_STATE` on expired token) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrOutChannelContextClose` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (`outChannelStream`: unseals $q_{\text{after}}$, closes `BY_WORLD`; `outChannelPulse`: no-op returning `OK`) | `NULL` context passed (`OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token; `OGMR_STATUS_INVALID_STATE` on expired token) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |
| `ogmrLocusSinkWrite` | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | `OGMR_STATUS_INVALID_STATE` (expired/wrong scope; `OGMR_STATUS_INVALID_ARGUMENT` on `NULL` or live foreign-Context token) |

### 3.2 IEEE-754 Input Clamping and C11 Diagnostic Codes

| Input Source | Out-of-Range / Invalid Input | Mandatory Core Action | C11 Diagnostic Code |
|---|---|---|---|
| `ogmrChannelOpenContextSetBandwidth` (`bandwidth`) | `NaN`, `-INFINITY`, or `< 0.0` | Clamps to `0.0` (`+INFINITY` stays unbounded; cf. `ogmrGraphBuilderAddChannel`, which rejects `NaN`/`< 0.0` with `OGMR_STATUS_INVALID_ARGUMENT` and lowers `0.0` to `+INFINITY`); see [runtime.md](runtime.md#input-clamping-and-diagnostics) | `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` |
| `ogmrInChannelContextSupply` (`amount`) | `NaN`, `+-INFINITY`, `< 0.0`, or finite `> budget` | `NaN`/`+-INFINITY`/`< 0.0` -> `0.0`; finite `> budget` -> published `budget` (`0.0` at `dTau == 0.0`, `DBL_MAX`-saturated for finite `B_eff`); see [runtime.md](runtime.md#input-clamping-and-diagnostics) | `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` |
| `ogmrOutChannelContextConsume` (`amount`) | `NaN`, `+-INFINITY`, `< 0.0`, or finite `> budget` | `NaN`/`+-INFINITY`/`< 0.0` -> `0.0`; finite `> budget` -> published `budget` (capped at `DBL_MAX`); see [runtime.md](runtime.md#input-clamping-and-diagnostics) | `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` |
| `ogmrOutChannelContextAddMatch` (`gain`) | Per-callback sum `> 1.0` (`NaN`, `+-INFINITY`, or `< 0.0` rejected immediately with `OGMR_STATUS_INVALID_ARGUMENT`) | Rejects invalid `gain` before appending; normalizes per-callback sum `> 1.0` per [runtime.md](runtime.md#input-clamping-and-diagnostics) | `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` |
| `ogmrExecutionStep` (`maxActivationsPerStep`) | Step activation cap reached with ready work remaining | Defers remaining ready work with `channelId == OGMR_CHANNEL_ID_NONE`; see [runtime.md](runtime.md#input-clamping-and-diagnostics) | `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` |
| Channel open / `OUT(NONE)` dispatch (classified `locusTag`) | Classified `locusTag` has no matching global or specialized handler under configured `strictFlags` | Emits `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS` (`reported = (double)locusTag`, `clamped = 0.0`, `channelId = OGMR_CHANNEL_ID_NONE` for `OUT(NONE)`), skips `open`/`close`, routes `OUT(concept)` per `unhandledLocusPolicy` (`REST` preserving `flowKind`, or direct `OUT(NONE)`), closes `IN` with zero supply, and records unhandled `OUT(NONE)` directly into `dissipated` | `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS` |

---

## 4. Enumerations (11 `*_FORCE32` 4-Byte Enums)

Each enum includes a `0x7FFFFFFF` sentinel forcing a 4-byte (`sizeof == 4`) representation on 64-bit LP64/LLP64 C11/C++ targets.

### `OgmrStatus`

Uniform C11 status codes across authoring, JSON interchange, read-only query, scoped callback, and execution APIs.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_STATUS_OK` | `0` | Operation succeeded. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `1` | NULL required pointer, empty name, invalid range/whitelist/arity, out-of-bounds index, cross-Context asset or live foreign callback token, 0 sentinel ID, unknown strictFlags bit or enum value, forbidden handler key/NULL combination, or NaN/invalid float, negative/non-finite dTau, or bandwidth < 0.0 on non-clamping operations (authored internal channels, dTau, ogmrOutChannelContextAddMatch gains, and builder scalars; by contrast, ogmrChannelOpenContextSetBandwidth, ogmrInChannelContextSupply, and ogmrOutChannelContextConsume clamp out-of-range/non-finite values with diagnostics). |
| `OGMR_STATUS_INVALID_STATE` | `2` | Expired callback token (regardless of former Context), wrong callback scope or disallowed action for the active channel role, or terminal Execution (FINISHED/CANCELLED). |
| `OGMR_STATUS_VALIDATION_FAILED` | `3` | Lexicon arbitrage cycle, empty 0-node graph, sub-Markov weight sum > 1 + n * 2^-52, unreachable measure conversion, non-contractive zero-latency cycle, 0-entry graph or insufficient Adapter coverage in ogmrAdapterValidateGraph / ogmrExecutionCreate, incomplete or partial Adapter callback set in ogmrAdapterBuilderBuild, or malformed/invalid/cyclic JSON payload (builder build errors inspectable via ogmr*BuilderGetLastError). |
| `OGMR_STATUS_ALREADY_EXISTS` | `4` | Duplicate measure/concept name within a Lexicon namespace or conflicting distinct-ID name collision during atomic Import. |
| `OGMR_STATUS_REENTRANT_CALL` | `5` | Execution call targeting an Execution executing an Adapter callback, or same-thread allocator callback reentry into a mutable builder. |
| `OGMR_STATUS_NOT_FOUND` | `6` | Unknown non-zero measure/concept/node/instance ID or absent symbol name in read-only lookup queries. |
| `OGMR_STATUS_OUT_OF_MEMORY` | `7` | Memory allocation failed (allocator returned NULL). |
| `OGMR_STATUS_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrExitKind`

Outgoing edge exit discipline on internal graph channels.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_EXIT_KIND_NONE` | `0` | Outgoing edge from an internal node without a concept (conceptId == 0). |
| `OGMR_EXIT_KIND_FLOW` | `1` | Static pre-split FLOW edge from a world-action node (conceptId != 0), sliced from dq (Q when B_eff == +INFINITY, else min(Q, max(0, B_eff * t_avail - D)) under Tier 1's piecewise available-window t_avail and earlier current-tick discharge D settlement rule). |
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

Runtime clamping, activation-budget, and unhandled-locus diagnostic codes.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_DIAGNOSTIC_CODE_NONE` | `0` | Sentinel / no diagnostic. |
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | `1` | inChannelOpen or outChannelOpen bandwidth was NaN, -INFINITY, or < 0.0; clamped to 0.0 (sealed hold). |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | `2` | inChannelStep supplied amount was NaN, +-INFINITY, < 0.0, or > budget; clamped to [0.0, budget]. |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | `3` | outChannelPulse or outChannelStream consumed amount was NaN, +-INFINITY, < 0.0, or > budget; clamped to [0.0, budget]. |
| `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` | `4` | Sum of ogmrOutChannelContextAddMatch gains appended during one outChannelPulse or outChannelStream callback exceeded 1.0; normalized proportionally preserving pairwise ratios. |
| `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `5` | Reached maxActivationsPerStep with unfinished ready wave work remaining; deferred work preserved for next step. |
| `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS` | `6` | Classified runtime locusTag had no matching global or specialized handler under configured strictFlags (reported = (double)locusTag, clamped = 0.0; channelId = channel ID for IN/OUT(concept) or OGMR_CHANNEL_ID_NONE for OUT(NONE)). |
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
| `OGMR_JSON_ERROR_UNRESOLVED_REF` | `5` | Unknown measure, concept, external graph, inline subgraph, instance, or node index/name reference. |
| `OGMR_JSON_ERROR_DUPLICATE_NAME` | `6` | Duplicate measure, concept, whitelist entry, parameter, inline subgraph, local node, or instance name. |
| `OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE` | `7` | Empty name, invalid range, non-finite scalar, weight outside [0, 1], bandwidth < 0, or negative threshold/leak. |
| `OGMR_JSON_ERROR_VALIDATION_FAILED` | `8` | Semantic graph/lexicon invariant violation (e.g., empty 0-node graph, cyclic or over-depth (> 64) inline subgraphs, parameter count mismatch, incompatible exitKind, or static validation failure). |
| `OGMR_JSON_ERROR_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrValidationErrorCode`

Structured static validation error codes reported in OgmrValidationError by authoring builders and ogmrAdapterValidateGraph.

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_VALIDATION_ERROR_NONE` | `0` | No validation error (zero-initialized sentinel). |
| `OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE` | `1` | Conversion graph contains a conversion cycle whose compounded conversion gain (prod(rate / (1 - loss))) exceeds 1. |
| `OGMR_VALIDATION_ERROR_EMPTY_GRAPH` | `2` | Graph has no nodes at ogmrGraphBuilderBuild (or zero automatic IN entries at ogmrAdapterValidateGraph; non-empty 0-entry graphs are valid reusable subgraphs rejected only when validated for Execution). |
| `OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW` | `3` | Outgoing (node, exit) weight sum exceeds the 1 + n * 2^-52 binary64 rounding tolerance. |
| `OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE` | `4` | Infinite-bandwidth zero-latency cycle fails contraction (< 1). |
| `OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION` | `5` | Channel connects two measures with no valid conversion route in the bound Lexicon. |
| `OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE` | `6` | Node measure is excluded by its concept's allowedMeasures whitelist. |
| `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` | `7` | Explicit measureId is not registered in the bound Lexicon, measureId is omitted (0) without a single-element concept whitelist for auto-inheritance, or a referenced child-graph measure is absent from the builder's target Lexicon. |
| `OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT` | `8` | Node parameter count does not match its concept's parameter specification. |
| `OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND` | `9` | Channel exitKind is incompatible with its source node's concept presence. |
| `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` | `10` | Concept ID is not registered in the bound Lexicon (on direct node authoring or subgraph instantiation). |
| `OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE` | `11` | Automatic IN entry measureId is not covered by the Adapter under its configured strictFlags and classifyLocus (measureId set). |
| `OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT` | `12` | OUT(concept) node (measureId, conceptId) is not covered by the Adapter under its configured strictFlags and classifyLocus (nodeId, measureId, conceptId set). |
| `OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE` | `13` | OUT(NONE)-emitting node measureId is not covered by the Adapter under its configured strictFlags, classifyLocus, and unhandledLocusPolicy (nodeId, measureId set). |
| `OGMR_VALIDATION_ERROR_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrAdapterStrictFlags`

Bitmask constants controlling static and runtime fallback restrictions on OgmrAdapter (passed as uint32_t to ogmrAdapterBuilderSetStrictFlags; default 0 = OGMR_ADAPTER_STRICT_NONE).

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_ADAPTER_STRICT_NONE` | `0` | No strict fallback restrictions (v1.0-compatible default; global fallbacks permitted everywhere). |
| `OGMR_ADAPTER_STRICT_IN` | `1` | Disallow global (0, 0) IN fallback; require specialized InHandler(L, m) coverage for automatic IN entries. |
| `OGMR_ADAPTER_STRICT_OUT_CONCEPT` | `2` | Disallow global (0, 0, 0) OUT fallback for OUT(concept) nodes; concept-wildcard (L, 0, c) handlers remain permitted. |
| `OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT` | `4` | Disallow both global (0, 0, 0) fallback and (L, 0, c) concept-wildcard handlers; require exact (L, m, c) OUT(concept) handlers (implies OGMR_ADAPTER_STRICT_OUT_CONCEPT). |
| `OGMR_ADAPTER_STRICT_OUT_NONE` | `8` | Disallow default OutHandler(0, 0, 0) and global outChannelPulse/outChannelStream fallback for OUT(NONE); require per-measure OutHandler(L, m, 0). |
| `OGMR_ADAPTER_STRICT_LOCUS_TOTAL` | `16` | Require locus-wildcard (L == 0) coverage during static validation alongside any locus-specific (L != 0) handlers, guaranteeing total runtime dispatch with zero UNHANDLED_LOCUS occurrences. |
| `OGMR_ADAPTER_STRICT_DEFAULT` | `3` | Recommended strict preset combining OGMR_ADAPTER_STRICT_IN \| OGMR_ADAPTER_STRICT_OUT_CONCEPT (0x03). |
| `OGMR_ADAPTER_STRICT_ALL` | `31` | Mask of all five defined strict bits (0x1F). |
| `OGMR_ADAPTER_STRICT_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

### `OgmrUnhandledLocusPolicy`

Runtime routing policy applied when an arriving OUT(concept) channel's classified locusTag has no matching handler (default 0 = OGMR_UNHANDLED_LOCUS_POLICY_REST).

| Enumerator | Value | Semantics |
|---|---|---|
| `OGMR_UNHANDLED_LOCUS_POLICY_REST` | `0` | Emit OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS and route arriving OUT(concept) measure to the node's REST exit preserving flowKind (unrouted REST spills to OUT(NONE) as usual). |
| `OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE` | `1` | Emit OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS and dissipate arriving OUT(concept) measure directly to OUT(NONE), bypassing downstream REST edges. |
| `OGMR_UNHANDLED_LOCUS_POLICY_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

---

## 5. Standard-Layout Structs and 64-Bit ABI (33 Structs)

All 33 public structs are C11 standard-layout types using natural platform alignment (do not include `ogmr.h` under `#pragma pack(1)`). C11 `_Static_assert` checks 64-bit `sizeof`, `alignof`, and field `offsetof` against the Lean 4 layout model, while the explicit padding byte counts below are derived from those verified layouts.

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
| `OgmrNodeDesc` | `40` | `8` | `4` | Graph node descriptor for ogmrGraphBuilderAddNode. |
| `OgmrChannelDesc` | `32` | `8` | `4` | Directed internal channel descriptor connecting any two unified nodes (local or instantiated) in OgmrGraphBuilder. |
| `OgmrNamedGraph` | `24` | `8` | `0` | Named compiled OgmrGraph entry supplied to ogmrGraphBuilderLoadJson for external subgraph references. |
| `OgmrJsonError` | `24` | `8` | `4` | Pure-value JSON parse/validation diagnostic output. |
| `OgmrExecutionDesc` | `32` | `8` | `4` | Optional per-Execution configuration (Core copies *desc and any initialLocus bytes during ogmrExecutionCreate). |
| `OgmrMeasureInfo` | `24` | `8` | `4` | Read-only measure metadata borrowed from an OgmrLexicon. |
| `OgmrConceptInfo` | `48` | `8` | `4` | Read-only concept metadata borrowed from an OgmrLexicon. |
| `OgmrConversionInfo` | `24` | `8` | `0` | Read-only raw directed conversion edge metadata from an OgmrLexicon. |
| `OgmrConversionRoute` | `24` | `8` | `0` | Compiled canonical optimal all-pairs conversion route summary. |
| `OgmrNodeInfo` | `48` | `8` | `0` | Read-only node metadata and provenance borrowed from an OgmrGraph. |
| `OgmrChannelInfo` | `32` | `8` | `0` | Read-only internal channel metadata and provenance from an OgmrGraph. |
| `OgmrInstanceInfo` | `24` | `8` | `4` | Read-only direct child subgraph instance metadata borrowed from an OgmrGraph. |
| `OgmrGraphEntryInfo` | `16` | `8` | `4` | Read-only canonical automatic IN entry preview from a compiled OgmrGraph. |
| `OgmrInChannelOpenInfo` | `56` | `8` | `4` | Automatic IN boundary channel opening payload delivered to optional inChannelOpen. |
| `OgmrInChannelStepInfo` | `72` | `8` | `4` | Continuous IN boundary supply step payload delivered to inChannelStep. |
| `OgmrInChannelCloseInfo` | `56` | `8` | `0` | IN boundary channel teardown payload delivered to optional inChannelClose. |
| `OgmrOutChannelOpenInfo` | `64` | `8` | `0` | OUT(concept) boundary channel creation payload delivered to outChannelOpen (never called for OUT(NONE)). |
| `OgmrOutChannelPulseInfo` | `80` | `8` | `4` | Instantaneous pulse settlement payload delivered to outChannelPulse (no dTau; conceptId == 0 denotes discrete read-only OUT(NONE) dissipation). Downstream exit weights are never exposed. |
| `OgmrOutChannelStreamInfo` | `88` | `8` | `4` | Time-stepped output payload delivered to outChannelStream (CONTINUOUS, PULSE with finite B_eff, or coalesced continuous OUT(NONE) when conceptId == 0). Downstream exit weights are never exposed. |
| `OgmrOutChannelCloseInfo` | `72` | `8` | `0` | OUT(concept) teardown payload delivered to outChannelClose (paired 1:1 with outChannelOpen under natural termination and cancellation; skipped on Release; never called for OUT(NONE)). |
| `OgmrLocusMergeEntry` | `24` | `8` | `0` | Weighted locus entry passed to N-ary mergeLoci. |
| `OgmrDiagnostic` | `40` | `8` | `4` | Runtime clamping, activation-budget, and unhandled-locus diagnostic payload. |
| `OgmrValidationError` | `40` | `8` | `4` | Zero-allocation structured static validation error reported via builder GetLastError and ogmrAdapterValidateGraph. |
| `OgmrCancelResidualInfo` | `40` | `8` | `4` | Topology-agnostic positive residual measure drained during ogmrExecutionCancel, delivered to optional cancelResidual. |
| `OgmrInHandler` | `24` | `8` | `0` | Specialized IN channel handler bundle registered via ogmrAdapterBuilderSetInHandler. |
| `OgmrOutHandler` | `32` | `8` | `0` | Unified specialized OUT handler bundle registered via ogmrAdapterBuilderSetOutHandler for both OUT(concept) (conceptId != 0) and OUT(NONE) (conceptId == 0). |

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

Graph node descriptor for ogmrGraphBuilderAddNode.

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

Directed internal channel descriptor connecting any two unified nodes (local or instantiated) in OgmrGraphBuilder.

*64-bit ABI layout*: `sizeof = 32`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | 1-based unified source node ID in OgmrGraphBuilder (must != 0). |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | 1-based unified target node ID in OgmrGraphBuilder (must != 0). |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | NONE for internal source; FLOW, MATCH, or REST for concept source. |
| `+16` | `weight` | `double` | `8` | Finite sub-Markovian weight in [0.0, 1.0]. |
| `+24` | `bandwidth` | `double` | `8` | Non-negative channel capacity in [0.0, +INFINITY] (0.0 and +INFINITY both denote infinite bandwidth). |

#### `OgmrNamedGraph`

Named compiled OgmrGraph entry supplied to ogmrGraphBuilderLoadJson for external subgraph references.

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | Required non-empty unique UTF-8 graph identifier referenced by graph JSON instances. |
| `+16` | `graph` | `OgmrGraph` | `8` | Required non-NULL compiled OgmrGraph handle from the same OgmrContext. |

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

Read-only node metadata and provenance borrowed from an OgmrGraph.

*64-bit ABI layout*: `sizeof = 48`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `id` | `OgmrNodeId` | `4` | 1-based local node identifier within the OgmrGraph. |
| `+4` | `instanceId` | `OgmrInstanceId` | `4` | 0 for a direct local node, or the owning 1-based child OgmrInstanceId. |
| `+8` | `sourceNodeId` | `OgmrNodeId` | `4` | 0 for a direct local node, or the 1-based OgmrNodeId within the child OgmrGraph when instanceId != 0. |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | Resolved Context-unique measure identifier. |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | 0 for internal node, else Context-unique concept identifier. |
| `+20` | `paramCount` | `uint32_t` | `4` | Parameter count (0 for internal node). |
| `+24` | `threshold` | `double` | `8` | LIF threshold >= 0.0. |
| `+32` | `leak` | `double` | `8` | LIF leak rate >= 0.0. |
| `+40` | `params` | `const double*` | `8` | Borrowed parameter array valid while the owning OgmrGraph is alive (NULL when paramCount == 0). |

#### `OgmrChannelInfo`

Read-only internal channel metadata and provenance from an OgmrGraph.

*64-bit ABI layout*: `sizeof = 32`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | 1-based unified source node identifier within the OgmrGraph. |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | 1-based unified target node identifier within the OgmrGraph. |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | Exit discipline (NONE, FLOW, MATCH, or REST). |
| `+12` | `instanceId` | `OgmrInstanceId` | `4` | 0 for a direct channel added via ogmrGraphBuilderAddChannel, or the owning 1-based child OgmrInstanceId for an expanded child channel. |
| `+16` | `weight` | `double` | `8` | Authored sub-Markovian edge weight in [0.0, 1.0]. |
| `+24` | `bandwidth` | `double` | `8` | Positive internal channel capacity in (0.0, +INFINITY]. |

#### `OgmrInstanceInfo`

Read-only direct child subgraph instance metadata borrowed from an OgmrGraph.

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `id` | `OgmrInstanceId` | `4` | 1-based local child subgraph instance identifier within the parent OgmrGraph. |
| `+4` | `firstNodeId` | `OgmrNodeId` | `4` | 1-based starting OgmrNodeId in the parent OgmrGraph for this instance's contiguous node slice. |
| `+8` | `nodeCount` | `uint32_t` | `4` | Number of nodes contributed by this child instance (matches ogmrGraphGetNodeCount(graph)). |
| `+16` | `graph` | `OgmrGraph` | `8` | Borrowed non-NULL child OgmrGraph handle valid while the parent OgmrGraph is alive (call ogmrGraphAddRef to retain independently). |

#### `OgmrGraphEntryInfo`

Read-only canonical automatic IN entry preview from a compiled OgmrGraph.

*64-bit ABI layout*: `sizeof = 16`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure identifier of the automatic IN entry. |
| `+8` | `topologyBandwidth` | `double` | `8` | Core-derived positive transitive bottleneck bandwidth in (0.0, +INFINITY]. |

#### `OgmrInChannelOpenInfo`

Automatic IN boundary channel opening payload delivered to optional inChannelOpen.

*64-bit ABI layout*: `sizeof = 56`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+12` | `entryIndex` | `uint32_t` | `4` | 0-based canonical automatic IN entry index in [0, entryCount). |
| `+16` | `entryCount` | `uint32_t` | `4` | Total number of automatic IN entries in the Graph. |
| `+24` | `topologyBandwidth` | `double` | `8` | Core-derived transitive downstream drain capacity in (0.0, +INFINITY]. |
| `+32` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned initial Execution arrival locus (isolated from outLocus). |
| `+48` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrInChannelStepInfo`

Continuous IN boundary supply step payload delivered to inChannelStep.

*64-bit ABI layout*: `sizeof = 72`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+16` | `dTau` | `double` | `8` | Step duration in binary64 (>= 0.0). |
| `+24` | `budget` | `double` | `8` | Published binary64 supply ceiling for this step: 0.0 when dTau == 0.0, +INFINITY when unbounded (B_eff == +INFINITY) and dTau > 0.0, and for finite B_eff with dTau > 0.0, the downward-safe binary64 projection of the mathematical product B_eff * dTau saturated at DBL_MAX on finite overflow (e.g., B_eff = DBL_MAX, dTau = 2.0 publishes DBL_MAX). |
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

Instantaneous pulse settlement payload delivered to outChannelPulse (no dTau; conceptId == 0 denotes discrete read-only OUT(NONE) dissipation). Downstream exit weights are never exposed.

*64-bit ABI layout*: `sizeof = 80`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for discrete read-only OUT(NONE). |
| `+16` | `paramCount` | `uint32_t` | `4` | Clamped parameter count (0 for OUT(NONE)). |
| `+24` | `params` | `const double*` | `8` | Immutable clamped parameter array (NULL when paramCount == 0). |
| `+32` | `budget` | `double` | `8` | Downward-safe post-FLOW budget (1 - W_flow) * Q (capped at DBL_MAX) for OUT(concept), or the downward-safe binary64 projection of the discrete OUT(NONE) spill (possibly overflow-chunked across up to 20 callbacks, or 0.0 for positive sub-DBL_TRUE_MIN remainders; see Section 1.1). |
| `+40` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned upstream arrival locus (never overwritten by outLocus). |
| `+56` | `outLocus` | `OgmrBytesView` | `16` | 16-byte aligned persistent world-owned outLocus (equals inLocus on OUT(NONE)). |
| `+72` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrOutChannelStreamInfo`

Time-stepped output payload delivered to outChannelStream (CONTINUOUS, PULSE with finite B_eff, or coalesced continuous OUT(NONE) when conceptId == 0). Downstream exit weights are never exposed.

*64-bit ABI layout*: `sizeof = 88`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 1-based monotonic per-Execution channel correlation key. |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID. |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | Non-zero concept ID for OUT(concept), or OGMR_CONCEPT_ID_NONE (0) for continuous read-only OUT(NONE). |
| `+16` | `paramCount` | `uint32_t` | `4` | Clamped parameter count (0 for OUT(NONE)). |
| `+24` | `params` | `const double*` | `8` | Immutable clamped parameter array (NULL when paramCount == 0). |
| `+32` | `dTau` | `double` | `8` | Downward-safe binary64 projection of the channel's available time window (t_avail >= 0.0) on OUT(concept), subject to Tier 1's piecewise t_avail and earlier current-tick discharge (D) settlement rule, or longest pending active window on coalesced continuous OUT(NONE). |
| `+40` | `budget` | `double` | `8` | Downward-safe post-FLOW sliced budget (1 - W_flow) * dq (with dq = Q when B_eff == +INFINITY, else min(Q, max(0, B_eff * t_avail - D)) under Tier 1's piecewise t_avail and earlier current-tick discharge (D) settlement rule; capped at DBL_MAX) for OUT(concept), or coalesced dissipation for OUT(NONE). |
| `+48` | `inLocus` | `OgmrBytesView` | `16` | 16-byte aligned upstream arrival locus (never overwritten by outLocus). |
| `+64` | `outLocus` | `OgmrBytesView` | `16` | 16-byte aligned persistent world-owned outLocus (tracks inLocus until set; equals inLocus on OUT(NONE)). |
| `+80` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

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
| `+16` | `weight` | `double` | `8` | Unnormalized non-negative binary64 measure weight (need not sum to 1). Core selects entries and evaluates the default first-maximum-weight fallback using internal logical positive weights, then may commonly rescale entries[i].weight to fit binary64; extremely small relative weights can project to 0.0, so custom mergeLoci callbacks must tolerate 0.0 weight entries. |

#### `OgmrDiagnostic`

Runtime clamping, activation-budget, and unhandled-locus diagnostic payload.

*64-bit ABI layout*: `sizeof = 40`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `code` | `OgmrDiagnosticCode` | `4` | Diagnostic code (1..6). |
| `+8` | `channelId` | `OgmrChannelId` | `8` | Triggering channel correlation ID (OGMR_CHANNEL_ID_NONE for ACTIVATION_LIMIT_HIT and OUT(NONE) UNHANDLED_LOCUS). |
| `+16` | `reported` | `double` | `8` | Raw Adapter submitted value, gain sum, activation cap, or (double)locusTag for UNHANDLED_LOCUS. |
| `+24` | `clamped` | `double` | `8` | Clamped value applied by Core (0.0 for UNHANDLED_LOCUS). |
| `+32` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrValidationError`

Zero-allocation structured static validation error reported via builder GetLastError and ogmrAdapterValidateGraph.

*64-bit ABI layout*: `sizeof = 40`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `code` | `OgmrValidationErrorCode` | `4` | Structured validation error code (OGMR_VALIDATION_ERROR_NONE when none). |
| `+4` | `instanceId` | `OgmrInstanceId` | `4` | 0 for a direct local node, a non-instance error, or a JSON validation error inside an inline nested subgraph; otherwise the owning 1-based child OgmrInstanceId. |
| `+8` | `nodeId` | `OgmrNodeId` | `4` | Offending unified 1-based builder OgmrNodeId (0 when not applicable or when a JSON validation error occurred inside an inline nested subgraph rather than at a root-graph node). |
| `+12` | `exitKind` | `OgmrExitKind` | `4` | Offending exit kind (OGMR_EXIT_KIND_NONE when not applicable). |
| `+16` | `measureId` | `OgmrMeasureId` | `4` | Primary or source measure ID involved (0 when not applicable). |
| `+20` | `toMeasureId` | `OgmrMeasureId` | `4` | Target measure ID for unreachable conversion or cycle (0 when not applicable). |
| `+24` | `conceptId` | `OgmrConceptId` | `4` | Offending concept ID (0 when not applicable). |
| `+32` | `value` | `double` | `8` | Offending numeric value such as overflowing weight sum or cycle gain (0.0 when not applicable). For OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE, while exact rational validation proves cycle gain > 1, this binary64 double diagnostic may round to 1.0 for sub-ULP arbitrage gains (e.g., rate 1, loss 2^-54), so callers MUST key on code == OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE rather than asserting value > 1.0. |

#### `OgmrCancelResidualInfo`

Topology-agnostic positive residual measure drained during ogmrExecutionCancel, delivered to optional cancelResidual.

*64-bit ABI layout*: `sizeof = 40`, `alignof = 8`, padding = `4` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | Context-unique measure ID of the cancelled residual. |
| `+8` | `amount` | `double` | `8` | Downward-safe finite positive residual amount in [DBL_TRUE_MIN, DBL_MAX], governed by the binary64 overflow chunking, downward projection, and sub-DBL_TRUE_MIN omission rules in Section 1.1. |
| `+16` | `locus` | `OgmrBytesView` | `16` | 16-byte aligned locus where the residual was held (output channel outLocus, node locus or initLocus, internal buffer locus, or token locus). |
| `+32` | `sourceTag` | `uint64_t` | `8` | Execution sourceTag. |

#### `OgmrInHandler`

Specialized IN channel handler bundle registered via ogmrAdapterBuilderSetInHandler.

*64-bit ABI layout*: `sizeof = 24`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `open` | `OgmrInChannelOpenFn` | `8` | Optional IN open callback (NULL = default +INFINITY bandwidth, outLocus = inLocus, stay open). |
| `+8` | `step` | `OgmrInChannelStepFn` | `8` | Required non-NULL IN step callback. |
| `+16` | `close` | `OgmrInChannelCloseFn` | `8` | Optional IN close callback (NULL = no-op). |

#### `OgmrOutHandler`

Unified specialized OUT handler bundle registered via ogmrAdapterBuilderSetOutHandler for both OUT(concept) (conceptId != 0) and OUT(NONE) (conceptId == 0).

*64-bit ABI layout*: `sizeof = 32`, `alignof = 8`, padding = `0` bytes.

| `offsetof` | Field | C11 Type | Bytes | Description |
|---|---|---|---|---|
| `+0` | `open` | `OgmrOutChannelOpenFn` | `8` | Required non-NULL when conceptId != 0; MUST be NULL when conceptId == 0 (OUT(NONE)). |
| `+8` | `pulse` | `OgmrOutChannelPulseFn` | `8` | Required non-NULL pulse settlement callback. |
| `+16` | `stream` | `OgmrOutChannelStreamFn` | `8` | Required non-NULL stream settlement callback. |
| `+24` | `close` | `OgmrOutChannelCloseFn` | `8` | Required non-NULL when conceptId != 0; MUST be NULL when conceptId == 0 (OUT(NONE)). |

---

## 6. Exported C11 Functions (89 Functions)

Prototypes, preconditions, behavior, and `OgmrStatus` outcomes for all 89 exported functions in `ogmr.h`, grouped by subsystem. Per-function Lean 4 theorem and TCB traceability is listed in [verification.md#backing-capi](verification.md#backing-capi).

**Subsystems**: [Context Management (3)](#context-management-3) · [Lexicon Authoring, Inspection & Lifecycle (24)](#lexicon-authoring-inspection--lifecycle-24) · [Graph Authoring, Composition, Inspection & Lifecycle (23)](#graph-authoring-composition-inspection--lifecycle-23) · [Stateless Adapter Building & Lifecycle (23)](#stateless-adapter-building--lifecycle-23) · [Scoped Callback Context Actions (11)](#scoped-callback-context-actions-11) · [Execution Lifecycle (5)](#execution-lifecycle-5)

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

#### `ogmrContextRelease`

```c
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);
```

Atomically decrements the reference count of `context` and destroys it at zero (`NULL`-safe no-op; dependent objects retain internal references).

**Preconditions**

- `context` may be `NULL`.

### Lexicon Authoring, Inspection & Lifecycle (24)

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

Atomically imports all measures, concepts, and conversions from `sourceLexicon`, preserving IDs. Repeated imports of the same ID are idempotent; resets the previous `GetLastError` diagnostic on entry, and on failure leaves prior staged authored content and Context ID allocator state unchanged.

**Preconditions**

- `builder` and `sourceLexicon` MUST be non-NULL and belong to the same `OgmrContext`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | All symbols and conversions merged. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, `sourceLexicon == NULL`, or cross-Context mismatch. |
| `OGMR_STATUS_ALREADY_EXISTS` | Distinct IDs share the same name within the Measure or Concept namespace (leaves prior staged authored content and Context ID allocator state unchanged). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed (leaves prior staged authored content and Context ID allocator state unchanged). |

#### `ogmrLexiconBuilderAddMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);
```

Registers a new measure with a non-empty unique UTF-8 name in the Measure namespace and allocates a Context-unique `OgmrMeasureId`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content and Context ID allocator state unchanged.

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

Adds a directed conversion edge `(fromId -> toId)` with conversion `rate` and fractional `loss`. Parallel edges are permitted; compilation selects the canonical optimal route. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content and Context ID allocator state unchanged.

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

Registers a named concept in `builder` with an optional measure whitelist and validated parameter range descriptors, writing its Context-unique `OgmrConceptId`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content and Context ID allocator state unchanged.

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

Parses and validates an `ogmr-lexicon/1.0.0` UTF-8 JSON document (`OGMR_STRLEN` permitted; see `spec/interface.md` Section 4 and `spec/schemas/`), optionally importing `imports` first, and atomically replaces staged content on success. Resets the previous `GetLastError` diagnostic on entry; temporary parse buffers use the `OgmrContext` allocator and are freed before return. On failure, leaves prior staged authored content and Context ID allocator state unchanged, populates `*outError` (`OgmrJsonError`, if non-NULL), and records any semantic validation failure in `ogmrLexiconBuilderGetLastError`.

**Preconditions**

- `builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).
- `importCount == 0 || imports != NULL`; every `imports[i]` MUST be non-NULL and belong to the same `OgmrContext` as `builder`.
- `json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | JSON parsed, validated, and atomically loaded into `builder`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, invalid `imports` span or NULL/cross-Context import handle, or invalid `json` view (`length > 0 && data == NULL`). |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON syntax, schema, reference, duplicate-name, range, or semantic validation error (`*outError` populated if non-NULL; semantic failures also update `GetLastError`; leaves prior staged authored content and Context ID allocator state unchanged). |
| `OGMR_STATUS_ALREADY_EXISTS` | Distinct-ID name collision across `imports` (leaves prior staged authored content and Context ID allocator state unchanged). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed (leaves prior staged authored content and Context ID allocator state unchanged). |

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

Validates global no-arbitrage in exact rational arithmetic (`prod(rate / (1 - loss)) <= 1` on every cycle) and compiles canonical optimal conversion routes into an immutable `OgmrLexicon`. Preserves prior staged authored content, resets `ogmrLexiconBuilderGetLastError` on entry (when accepted), and records a structured `OgmrValidationError` whenever validation fails (non-validation failures such as a `NULL` `outLexicon` returning `OGMR_STATUS_INVALID_ARGUMENT` or `OGMR_STATUS_OUT_OF_MEMORY` do not produce a validation error; always key on `code`, see `OgmrValidationError.value`).

**Preconditions**

- `builder` and `outLexicon` MUST be non-NULL (`*outLexicon` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immutable `OgmrLexicon` built and written to `*outLexicon`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outLexicon == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | A conversion cycle with exact rational `prod(rate / (1 - loss)) > 1` exists (recorded as `OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE` in `GetLastError`; key on `code` rather than `value > 1.0`). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrLexiconBuilderGetLastError`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderGetLastError(OgmrLexiconBuilder builder, OgmrValidationError* outError);
```

Copies the most recent structured static validation error stored on `builder` into `*outError` without allocating or mutating builder state. Read-only queries preserve the stored diagnostic; an accepted mutable builder operation resets the previous diagnostic on entry and records a new structured validation error when validation fails (zeroed initially and after `Clear` or any non-failing mutable operation).

**Preconditions**

- `builder` and `outError` MUST be non-NULL (`*outError` zero-initialized on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Structured validation error copied into `*outError` (`code == OGMR_VALIDATION_ERROR_NONE` if none). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outError == NULL` (`*outError` zeroed when non-NULL). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrLexiconBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);
```

Releases a single-owner mutable `OgmrLexiconBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

#### `ogmrLexiconAddRef`

```c
OGMR_API void OGMR_CALL ogmrLexiconAddRef(OgmrLexicon lexicon);
```

Atomically increments the reference count of an immutable `OgmrLexicon` (`NULL`-safe no-op).

**Preconditions**

- `lexicon` may be `NULL`.

#### `ogmrLexiconRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);
```

Atomically decrements the reference count of an immutable `OgmrLexicon` (`NULL`-safe no-op; retained internally by dependent Graphs and Builders).

**Preconditions**

- `lexicon` may be `NULL`.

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

**Return**: `uint32_t`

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

**Return**: `uint32_t`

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

**Return**: `uint32_t`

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

Serializes `lexicon` to canonical `ogmr-lexicon/1.0.0` UTF-8 JSON (see `spec/interface.md` Section 4 and `spec/schemas/`) using its `OgmrContext` allocator, delivers the borrowed UTF-8 slice synchronously to `OgmrStringSinkFn` `sink(userdata, text)`, and frees all temporary buffers before returning.

**Preconditions**

- `lexicon` and `sink` MUST be non-NULL (`userdata` is forwarded uninterpreted to `sink`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Canonical JSON delivered synchronously to `sink`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` or `sink == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed while serializing JSON (`sink` not called). |

### Graph Authoring, Composition, Inspection & Lifecycle (23)

#### `ogmrGraphBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderCreate(OgmrLexicon lexicon, OgmrGraphBuilder* outBuilder);
```

Creates a single-owner mutable `OgmrGraphBuilder` bound to compiled `lexicon`.

**Preconditions**

- `lexicon` and `outBuilder` MUST be non-NULL (`*outBuilder` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Graph builder created. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` or `outBuilder == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrGraphBuilderAddNode`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddNode(OgmrGraphBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);
```

Adds a direct local node (`instanceId == 0`) to `builder`, validating its measure against the concept whitelist and checking parameter arity, and writes its 1-based unified `OgmrNodeId`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content unchanged and records any structured validation error in `GetLastError`.

**Preconditions**

- `builder`, `desc`, and `outNodeId` MUST be non-NULL (`*outNodeId` cleared to `0` on entry).
- `threshold` and `leak` MUST be finite and `>= 0.0`.
- If `conceptId == 0`: `measureId != 0` and `paramCount == 0`. If `conceptId != 0`: `paramCount == concept.paramCount`, all `params[i]` MUST be finite (clamped to `concept.params[i].range` on build), and `measureId` MUST satisfy the concept's `allowedMeasures` whitelist (`0` permitted iff `allowedMeasureCount == 1`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Node added and 1-based unified ID written to `*outNodeId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, missing measure when not uniquely auto-inheritable, measure excluded by concept whitelist, wrong `paramCount`, negative/non-finite `threshold` or `leak`, or non-finite concept `params[i]`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `measureId` or `conceptId` not found in the builder's `OgmrLexicon` (recording `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` or `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` in `GetLastError`). |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrGraphBuilderAddInstance`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddInstance(OgmrGraphBuilder builder, OgmrGraph graph, OgmrInstanceId* outInstanceId);
```

Instantiates compiled child `graph` (with any `entryCount >= 0`, including nested child graphs) as a contiguous node slice in `builder`, copying its internal nodes and channels with provenance, and writes its 1-based `OgmrInstanceId`. All Measure and Concept IDs used by `graph` must share `builder`'s `OgmrContext` and exist in `builder`'s target `OgmrLexicon`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content unchanged and records any unresolved Measure/Concept error in `GetLastError`.

**Preconditions**

- `builder`, `graph`, and `outInstanceId` MUST be non-NULL (`*outInstanceId` cleared to `0` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Child graph instantiated and 1-based instance ID written to `*outInstanceId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer or cross-Context `graph`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | A Measure or Concept ID used by `graph` is absent from `builder`'s target `OgmrLexicon` (recording `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` or `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` with the offending `instanceId` and `nodeId` in `GetLastError`). |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrGraphBuilderGetInstanceNode`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderGetInstanceNode(OgmrGraphBuilder builder, OgmrInstanceId instanceId, OgmrNodeId graphNodeId, OgmrNodeId* outNodeId);
```

Maps a 1-based `graphNodeId` inside child instance `instanceId` to its unified 1-based `OgmrNodeId` in `builder` (`firstNodeId + (graphNodeId - 1)`) for use in `ogmrGraphBuilderAddChannel`.

**Preconditions**

- `builder` and `outNodeId` MUST be non-NULL (`*outNodeId` cleared to `0` on entry).
- `instanceId != OGMR_INSTANCE_ID_NONE` and `graphNodeId != OGMR_NODE_ID_NONE`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Unified 1-based `OgmrNodeId` written to `*outNodeId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, `outNodeId == NULL`, or sentinel `0` `instanceId` / `graphNodeId`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `instanceId` does not exist in `builder`, or `graphNodeId` exceeds the instantiated child graph's node count. |

#### `ogmrGraphBuilderAddChannel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddChannel(OgmrGraphBuilder builder, const OgmrChannelDesc* desc);
```

Adds a direct directed internal channel (`instanceId == 0`) connecting any two unified nodes `(fromNodeId -> toNodeId)` in `builder` (local or instantiated) with `bandwidth >= 0.0` (`0.0` and `+INFINITY` both denote unbounded infinite capacity) and finite sub-Markovian `weight` in `[0.0, 1.0]`. Resets the previous `GetLastError` diagnostic on entry; failure leaves prior staged authored content unchanged and records any `OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND` error in `GetLastError`.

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

#### `ogmrGraphBuilderLoadJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderLoadJson(OgmrGraphBuilder builder, uint32_t graphCount, const OgmrNamedGraph* graphs, OgmrStringView json, OgmrJsonError* outError);
```

Parses and validates an `ogmr-graph/1.0.0` UTF-8 JSON document (`OGMR_STRLEN` permitted; see `spec/interface.md` Section 4 and `spec/schemas/`), resolving external subgraph references from `graphs` (`OgmrNamedGraph` entries must have unique non-empty names and may alias the same `OgmrGraph` handle), and atomically replaces staged content on success. Resets the previous `GetLastError` diagnostic on entry; temporary parse buffers use the `OgmrContext` allocator and are freed before return. On failure, leaves prior staged authored content unchanged, populates `*outError` (`OgmrJsonError`, if non-NULL), and records any semantic validation failure in `ogmrGraphBuilderGetLastError` (zeroing `instanceId` and `nodeId` when the error occurred inside an inline nested subgraph rather than at a root-graph node).

**Preconditions**

- `builder` MUST be non-NULL; `outError` is optional (if non-NULL, zero-initialized to `OGMR_JSON_ERROR_NONE` on entry).
- `graphCount == 0 || graphs != NULL`; every `graphs[i]` MUST have a non-empty unique UTF-8 `name` and a non-NULL `graph` from the same `OgmrContext` (distinct names may alias the same `OgmrGraph` handle).
- `json.length == 0 || json.data != NULL` (`OGMR_STRLEN` allowed for NUL-terminated UTF-8).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | JSON parsed, validated, and atomically loaded into `builder`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, invalid `graphs` span, empty/duplicate external graph name, NULL/cross-Context graph handle, or invalid `json` view. |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON syntax, schema, reference, duplicate-name, range, cyclic/over-depth inline subgraph, empty 0-node graph, or semantic validation error (`*outError` populated if non-NULL; semantic failures also populate `GetLastError`, zeroing `instanceId` and `nodeId` for inline nested subgraphs; leaves prior staged authored content unchanged). |
| `OGMR_STATUS_NOT_FOUND` | A Measure or Concept ID used by a referenced external graph is absent from `builder`'s target `OgmrLexicon` (recording `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` or `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` in `GetLastError`, zeroing `instanceId` and `nodeId` if raised inside an inline nested subgraph; leaves prior staged authored content unchanged). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed (leaves prior staged authored content unchanged). |

#### `ogmrGraphBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderClear(OgmrGraphBuilder builder);
```

Clears all staged nodes, child instances, and channels while keeping capacity and `OgmrLexicon` binding, restarting both `OgmrNodeId` and `OgmrInstanceId` numbering at `1`. Previously built graphs stay unaffected.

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

Validates and compiles staged nodes, child subgraph instances, and channels into an immutable `OgmrGraph` retaining its lossless authored surface, child instance DAG, and bidirectional provenance. Tolerates outgoing `(node, exit)` binary64 weight sums in `(1, 1 + n * 2^-52]` via 1-ULP downward weight projection into Core IR (see Section 1.1) while preserving authored weights unchanged. Compiles Core IR whenever `entryCount >= 1`; non-empty 0-entry graphs succeed as reusable subgraphs (`entryCount == 0`, rejected at `ogmrAdapterValidateGraph` and `ogmrExecutionCreate`). Preserves prior staged authored content, resets `ogmrGraphBuilderGetLastError` on entry (when accepted), and records a structured `OgmrValidationError` whenever validation fails (non-validation failures such as a `NULL` `outGraph` returning `OGMR_STATUS_INVALID_ARGUMENT` or `OGMR_STATUS_OUT_OF_MEMORY` do not produce a validation error).

**Preconditions**

- `builder` and `outGraph` MUST be non-NULL (`*outGraph` cleared to `NULL` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immutable `OgmrGraph` compiled (executable iff `ogmrGraphGetEntryCount(*outGraph) >= 1`). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outGraph == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | Empty 0-node graph (`OGMR_VALIDATION_ERROR_EMPTY_GRAPH`), combined weight sum `> 1 + n * 2^-52`, unreachable measure conversion, or non-contractive infinite-bandwidth cycle (inspectable via `ogmrGraphBuilderGetLastError`). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrGraphBuilderGetLastError`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderGetLastError(OgmrGraphBuilder builder, OgmrValidationError* outError);
```

Copies the most recent structured static validation error stored on `builder` into `*outError` without allocating or mutating builder state. Read-only queries (including `ogmrGraphBuilderGetInstanceNode` and `ogmrGraphBuilderGetLastError`) preserve the stored diagnostic; an accepted mutable builder operation resets the previous diagnostic on entry and records a new structured validation error when validation fails (zeroed initially and after `Clear` or any non-failing mutable operation).

**Preconditions**

- `builder` and `outError` MUST be non-NULL (`*outError` zero-initialized on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Structured validation error copied into `*outError` (`code == OGMR_VALIDATION_ERROR_NONE` if none). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outError == NULL` (`*outError` zeroed when non-NULL). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrGraphBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphBuilderRelease(OgmrGraphBuilder builder);
```

Releases a single-owner mutable `OgmrGraphBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

#### `ogmrGraphAddRef`

```c
OGMR_API void OGMR_CALL ogmrGraphAddRef(OgmrGraph graph);
```

Atomically increments the reference count of an immutable `OgmrGraph` (`NULL`-safe no-op).

**Preconditions**

- `graph` may be `NULL`.

#### `ogmrGraphRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);
```

Atomically decrements the reference count of an immutable `OgmrGraph` (`NULL`-safe no-op; retained internally by dependent GraphBuilders, parent OgmrGraphs, and active Executions).

**Preconditions**

- `graph` may be `NULL`.

#### `ogmrGraphGetNodeCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetNodeCount(OgmrGraph graph);
```

Returns the total number of unified nodes in `graph`, or `0` if `graph == NULL`.

**Preconditions**

- `graph` may be `NULL`.

**Return**: `uint32_t`

#### `ogmrGraphGetNodeAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetNodeAt(OgmrGraph graph, uint32_t index, OgmrNodeInfo* outInfo);
```

Writes read-only metadata and provenance (`id = index + 1`, `instanceId`, `sourceNodeId`) for the `index`-th unified node (0-based) into `*outInfo`. Borrowed `outInfo->params` stays valid while `graph` is alive.

**Preconditions**

- `graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `index < ogmrGraphGetNodeCount(graph)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Node metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`, `outInfo == NULL`, or `index` out of bounds. |

#### `ogmrGraphGetNodeInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetNodeInfo(OgmrGraph graph, OgmrNodeId nodeId, OgmrNodeInfo* outInfo);
```

Writes read-only metadata and provenance for 1-based unified `nodeId` into `*outInfo`. Borrowed `outInfo->params` stays valid while `graph` is alive.

**Preconditions**

- `graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `nodeId != OGMR_NODE_ID_NONE`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Node metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`, `outInfo == NULL`, or `nodeId == OGMR_NODE_ID_NONE`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `nodeId` exceeds `ogmrGraphGetNodeCount(graph)`. |

#### `ogmrGraphGetChannelCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetChannelCount(OgmrGraph graph);
```

Returns the total number of internal channels in `graph`, or `0` if `graph == NULL`.

**Preconditions**

- `graph` may be `NULL`.

**Return**: `uint32_t`

#### `ogmrGraphGetChannelAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetChannelAt(OgmrGraph graph, uint32_t index, OgmrChannelInfo* outInfo);
```

Writes read-only metadata and provenance (`instanceId == 0` for direct channels or owning 1-based child `OgmrInstanceId`) for the `index`-th internal channel (0-based) into `*outInfo`.

**Preconditions**

- `graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `index < ogmrGraphGetChannelCount(graph)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Channel metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`, `outInfo == NULL`, or `index` out of bounds. |

#### `ogmrGraphGetInstanceCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetInstanceCount(OgmrGraph graph);
```

Returns the number of direct child subgraph instances recorded in `graph`, or `0` if `graph == NULL`.

**Preconditions**

- `graph` may be `NULL`.

**Return**: `uint32_t`

#### `ogmrGraphGetInstanceAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetInstanceAt(OgmrGraph graph, uint32_t index, OgmrInstanceInfo* outInfo);
```

Writes read-only metadata for the `index`-th direct child subgraph instance (0-based, `id = index + 1`) into `*outInfo`. Borrowed `outInfo->graph` stays valid while `graph` is alive (call `ogmrGraphAddRef` to retain independently).

**Preconditions**

- `graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `index < ogmrGraphGetInstanceCount(graph)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Child instance metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`, `outInfo == NULL`, or `index` out of bounds. |

#### `ogmrGraphGetInstanceInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetInstanceInfo(OgmrGraph graph, OgmrInstanceId instanceId, OgmrInstanceInfo* outInfo);
```

Writes read-only metadata for 1-based direct child subgraph `instanceId` into `*outInfo`. Borrowed `outInfo->graph` stays valid while `graph` is alive (call `ogmrGraphAddRef` to retain independently).

**Preconditions**

- `graph` and `outInfo` MUST be non-NULL (`*outInfo` zero-initialized on entry).
- `instanceId != OGMR_INSTANCE_ID_NONE`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Child instance metadata written to `*outInfo`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`, `outInfo == NULL`, or `instanceId == OGMR_INSTANCE_ID_NONE`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `instanceId` exceeds `ogmrGraphGetInstanceCount(graph)`. |

#### `ogmrGraphGetEntryCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetEntryCount(OgmrGraph graph);
```

Returns the number of canonical automatic `IN` entries in `graph` (`0` for `graph == NULL` or a valid 0-entry reusable subgraph).

**Preconditions**

- `graph` may be `NULL`.

**Return**: `uint32_t`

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

#### `ogmrGraphDumpJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphDumpJson(OgmrGraph graph, OgmrStringSinkFn sink, void* userdata);
```

Serializes `graph` to canonical flat `ogmr-graph/1.0.0` UTF-8 JSON (see `spec/interface.md` Section 4 and `spec/schemas/`) using its `OgmrContext` allocator, delivers the borrowed UTF-8 slice synchronously to `OgmrStringSinkFn` `sink(userdata, text)`, and frees all temporary buffers before returning.

**Preconditions**

- `graph` and `sink` MUST be non-NULL (`userdata` is forwarded uninterpreted to `sink`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Canonical flat JSON delivered synchronously to `sink`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL` or `sink == NULL`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed while serializing JSON (`sink` not called). |

### Stateless Adapter Building & Lifecycle (23)

#### `ogmrAdapterBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderCreate(OgmrContext context, OgmrAdapterBuilder* outBuilder);
```

Creates a single-owner mutable `OgmrAdapterBuilder` associated with `context` (all callbacks and specialized handlers cleared, `strictFlags = OGMR_ADAPTER_STRICT_NONE`, `unhandledLocusPolicy = OGMR_UNHANDLED_LOCUS_POLICY_REST`).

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

Configures or clears (`NULL` = default `+INFINITY` bandwidth, `outLocus = inLocus`, stay open) the optional global fallback `inChannelOpen` callback on `builder`.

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

Configures or clears (`NULL`) the global fallback `inChannelStep` callback on `builder` (required when global `inChannelOpen`/`inChannelClose` are set or no specialized `IN` handler is registered).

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

Configures or clears (`NULL` = no-op) the optional global fallback `inChannelClose` callback on `builder`.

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

Configures or clears (`NULL`) the global fallback `outChannelOpen` callback on `builder` (invoked only for `OUT(concept)` with `conceptId != 0`; global `OUT` callbacks must be either all 4 set or all 4 `NULL` at build time).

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

Configures or clears (`NULL`) the global fallback `outChannelPulse` callback on `builder` (handles instantaneous `PULSE` with `B_eff == +INFINITY` and discrete `OUT(NONE)`; global `OUT` callbacks must be either all 4 set or all 4 `NULL` at build time).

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

Configures or clears (`NULL`) the global fallback `outChannelStream` callback on `builder` (handles `CONTINUOUS`, `PULSE` with finite `B_eff`, and coalesced continuous `OUT(NONE)`; global `OUT` callbacks must be either all 4 set or all 4 `NULL` at build time).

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

Configures or clears (`NULL`) the global fallback `outChannelClose` callback on `builder` (paired 1:1 with `outChannelOpen` under natural termination and cancellation; `ogmrExecutionRelease` skips callbacks; never called for `OUT(NONE)`; global `OUT` callbacks must be either all 4 set or all 4 `NULL` at build time).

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

Configures or clears the optional global N-ary `mergeLoci` callback on `builder` (invoked when no locus-specific `mergeLociForLocus` override applies). Core uses the deterministic first-maximum-weight fallback whenever `mergeLoci` is `NULL`, returns `OGMR_FALSE`, or does not call `ogmrLocusSinkWrite` successfully.

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to select the deterministic first-maximum-weight fallback).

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

Configures or clears (`NULL`) the optional runtime clamping, activation-limit, and unhandled-locus `diagnostic` callback on `builder`.

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to disable diagnostics).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetCancelResidual`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetCancelResidual(OgmrAdapterBuilder builder, OgmrCancelResidualFn fn);
```

Configures or clears (`NULL` suppresses `cancelResidual` notifications only; open-channel `inChannelClose` / `outChannelClose` callbacks still run during `ogmrExecutionCancel`) the optional topology-agnostic `cancelResidual` callback on `builder`.

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to suppress `cancelResidual` notifications while still running open-channel close callbacks during `ogmrExecutionCancel`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetStrictFlags`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetStrictFlags(OgmrAdapterBuilder builder, uint32_t strictFlags);
```

Configures the 5-bit `OgmrAdapterStrictFlags` bitmask on `builder` controlling which global or wildcard fallbacks are permitted during static graph validation and runtime handler dispatch (default `OGMR_ADAPTER_STRICT_NONE = 0`; reset to `0` by `ogmrAdapterBuilderClear`). Rejects any unknown bit outside `OGMR_ADAPTER_STRICT_ALL` (`0x1F`).

**Preconditions**

- `builder` MUST be non-NULL.
- `(strictFlags & ~OGMR_ADAPTER_STRICT_ALL) == 0`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Strict flags updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or unknown bit set (`(strictFlags & ~OGMR_ADAPTER_STRICT_ALL) != 0`). |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetUnhandledLocusPolicy`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetUnhandledLocusPolicy(OgmrAdapterBuilder builder, OgmrUnhandledLocusPolicy policy);
```

Configures the runtime routing policy applied when an arriving `OUT(concept)` channel's classified `locusTag` has no matching handler (default `OGMR_UNHANDLED_LOCUS_POLICY_REST`; reset to `REST` by `ogmrAdapterBuilderClear`).

**Preconditions**

- `builder` MUST be non-NULL.
- `policy` MUST be `OGMR_UNHANDLED_LOCUS_POLICY_REST` (`0`) or `OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE` (`1`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Unhandled-locus policy updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or unknown `policy` enumerator. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetClassifyLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetClassifyLocus(OgmrAdapterBuilder builder, OgmrClassifyLocusFn fn);
```

Configures or clears (`NULL` = disabled, treating every locus as tag `0`) the optional stateless `classifyLocus` callback on `builder`. When `NULL`, locus-specific `(locusTag != 0)` handlers and `mergeLociForLocus` overrides are unreachable and excluded from static graph coverage.

**Preconditions**

- `builder` MUST be non-NULL (`fn` may be `NULL` to disable locus classification).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Classifier callback updated. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |

#### `ogmrAdapterBuilderSetInHandler`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInHandler(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId, const OgmrInHandler* handler);
```

Registers, replaces, or removes (`handler == NULL`, idempotent) a specialized `IN` channel handler bundle for `(locusTag, measureId)` on `builder` (`locusTag == 0` matches any locus; `measureId` MUST be non-zero). Precedence at channel open: `(L, m)` [when `L != 0`] > `(0, m)` > global `(0, 0)` [when `!STRICT_IN`].

**Preconditions**

- `builder` MUST be non-NULL and `measureId != OGMR_MEASURE_ID_NONE`.
- If `handler != NULL`, `handler->step` MUST be non-NULL (`handler->open` and `handler->close` are optional); `handler == NULL` removes any registration for `(locusTag, measureId)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Specialized IN handler registered, replaced, or removed. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, `measureId == OGMR_MEASURE_ID_NONE`, or `handler != NULL && handler->step == NULL`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed while inserting handler entry. |

#### `ogmrAdapterBuilderSetOutHandler`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutHandler(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId, OgmrConceptId conceptId, const OgmrOutHandler* handler);
```

Registers, replaces, or removes (`handler == NULL`, idempotent) a specialized `OUT` handler bundle for `(locusTag, measureId, conceptId)` on `builder`. When `conceptId != 0` (`OUT(concept)`), `locusTag` and `measureId` may be `0` or non-zero and `handler != NULL` requires all four callbacks (`open`, `pulse`, `stream`, `close`) non-NULL. When `conceptId == 0` (`OUT(NONE)`), keys `(0, 0, 0)`, `(0, m, 0)`, and `(L, m, 0)` are valid while `(L != 0, 0, 0)` is rejected to prevent diamond ambiguity, and `handler != NULL` requires `open == NULL && close == NULL && pulse != NULL && stream != NULL`.

**Preconditions**

- `builder` MUST be non-NULL.
- When `conceptId == OGMR_CONCEPT_ID_NONE`, `(locusTag != 0 && measureId == OGMR_MEASURE_ID_NONE)` is forbidden.
- If `handler != NULL`: for `conceptId != 0`, `open`, `pulse`, `stream`, and `close` MUST all be non-NULL; for `conceptId == 0`, `open` and `close` MUST be `NULL` while `pulse` and `stream` MUST be non-NULL.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Specialized OUT handler registered, replaced, or removed. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`, forbidden `OUT(NONE)` key `(locusTag != 0, 0, 0)`, or invalid NULL/non-NULL callback combination in `*handler`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed while inserting handler entry. |

#### `ogmrAdapterBuilderSetMergeLociForLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetMergeLociForLocus(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMergeLociFn fn);
```

Registers, replaces, or removes (`fn == NULL`, idempotent) a locus-specific `mergeLoci` override for non-zero `locusTag` on `builder`. Invoked when `classifyLocus != NULL` and all `entryCount >= 2` incoming merge entries classify to the same non-zero `locusTag` (if that override returns `OGMR_FALSE` or omits a successful `ogmrLocusSinkWrite`, Core falls back directly to the deterministic first-maximum-weight entry without invoking global `mergeLoci`); otherwise Core falls back to global `mergeLoci` and then the deterministic first-maximum-weight fallback.

**Preconditions**

- `builder` MUST be non-NULL and `locusTag != 0` (`fn == NULL` removes any override for `locusTag`).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Locus-specific mergeLoci override updated or removed. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `locusTag == 0`. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed while inserting override entry. |

#### `ogmrAdapterBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderClear(OgmrAdapterBuilder builder);
```

Clears all global callbacks, specialized `IN`/`OUT` handlers, `classifyLocus`, `mergeLociForLocus` overrides, resets `strictFlags` to `OGMR_ADAPTER_STRICT_NONE` (`0`) and `unhandledLocusPolicy` to `OGMR_UNHANDLED_LOCUS_POLICY_REST` (`0`), while retaining its `OgmrContext` binding. Previously built `OgmrAdapter` handles are unaffected.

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

Validates global/specialized handler completeness and compiles a stateless immutable `OgmrAdapter` reusable across Executions and worlds. Global `IN` fallback must be either valid (`inChannelStep != NULL`) or completely unset (`inChannelOpen == NULL && inChannelStep == NULL && inChannelClose == NULL` with at least one `ogmrAdapterBuilderSetInHandler` registration). Global `OUT` fallback must be either complete (all four of `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose` non-NULL) or completely unset (all four `NULL`). Partial global `IN` or `OUT` callback sets and adapters with no global or specialized `IN` handler are rejected with `OGMR_STATUS_VALIDATION_FAILED`. Leaves `builder` intact.

**Preconditions**

- `builder` and `outAdapter` MUST be non-NULL (`*outAdapter` cleared to `NULL` on entry).
- Global `IN` callbacks must either provide `inChannelStep != NULL` or leave all three global `IN` callbacks `NULL` with at least one specialized `IN` handler registered.
- Global `OUT` callbacks (`outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`) must be either all 4 non-NULL or all 4 `NULL`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Immutable stateless `OgmrAdapter` compiled and written to `*outAdapter`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` or `outAdapter == NULL`. |
| `OGMR_STATUS_VALIDATION_FAILED` | Partial global `IN` callback set (`inChannelStep == NULL` while `inChannelOpen` or `inChannelClose` is non-NULL), partial global `OUT` callback set (1 to 3 of the 4 global `OUT` callbacks set), or neither global `inChannelStep` nor any specialized `IN` handler is configured. |
| `OGMR_STATUS_REENTRANT_CALL` | Same-thread allocator callback reentry into `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrAdapterBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrAdapterBuilderRelease(OgmrAdapterBuilder builder);
```

Releases a single-owner mutable `OgmrAdapterBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

#### `ogmrAdapterAddRef`

```c
OGMR_API void OGMR_CALL ogmrAdapterAddRef(OgmrAdapter adapter);
```

Atomically increments the reference count of a stateless immutable `OgmrAdapter` (`NULL`-safe no-op).

**Preconditions**

- `adapter` may be `NULL`.

#### `ogmrAdapterValidateGraph`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterValidateGraph(OgmrAdapter adapter, OgmrGraph graph, OgmrValidationError* outError);
```

Pure, thread-safe read-only pre-flight check performing the exact static coverage validation run by `ogmrExecutionCreate`. Verifies that `adapter` and `graph` share the same `OgmrContext`, `ogmrGraphGetEntryCount(graph) >= 1`, and every automatic `IN` entry, `OUT(concept)` node, and static `OUT(NONE)` emission requirement is covered on the compiled projected graph under `adapter`'s `strictFlags`, `classifyLocus`, and `unhandledLocusPolicy` (locus-specific `L != 0` handlers never satisfy static coverage when `classifyLocus == NULL` or `OGMR_ADAPTER_STRICT_LOCUS_TOTAL` is enabled). Static `OUT(NONE)` requirements cover all five emission sources: (1) incomplete projected routing splits (`< 1.0` after binary64 1-ULP downward projection on conceptless `NONE` or concept `MATCH`/`REST`), (2) LIF threshold storage or positive leakage (`threshold > 0.0` or `leak > 0.0`), (3) lossy measure conversion hops along positive-weight edges' canonical routes (including intermediate hop source measures attributed to the edge's source `nodeId`), (4a) non-LIF nodes reachable along zero-latency positive-weight non-LIF edges from any directed non-LIF zero-latency cycle (quantum cutoff) and (4b) concept nodes lying on any positive-weight infinite-bandwidth directed cycle including LIF-mediated cycles (blocked re-entry), and (5) concept nodes with uncovered `(0, m, c)` dispatch when `unhandledLocusPolicy == OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE`. When `outError != NULL`, zeroes `*outError` on entry and populates structured failure fields on `OGMR_STATUS_VALIDATION_FAILED`.

**Preconditions**

- `adapter` and `graph` MUST be non-NULL and belong to the same `OgmrContext`.
- `outError` is optional (`NULL` permitted; if non-NULL, zero-initialized to `OGMR_VALIDATION_ERROR_NONE` on entry).

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | `graph` is executable (`entryCount >= 1`) and fully covered by `adapter` under its configured `strictFlags`, `classifyLocus`, and `unhandledLocusPolicy` (`*outError` zeroed if non-NULL). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `adapter == NULL`, `graph == NULL`, or cross-Context `adapter` / `graph`. |
| `OGMR_STATUS_VALIDATION_FAILED` | `graph` has zero automatic `IN` entries (`OGMR_VALIDATION_ERROR_EMPTY_GRAPH`), or an automatic `IN` entry (`OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE`), `OUT(concept)` node (`OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT`), or `OUT(NONE)`-emitting node/conversion hop (`OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE`) lacks static coverage (`*outError` populated if non-NULL). |

#### `ogmrAdapterRelease`

```c
OGMR_API void OGMR_CALL ogmrAdapterRelease(OgmrAdapter adapter);
```

Atomically decrements the reference count of a stateless immutable `OgmrAdapter` (`NULL`-safe no-op; retained internally by active Executions).

**Preconditions**

- `adapter` may be `NULL`.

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `context` is a live callback token belonging to another `OgmrContext`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `inChannelOpen` / `outChannelOpen` scope. |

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`, `context` is a live callback token belonging to another `OgmrContext`, or `outLocus.size > 0 && outLocus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `inChannelOpen` / `outChannelOpen` scope. |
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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `context` is a live callback token belonging to another `OgmrContext`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `inChannelOpen` / `outChannelOpen` scope. |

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `context` is a live callback token belonging to another `OgmrContext`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `inChannelStep` scope. |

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`, `context` is a live callback token belonging to another `OgmrContext`, or `outLocus.size > 0 && outLocus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `inChannelStep` scope. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

#### `ogmrInChannelContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextClose(OgmrInChannelContext context);
```

Schedules `IN` channel closure at the end of the current `inChannelStep` callback and delivers optional `inChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`.

**Preconditions**

- `context` MUST be the live token of an active `inChannelStep` invocation.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Schedules `inChannelClose(BY_WORLD)` at the end of the current `inChannelStep` callback. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` or `context` is a live callback token belonging to another `OgmrContext`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `inChannelStep` scope. |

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` (including read-only `OUT(NONE)` invocations) or `context` is a live callback token belonging to another `OgmrContext`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `outChannelPulse` / `outChannelStream` scope. |

#### `ogmrOutChannelContextAddMatch`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextAddMatch(OgmrOutChannelContext context, OgmrBytesView hitLocus, double gain);
```

Appends a target coupling share (`gain >= 0.0`) on an `OUT(concept)` `outChannelPulse` or `outChannelStream` call, applied to the unconsumed residual pool (plus unsealed remainder on close); if the gains appended during that single output callback sum above `1.0`, Core normalizes them proportionally with `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`.

**Preconditions**

- `context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`.
- `hitLocus.size == 0 || hitLocus.data != NULL`; `gain` finite and `>= 0.0`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Match entry appended. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` (including read-only `OUT(NONE)` invocations), `context` is a live callback token belonging to another `OgmrContext`, invalid `hitLocus`, or `gain` is `NaN`, `+-INFINITY`, or `< 0.0`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `outChannelPulse` / `outChannelStream` scope. |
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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` (including read-only `OUT(NONE)` invocations), `context` is a live callback token belonging to another `OgmrContext`, or `outLocus.size > 0 && outLocus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `outChannelPulse` / `outChannelStream` scope. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

#### `ogmrOutChannelContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextClose(OgmrOutChannelContext context);
```

On `outChannelStream`, schedules channel closure (`OGMR_CLOSE_REASON_BY_WORLD`) and `q_after` unsealing into the `MATCH`/`REST` pool (`PULSE` origin) at the end of the current output settlement, before subsequent cascade processing. During `outChannelPulse`, performs a pure no-op returning `OGMR_STATUS_OK` (pulse channels always close with `OGMR_CLOSE_REASON_DEPLETED`).

**Preconditions**

- `context` MUST be the live non-NULL token of an active `outChannelPulse` or `outChannelStream` invocation on `OUT(concept)`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Close scheduled (`outChannelStream`) or no-op accepted (`outChannelPulse`). |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` (including read-only `OUT(NONE)` invocations) or `context` is a live callback token belonging to another `OgmrContext`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `outChannelPulse` / `outChannelStream` scope. |

#### `ogmrLocusSinkWrite`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);
```

Copies a merged locus payload into an active `OgmrLocusSink` during `mergeLoci` (last successful write wins). Core falls back to the deterministic first-maximum-weight input locus whenever `mergeLoci` is `NULL`, returns `OGMR_FALSE`, or does not call `ogmrLocusSinkWrite` successfully.

**Preconditions**

- `sink` MUST be the live non-NULL token of an active `mergeLoci` invocation.
- `locus.size == 0 || locus.data != NULL`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Locus written to sink. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `sink == NULL`, `sink` is a live callback token belonging to another `OgmrContext`, or `locus.size > 0 && locus.data == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | Expired token or called outside active `mergeLoci` scope. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Failed to copy locus buffer. |

### Execution Lifecycle (5)

#### `ogmrExecutionCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCreate(OgmrGraph graph, OgmrAdapter adapter, const OgmrExecutionDesc* desc, OgmrExecution* outExecution);
```

Creates an `ACTIVE` `OgmrExecution` binding executable `graph` (`ogmrGraphGetEntryCount(graph) >= 1`) and `adapter` (copying `*desc` and `initialLocus` bytes). Runs the exact static graph coverage check of `ogmrAdapterValidateGraph` before allocating execution state, and invokes no Adapter callbacks; automatic `IN` channels open on the first step. Rejects valid 0-entry reusable graphs and uncovered graphs under `adapter`'s `strictFlags`, `classifyLocus`, and `unhandledLocusPolicy` with `OGMR_STATUS_VALIDATION_FAILED`.

**Preconditions**

- `graph`, `adapter`, and `outExecution` MUST be non-NULL (`*outExecution` cleared to `NULL` on entry), and `graph` and `adapter` MUST belong to the same `OgmrContext`.
- `graph` MUST have at least one automatic `IN` entry (`ogmrGraphGetEntryCount(graph) >= 1`) and pass `ogmrAdapterValidateGraph(adapter, graph, ...)`.
- `desc` may be `NULL` (empty `initialLocus`, `sourceTag = 0`, `OGMR_STEP_MODE_FIXED`); if non-NULL, `initialLocus` and `stepMode` MUST be valid.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Active Execution created and written to `*outExecution`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL required pointer, cross-Context `graph` / `adapter`, invalid `initialLocus`, or unknown `stepMode`. |
| `OGMR_STATUS_VALIDATION_FAILED` | `graph` has zero automatic `IN` entries (`ogmrGraphGetEntryCount(graph) == 0`), or `adapter` fails static graph coverage validation under its configured `strictFlags`, `classifyLocus`, and `unhandledLocusPolicy` (inspectable via `ogmrAdapterValidateGraph`). |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrExecutionStep`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionStep(OgmrExecution execution, double dTau, void* userdata);
```

Advances an `ACTIVE` Execution by `dTau >= 0.0`, forwarding `userdata` to every Adapter callback invoked during the call. A zero-duration step (`dTau == 0.0`) provides zero finite-bandwidth transfer capacity: open `IN` channels still receive zero-budget steps, instantaneous work and explicit closure/unsealing may run, and Stage 3 protects continuous concept channels from ordinary depletion closure (see Tier 1 Section 4).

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

Cancels an `ACTIVE` Execution, delivering `inChannelClose` / `outChannelClose` with `OGMR_CLOSE_REASON_CANCELLED` and `userdata` to all open `IN` and `OUT(concept)` channels, then draining all positive held residual measure in canonical four-pass order (`outChannels`, `nodeAcc`, `intBufs`, `pendingTokens`) into the `cancelled` ledger column while invoking optional `cancelResidual` (without stepping or cascading), zeroing physical held measure, and transitioning to `CANCELLED`. Binary64 overflow chunking, downward projection, and sub-`DBL_TRUE_MIN` omission for drained residual slots follow Section 1.1.

**Preconditions**

- `execution != NULL` and `execution` is `OGMR_EXECUTION_STATE_ACTIVE`.
- `userdata` is forwarded uninterpreted to `inChannelClose`, `outChannelClose`, and optional `cancelResidual` callbacks for the duration of this call.
- MUST NOT be called reentrantly from inside an Adapter callback executing on `execution`.

**Status Codes**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | All open channels closed with `CANCELLED`, positive held residuals drained into `cancelled` (and delivered to optional `cancelResidual`), and Execution transitioned to `CANCELLED`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `execution == NULL`. |
| `OGMR_STATUS_INVALID_STATE` | `execution` has already reached `FINISHED` or `CANCELLED`. |
| `OGMR_STATUS_REENTRANT_CALL` | Invoked from inside an Adapter callback executing on `execution`. |

#### `ogmrExecutionGetState`

```c
OGMR_API OgmrExecutionState OGMR_CALL ogmrExecutionGetState(OgmrExecution execution);
```

Returns `OGMR_EXECUTION_STATE_FINISHED` (`0`) for `NULL` or naturally drained Executions, `OGMR_EXECUTION_STATE_ACTIVE` (`1`), or `OGMR_EXECUTION_STATE_CANCELLED` (`2`). Accepts `NULL` or a live handle only (never a released handle).

**Preconditions**

- `execution` MUST be `NULL` or a live (unreleased) `OgmrExecution` handle.

**Return**: `OgmrExecutionState`

#### `ogmrExecutionRelease`

```c
OGMR_API void OGMR_CALL ogmrExecutionRelease(OgmrExecution execution);
```

Destroys `execution` (`NULL`-safe no-op) without invoking Adapter callbacks, ending the handle's usable lifetime. Call `ogmrExecutionCancel` beforehand if open channels require close notifications.

**Preconditions**

- `execution` may be `NULL`; MUST NOT be called from inside an Adapter callback executing on `execution` (if violated, Core treats the call as a no-op leaving `execution` intact).

---

## 7. Minimal C11 Usage Example

Self-contained C11 example covering context creation, lexicon registration, two-node graph compilation, stateless adapter setup, a single-step execution loop, and cleanup.

```c
#include <ogmr/ogmr.h>

static void OGMR_CALL on_in_channel_step(void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ctx) {
    (void)ud; (void)info;
    ogmrInChannelContextSupply(ctx, 100.0); /* supply 100 units into the continuous IN stream */
    ogmrInChannelContextClose(ctx);         /* and close IN */
}

static void OGMR_CALL on_out_channel_open(void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
    (void)ud; (void)info; (void)ctx;
    /* Optional: inspect info->flowKind (CONTINUOUS vs PULSE) and configure B_eff or outLocus */
}

static void OGMR_CALL on_out_channel_pulse(void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* discrete read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void OGMR_CALL on_out_channel_stream(void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* continuous read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void OGMR_CALL on_out_channel_close(void* ud, const OgmrOutChannelCloseInfo* info) {
    (void)ud; (void)info; /* revert reversible modulations using info->channelId / info->outLocus */
}

void run_example(void) {
    OgmrContext ctx = NULL;
    OgmrLexiconBuilder lb = NULL;
    OgmrLexicon lex = NULL;
    OgmrGraphBuilder gb = NULL;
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

    if (ogmrGraphBuilderCreate(lex, &gb) != OGMR_STATUS_OK) goto cleanup;
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    if (ogmrGraphBuilderAddNode(gb, &inDesc, &nIn) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrGraphBuilderAddNode(gb, &burnDesc, &nBurn) != OGMR_STATUS_OK) goto cleanup;

    /* bandwidth = 0.0 lowers to infinite (+INFINITY) capacity */
    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, 0.0 };
    if (ogmrGraphBuilderAddChannel(gb, &edge) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrGraphBuilderBuild(gb, &graph) != OGMR_STATUS_OK) goto cleanup;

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
    ogmrGraphBuilderRelease(gb);
    ogmrLexiconRelease(lex);
    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
}
```

---

## 8. Formal Verification and ABI TCB

C11 enum widths, 64-bit struct layouts, macro values, and typed function/callback signatures are verified alongside Lean 4 backing theorems and audited ABI/host TCB obligations in the verification appendix.

- [Tier 3 C11 ABI TCB Inventory → verification.md#tcb-tier3](verification.md#tcb-tier3)
- [Per-Function Proof & TCB Matrix → verification.md#backing-capi](verification.md#backing-capi)

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`).*
