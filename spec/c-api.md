# OGMR C11 Surface API & Binary ABI Specification (v0.9.0)

> Authoritative C11 Header Contract (`native/include/ogmr/ogmr.h`), API-Level Adapter Restrictions, and Verified 64-Bit ABI

This document is the authoritative interface and binary ABI specification for [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (`v0.9.0`). It specifies all 12 opaque pointer handles, 4 value IDs, **API-level Adapter callback restrictions and runtime safety firewalls**, 7 fixed-width 4-byte enumerations, 16 verified 64-bit standard-layout structures, and all 38 exported C11 functions.

For the host-language-independent mathematical protocol, Core IR lowering, and conceptual world model, see [ogmr.md](ogmr.md).

## Table of Contents

- [Formal Verification Summary](#formal-verification-summary)
- [1. Header Conventions, General ABI Contracts, and Custom Allocator](#1-header-conventions-general-abi-contracts-and-custom-allocator)
- [2. Opaque Handle Model, Value IDs, and Multi-Run Isolation](#2-opaque-handle-model-value-ids-and-multi-run-isolation)
- [3. API-Level Adapter Restrictions and Runtime Safety Firewall](#3-api-level-adapter-restrictions-and-runtime-safety-firewall)
- [4. Authoritative Enumerations (7 `*_FORCE32` 4-Byte Enums)](#4-authoritative-enumerations-7-_force32-4-byte-enums)
- [5. Standard-Layout Structures and Verified 64-Bit Binary ABI (16 Structs)](#5-standard-layout-structures-and-verified-64-bit-binary-abi-16-structs)
- [6. Complete Exported Function Reference (38 Functions)](#6-complete-exported-function-reference-38-functions)
- [7. Minimal Complete C11 Usage Sketch](#7-minimal-complete-c11-usage-sketch)

## Formal Verification Summary

| Verification Dimension | Kernel-Reflected Result |
|---|---|
| Exported C11 Functions | `38` |
| Opaque Handles / Value IDs | `12` / `4` |
| Fixed-Width 4-Byte Enums (`*_FORCE32`) | `7` (`sizeof == 4`) |
| Standard-Layout Structs (64-Bit Layouts Proved) | `16` |
| Reflected C11 Contract Declarations (`@[ogmr_spec]`) | `8` |
| Foundational Axioms Used | `propext`, `Classical.choice`, `Quot.sound` |

---

## 1. Header Conventions, General ABI Contracts, and Custom Allocator

- **Version Macros**: `OGMR_VERSION_MAJOR = 0`, `OGMR_VERSION_MINOR = 9`, `OGMR_VERSION_PATCH = 0`;
- **Linkage & Calling Convention**: Every exported function uses `OGMR_API <ret> OGMR_CALL <name>(...)`;
- **Scalar Sentinels**: `OgmrBool` is a 4-byte `uint32_t` (`OGMR_FALSE = 0`, `OGMR_TRUE = 1`); `OGMR_STRLEN = SIZE_MAX` instructs `OgmrStringView` to measure a NUL-terminated C string via `strlen`.

### 1.1 General ABI Contracts

- **Output-Pointer Entry Clearing**: Every function accepting a non-NULL output handle or ID pointer (`out*`) unconditionally clears it to `NULL` or `0` (`OGMR_*_ID_NONE`) on entry before validating any other arguments.
- **NULL-Safe Release & Order Independence**: All eight `ogmr*Release` functions accept `NULL` as a safe no-op. Compiled immutable assets (`OgmrLexicon`, `OgmrPattern`, `OgmrGraph`) are retained internally by dependent objects and may be released in any order.
- **16-Byte Locus Alignment Guarantee**: Every non-empty `OgmrBytesView.data` passed by Core to an Adapter callback is aligned to at least `alignof(max_align_t)` (16 bytes on 64-bit platforms; `data == NULL` when `size == 0`), allowing direct safe casts to standard-layout structs.
- **Count-Before-Pointer Spans**: All array spans follow the count-before-pointer convention (`count`, `ptr`), requiring `count == 0 || ptr != NULL`.
- **Concurrency & Thread-Safety Model**: Compiled immutable assets (`OgmrLexicon`, `OgmrPattern`, `OgmrGraph`) may be shared concurrently across threads without locks. Mutable builders, `OgmrContext` ID allocation, and each `OgmrRun` require external synchronization if shared across threads.

### 1.2 Custom Memory Allocator Contract (`OgmrAllocator`)

- When `OgmrContextDesc.allocator` is non-NULL, all three callbacks (`allocate`, `reallocate`, `deallocate`) MUST be non-NULL; otherwise `ogmrContextCreate` returns `OGMR_STATUS_INVALID_ARGUMENT`.
- Core guarantees `alignment` is always a non-zero power of 2; `size` is NOT guaranteed to be a multiple of `alignment`.
- `allocate` and `reallocate` are never called with `size == 0` or `newSize == 0`. `reallocate` receives a non-NULL `ptr` with its original `(oldSize, alignment)` and MUST leave `ptr` untouched if it returns `NULL`. `deallocate` is never called with `NULL`.
- `allocator.userdata` MUST outlive `OgmrContext` and every Lexicon, Pattern, Graph, Builder, and Run derived from it.

---

## 2. Opaque Handle Model, Value IDs, and Multi-Run Isolation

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

### 2.3 Formal Object Model and Multi-Run Isolation Contracts

#### First-Class Arena-Owned Channel Handles

First-class opaque boundary channel identity (`OgmrChannel` in C11). Every boundary channel
is allocated inside its owning `OgmrRun` arena and remains memory-valid until `ogmrRunRelease`
(with `NULL` reserved as the sentinel for none). `getRun` resolves the owning Run in $O(1)$, and
handles belonging to distinct concurrent Runs never collide even when local slot indices match.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.ChannelHandle</code>)</summary>

```lean
structure OGMR.ChannelHandle where
  runId : Nat
  slotId : Nat
```

</details>

#### Multi-Run Context and Concurrent Isolation

A single `OgmrContext` may host arbitrarily many concurrent `OgmrRun` instances sharing one
mutable host World $W$. Each Run owns an independent execution state, its own monotonic collision-free
`OgmrChannel` arena, and its own verified `RunInv`. Mutable operations on one Run never corrupt or
inspect the internal state of any other concurrent Run.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.ApiContract.MultiRunContext</code>)</summary>

```lean
structure OGMR.ApiContract.MultiRunContext (nM : Nat) (nC : Nat) (nCV : Nat) (cg : OGMR.CoreGraph nM nC nCV) (W : Type) (Locus : Type) where
  world : W
  nextRunId : Nat
  runs : List (OGMR.ApiContract.RunEntry cg Locus)
  inCallbackRunId : Option Nat
```

</details>

#### Zero-Callback Run Creation and Release

`ogmrRunCreate` and `ogmrRunRelease` NEVER invoke any Adapter callback (including `openChannel`,
`stepChannel`, `closeChannel`, `mergeLoci`, or `onDiagnostic`) and never dereference `adapter.userdata`.
Automatic `IN` channels open deterministically on the first `ogmrRunStep` call; callers wishing to
deliver explicit `CANCELLED` close callbacks prior to destruction must call `ogmrRunCancel` before
`ogmrRunRelease`. This eliminates constructor/destructor ordering bugs and use-after-free hazards.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks</code>)</summary>

```lean
theorem OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : OGMR.ApiContract.MultiRunContext cg W Locus) (initLocus : Locus)
    (sourceTag runId : Nat),
    (OGMR.ApiContract.ctxCreateRun ctx initLocus sourceTag).fst.world = ctx.world ∧
      (OGMR.ApiContract.ctxReleaseRun ctx runId).world = ctx.world
```

</details>

#### Cross-Run State Isolation on Step and Wake

Stepping or waking any active Run inside a multi-run `OgmrContext` preserves context-wide
invariants (`ContextInv`) and every Run's `RunInv`, while leaving the state of every other
concurrent Run (`otherId ≠ targetRunId`) strictly untouched.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv</code>)</summary>

```lean
theorem OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) {cg : OGMR.CoreGraph nM nC nCV}
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (ctx ctx' : OGMR.ApiContract.MultiRunContext cg W Locus) (runId : Nat) (dTau : Rat),
    OGMR.ApiContract.ContextInv ctx →
      OGMR.ApiContract.ctxStepRun clex adp cfg ctx runId dTau = Except.ok ctx' →
        OGMR.ApiContract.ContextInv ctx' ∧
          ∀ (otherId : Nat),
            otherId ≠ runId →
              OGMR.ApiContract.ctxFindLiveRun ctx' otherId =
                OGMR.ApiContract.ctxFindLiveRun ctx otherId
```

</details>

---

## 3. API-Level Adapter Restrictions and Runtime Safety Firewall

An Adapter supplies three required callbacks (`openChannel`, `stepChannel`, `closeChannel`) and two optional callbacks (`mergeLoci`, `onDiagnostic`). At the C11 API layer, Core enforces per-Run non-reentrancy, stack-frame callback token scoping, the unrefusable terminal `OUT(NONE)` sink firewall, and IEEE-754 value clamping so host misuse or out-of-range returns never violate conservation or memory safety.

### 3.1 Formal Non-Reentrancy, Status Dispatch, and Sink Firewall Theorems

#### Per-Run Non-Reentrancy Guard

Non-reentrancy is enforced strictly per `OgmrRun`: invoking `ogmrRunStep`, `ogmrRunCancel`, or
`ogmrChannelWake` targeting a Run that is currently executing an Adapter callback unconditionally
returns `OGMR_STATUS_REENTRANT_CALL` without mutating state. Concurrent calls targeting a **distinct**
Run remain completely independent.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.ApiContract.api_channelWake_reentrant_sameRun_rejected</code>)</summary>

```lean
theorem OGMR.ApiContract.api_channelWake_reentrant_sameRun_rejected :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : OGMR.ApiContract.MultiRunContext cg W Locus) (ch : OGMR.ChannelHandle),
    ch.slotId ≠ 0 →
      ctx.inCallbackRunId = some ch.runId →
        OGMR.ApiContract.ctxChannelWake ctx (some ch) =
          Except.error OGMR.ApiStatus.reentrantCall
```

</details>

#### Status Validation and Terminal-Run Rejection

Runtime entry points enforce strict status discrimination before mutating any state or invoking
any Adapter callback:

- Passing a negative time increment ($\Delta\tau < 0$, or `NaN` / $\pm\infty$ in C11) to step,
  or passing a `NULL` / foreign handle to wake, returns `OGMR_STATUS_INVALID_ARGUMENT`.
- Calling `ogmrRunStep`, `ogmrRunCancel`, or `ogmrChannelWake` on a Run that has already reached
  `FINISHED` or `CANCELLED` returns `OGMR_STATUS_INVALID_STATE` with zero side effects.
- Calling `ogmrChannelWake` on an `ACTIVE` Run succeeds if and only if the target handle refers to
  an open `IN` or `OUT(concept)` channel; otherwise it returns `OGMR_STATUS_INVALID_STATE`.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.engine_status_checks_exact</code>)</summary>

```lean
theorem OGMR.engine_status_checks_exact :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg W Locus),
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
          OGMR.wakeChannelChecked vr none = Except.error OGMR.ApiStatus.invalidArgument ∧
            (vr.run.status = OGMR.RunStatus.active →
              ∀ (ch : OGMR.ChannelHandle),
                ch.slotId ≠ 0 →
                  ch.runId = vr.run.runId →
                    OGMR.wakeChannelChecked vr (some ch) =
                      if OGMR.isOpenWakeTarget vr.run ch.slotId = true then
                        Except.ok (OGMR.wakeChannelCore vr ch)
                      else Except.error OGMR.ApiStatus.invalidState)
```

</details>

#### Arena-Safe Closed and Terminal-Sink Channel Rejection

Because every `OgmrChannel` is allocated inside its owning `OgmrRun`'s arena, handles for closed
channels and terminal `OUT(NONE)` sinks remain memory-valid until `ogmrRunRelease`. Calling
`ogmrChannelWake` on a closed channel, a terminal `OUT(NONE)` sink, or a Run that is no longer
`ACTIVE` safely returns `OGMR_STATUS_INVALID_STATE` with zero use-after-free risk.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState</code>)</summary>

```lean
theorem OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : OGMR.ApiContract.MultiRunContext cg W Locus) (ch : OGMR.ChannelHandle)
    (e : OGMR.ApiContract.RunEntry cg Locus),
    ch.slotId ≠ 0 →
      ctx.inCallbackRunId ≠ some ch.runId →
        OGMR.ApiContract.ctxFindLiveRun ctx ch.runId = some e →
          e.state.status ≠ OGMR.RunStatus.active ∨
              OGMR.isOpenWakeTarget e.state ch.slotId = false →
            OGMR.ApiContract.ctxChannelWake ctx (some ch) =
              Except.error OGMR.ApiStatus.invalidState
```

</details>

#### Unrefusable Terminal Sink Callback Firewall

Terminal `OUT(NONE)` channels (`conceptId = none`) form an **unrefusable dissipation firewall**:
regardless of what raw bandwidth, amount, locus update, match reports, or close requests an Adapter
produces during `openChannel` or `stepChannel` on a terminal sink, the Core ignores them completely
and routes the full dissipated measure to `ledger.unhandled`. At the C11 API level, calling
`ogmrOpenContextSetLocus`, `ogmrOpenContextClose`, `ogmrStepContextSetLocus`, `ogmrStepContextAddMatch`,
`ogmrStepContextClose`, or `ogmrChannelWake` on a terminal `OUT(NONE)` sink returns
`OGMR_STATUS_INVALID_STATE`.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.engine_unhandled_unrefusable_firewall</code>)</summary>

```lean
theorem OGMR.engine_unhandled_unrefusable_firewall :
  ∀ {nM nC : Nat} {W1 W2 Locus : Type} (adp1 : OGMR.Adapter nM nC W1 Locus) (w1 : W1)
    (adp2 : OGMR.Adapter nM nC W2 Locus) (w2 : W2) (nextId : Nat)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat)
    (locus : Locus) (persistKey : Option OGMR.UnhandledKey) (srcTag : optParam Nat 0)
    (runId : optParam Nat 1),
    have r1 :=
      OGMR.emitUnhandled adp1 w1 nextId chs m dTau amt locus persistKey srcTag runId;
    have r2 :=
      OGMR.emitUnhandled adp2 w2 nextId chs m dTau amt locus persistKey srcTag runId;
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

</details>

### 3.2 Scoped Callback Context Validity Matrix

| Function | `IN` Channel | `OUT(concept)` Channel | Terminal `OUT(NONE)` | Out of Scope |
|---|---|---|---|---|
| `ogmrOpenContextSetLocus` | Allowed | Allowed | INVALID_STATE | INVALID_STATE |
| `ogmrOpenContextClose` | Allowed (closes BY_WORLD) | Allowed (skips step -> REST) | INVALID_STATE | INVALID_STATE |
| `ogmrStepContextSetLocus` | Allowed | Allowed | INVALID_STATE | INVALID_STATE |
| `ogmrStepContextAddMatch` | INVALID_STATE | Allowed (gain >= 0 finite) | INVALID_STATE | INVALID_STATE |
| `ogmrStepContextClose` | Allowed (closes BY_WORLD) | Allowed (unseals q_after) | INVALID_STATE | INVALID_STATE |
| `ogmrLocusSinkWrite` | N/A (mergeLoci only) | N/A (mergeLoci only) | N/A (mergeLoci only) | INVALID_STATE |

### 3.3 IEEE-754 Sanitization and Runtime Diagnostic Firewall

| External Input Source | Out-of-Range / Invalid Input | Mandatory Core Action | Diagnostic Code |
|---|---|---|---|
| openChannel return (`B_eff`) | `NaN` or `< 0.0` | Clamped to `0.0` (auto-`IN` closes immediately with `BY_WORLD`) | `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` |
| IN stepChannel return (`supplied`) | `NaN`, `+-INFINITY`, `< 0.0`, or `> budget` | Non-finite / `< 0.0` -> `0.0`; `> budget` -> `budget` | `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` |
| OUT(concept) stepChannel return | `NaN`, `+-INFINITY`, `< 0.0`, or `> budget` | Non-finite / `< 0.0` -> `0.0`; `> budget` -> `budget` | `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` |
| Cumulative `AddMatch` gains | `sum(gain) > 1.0` across a step | Proportionally normalized to sum to `1.0` preserving ratios | `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` |
| Synchronous cascade / wave budget | Activations reach `maxActivationsPerStep` | Remaining ready tokens/LIF deferred intact to next `ogmrRunStep` | `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` |

---

## 4. Authoritative Enumerations (7 `*_FORCE32` 4-Byte Enums)

Every enumeration includes a `0x7FFFFFFF` sentinel enumerator forcing a fixed 4-byte (`sizeof == 4`) representation across C11/C++ ABIs.

### `OgmrStatus`

Uniform C11 status codes across authoring, symbol lookup, scoped callback, and runtime APIs.

| Enumerator | Integer Value | Normative Semantics |
|---|---|---|
| `OGMR_STATUS_OK` | `0` | Operation succeeded. |
| `OGMR_STATUS_INVALID_ARGUMENT` | `1` | NULL pointer, empty name, NaN/invalid float, invalid range or arity, B <= 0, negative/non-finite dTau, cross-Context asset, or 0 sentinel ID. |
| `OGMR_STATUS_INVALID_STATE` | `2` | Expired callback context, non-ACTIVE Run, closed channel, or disallowed operation on IN / terminal OUT(NONE) channel. |
| `OGMR_STATUS_VALIDATION_FAILED` | `3` | Lexicon arbitrage cycle, sub-Markov weight sum > 1, unreachable measure conversion, non-contractive infinite-bandwidth cycle, or zero auto-IN entries. |
| `OGMR_STATUS_ALREADY_EXISTS` | `4` | Duplicate measure/concept name within a Lexicon namespace or conflicting Import distinct-ID name collision. |
| `OGMR_STATUS_REENTRANT_CALL` | `5` | Runtime call targeting a Run currently executing an Adapter callback. |
| `OGMR_STATUS_NOT_FOUND` | `6` | Unknown non-zero measure/concept/node/instance ID or absent Lexicon symbol name. |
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
| `OGMR_STEP_MODE_FIXED` | `0` | Single-step Refill-Then-Slice execution (exact semigroup invariance for continuous channels). |
| `OGMR_STEP_MODE_EXACT_SUBSTEP` | `1` | Intra-step LIF threshold crossing splits at tau0 and propagates exact remDt = dTau - tau0 downstream. |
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
| `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `5` | Reached maxActivationsPerStep; remaining ready work deferred to next step. |
| `OGMR_DIAGNOSTIC_CODE_FORCE32` | `0x7FFFFFFF` | Forces 32-bit enumeration width. |

---

## 5. Standard-Layout Structures and Verified 64-Bit Binary ABI (16 Structs)

All 16 public structs use C11 standard layout with zero hidden dependencies. Every `sizeof`, `alignof`, padding count, and per-field `offsetof` below is computed by the Lean 4 kernel and cross-checked against `ogmr.h` via C11 `_Static_assert` on 64-bit LP64/LLP64 targets.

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
| `+32` | `topologyBandwidth` | `double` | `8` | Core-derived transitive unit-consistent bottleneck in (0.0, +INFINITY]. |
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
| `+32` | `dTau` | `double` | `8` | Exact active duration (0.0 on Stage-0 wake; sub-step on EXACT_SUBSTEP or early depletion). |
| `+40` | `budget` | `double` | `8` | Scalar transfer cap (+INFINITY on unlimited IN; 0.0 on Stage-0 wake). |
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

## 6. Complete Exported Function Reference (38 Functions)

Exact C11 prototypes, parameter preconditions, behavioral contracts, and `OgmrStatus` matrices for all 38 exported functions in `ogmr.h`, organized by functional group.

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

#### `ogmrContextRelease`

```c
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);
```

Releases an `OgmrContext` handle. Passing `NULL` is a safe no-op; dependent objects internally retain what they need.

**Preconditions**

- `context` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

### Lexicon Authoring & Symbol Lookup (10)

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
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed (`builder` unmodified). |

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
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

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
| `OGMR_STATUS_NOT_FOUND` | `fromMeasureId` or `toMeasureId` is not registered in `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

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
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, empty `name`, NULL `paramRanges` with non-zero count, or invalid `OgmrRange`. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `desc->measureId` is not registered in `builder`. |
| `OGMR_STATUS_ALREADY_EXISTS` | A concept with exact UTF-8 `desc->name` already exists in `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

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
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrLexiconBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);
```

Releases a mutable `OgmrLexiconBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrLexiconFindMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindMeasure(OgmrLexicon lexicon, OgmrStringView name, OgmrMeasureId* outMeasureId);
```

Resolves a registered measure's Context-unique `OgmrMeasureId` by exact UTF-8 name within `lexicon`.

**Preconditions**

- `lexicon` and `outMeasureId` MUST be non-NULL (`*outMeasureId` cleared to `0` on entry).
- `name` MUST be non-empty.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Matching measure ID written to `*outMeasureId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL handle/output or empty/invalid `name`. |
| `OGMR_STATUS_NOT_FOUND` | No measure with exact UTF-8 `name` exists in `lexicon`. |

#### `ogmrLexiconFindConcept`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindConcept(OgmrLexicon lexicon, OgmrStringView name, OgmrConceptId* outConceptId);
```

Resolves a registered concept's Context-unique `OgmrConceptId` by exact UTF-8 name within `lexicon`.

**Preconditions**

- `lexicon` and `outConceptId` MUST be non-NULL (`*outConceptId` cleared to `0` on entry).
- `name` MUST be non-empty.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Matching concept ID written to `*outConceptId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL handle/output or empty/invalid `name`. |
| `OGMR_STATUS_NOT_FOUND` | No concept with exact UTF-8 `name` exists in `lexicon`. |

#### `ogmrLexiconRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);
```

Releases an immutable `OgmrLexicon` (`NULL`-safe no-op; retained internally by dependent Patterns, Graphs, and Builders).

**Preconditions**

- `lexicon` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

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

#### `ogmrPatternBuilderAddNode`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(OgmrPatternBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);
```

Adds a surface node to `builder`, enforcing strict measure agreement with any bound concept and exact parameter arity, and writes its 1-based local `OgmrNodeId`.

**Preconditions**

- `builder`, `desc`, and `outNodeId` MUST be non-NULL (`*outNodeId` cleared to `0` on entry).
- `threshold` and `leak` MUST be finite and `>= 0.0`.
- If `conceptId == 0`: `measureId != 0` and `paramCount == 0`. If `conceptId != 0`: `paramCount == concept.paramRangeCount`, all `params[i]` finite, and `measureId` either inherits (`0` when concept is bound) or equals `concept.measureId`.

**Status Matrix**

| Status | Condition |
|---|---|
| `OGMR_STATUS_OK` | Node added and 1-based ID written to `*outNodeId`. |
| `OGMR_STATUS_INVALID_ARGUMENT` | NULL pointer, missing measure on unbound/internal node, bound-measure mismatch, wrong `paramCount`, or non-finite/negative floats. |
| `OGMR_STATUS_NOT_FOUND` | Non-zero `measureId` or `conceptId` not found in the builder's `OgmrLexicon`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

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
| `OGMR_STATUS_NOT_FOUND` | `fromNodeId` or `toNodeId` does not exist in `builder`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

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
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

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
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrPatternBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder);
```

Releases an `OgmrPatternBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrPatternRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternRelease(OgmrPattern pattern);
```

Releases a compiled `OgmrPattern` (`NULL`-safe no-op; retained internally by dependent Compositions).

**Preconditions**

- `pattern` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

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
| `OGMR_STATUS_NOT_FOUND` | A Measure or Concept ID used by `pattern` is absent from `builder`'s target `OgmrLexicon`. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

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
| `OGMR_STATUS_NOT_FOUND` | Unknown instance ID or node ID within the referenced Pattern. |
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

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
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed. |

#### `ogmrCompositionBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrCompositionBuilderRelease(OgmrCompositionBuilder builder);
```

Releases an `OgmrCompositionBuilder` (`NULL`-safe no-op).

**Preconditions**

- `builder` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrGraphRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);
```

Releases a compiled `OgmrGraph` (`NULL`-safe no-op; retained internally by active Runs).

**Preconditions**

- `graph` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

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
| `OGMR_STATUS_OUT_OF_MEMORY` | Allocation failed during step. |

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

#### `ogmrRunRelease`

```c
OGMR_API void OGMR_CALL ogmrRunRelease(OgmrRun run);
```

Destroys `run` and its entire `OgmrChannel` arena (`NULL`-safe no-op). NEVER invokes any Adapter callbacks; call `ogmrRunCancel` beforehand if open channels require close notifications.

**Preconditions**

- `run` may be `NULL`; MUST NOT be called from inside a callback executing on `run`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrRunGetState`

```c
OGMR_API OgmrRunState OGMR_CALL ogmrRunGetState(OgmrRun run);
```

Returns `OGMR_RUN_STATE_FINISHED` (`0`) for `NULL` or naturally drained runs, `OGMR_RUN_STATE_ACTIVE` (`1`), or `OGMR_RUN_STATE_CANCELLED` (`2`).

**Preconditions**

- `run` may be `NULL`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

#### `ogmrChannelGetRun`

```c
OGMR_API OgmrRun OGMR_CALL ogmrChannelGetRun(OgmrChannel channel);
```

Resolves the owning `OgmrRun` of a first-class `OgmrChannel` handle in `O(1)`. Returns `NULL` iff `channel == NULL`.

**Preconditions**

- `channel` may be `NULL`; non-NULL handles remain valid until their owning `OgmrRun` is passed to `ogmrRunRelease`.

**Return**: Non-`OgmrStatus` function (see prototype and description above).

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
    ogmrContextCreate(NULL, &ctx);

    OgmrLexiconBuilder lb = NULL;
    ogmrLexiconBuilderCreate(ctx, &lb);
    OgmrMeasureId mMana = 0;
    ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ "mana", OGMR_STRLEN }, &mMana);

    OgmrConceptDesc cDesc = { { "burn", OGMR_STRLEN }, mMana, 0, NULL };
    OgmrConceptId cBurn = 0;
    ogmrLexiconBuilderAddConcept(lb, &cDesc, &cBurn);

    OgmrLexicon lex = NULL;
    ogmrLexiconBuilderBuild(lb, &lex);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = NULL;
    ogmrPatternBuilderCreate(lex, &pb);
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    ogmrPatternBuilderAddNode(pb, &inDesc, &nIn);
    ogmrPatternBuilderAddNode(pb, &burnDesc, &nBurn);

    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, (double)INFINITY };
    ogmrPatternBuilderAddChannel(pb, &edge);

    OgmrGraph graph = NULL;
    ogmrPatternBuilderBuildGraph(pb, &graph);
    ogmrPatternBuilderRelease(pb);

    OgmrAdapter adapter = { NULL, on_open, on_step, on_close, NULL, NULL };
    OgmrRun run = NULL;
    ogmrRunCreate(graph, &adapter, NULL, &run);
    while (ogmrRunGetState(run) == OGMR_RUN_STATE_ACTIVE) {
        ogmrRunStep(run, 1.0 / 60.0);
    }

    ogmrRunRelease(run);
    ogmrGraphRelease(graph);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}
```

---

*Generated directly from the compiled Lean 4 kernel environment and `OGMR.AbiSpec` by `formal/SpecGen.lean` (`ogmr_spec_gen`).*
