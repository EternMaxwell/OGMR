# OGMR C11 API Specification v0.9.0 (Pure-Callback Paradigm A x Pure $G=(V,E)$ x 35 Orthogonal Functions)

> [!NOTE]
> **Normative C11 API Manual — v0.9.0** (SemVer 2.0.0 unified baseline across specification, C11 ABI header, and formal verification suite). Strictly 1:1 aligned with [ogmr.md](ogmr.md) **v0.9.0** (Lean 4.36.0 `231` public / `383` total theorems, zero `sorry`, in [formal/](../formal/OGMR.lean)) and the standard C11 header [ogmr.h](../native/include/ogmr/ogmr.h) **v0.9.0** (**35 orthogonal C11 functions**). Chinese translation: [c-api.zh-CN.md](c-api.zh-CN.md).

---

## 1. Object and Ownership Model (11 Opaque Pointer Handles + 5 Value IDs)

### 1.1 Three Categories of Opaque Pointer Handles (`typedef struct Ogmr*Impl* Ogmr*`)

| Category | Handle Types | Lifecycle and Ownership Contract |
|---|---|---|
| **Engine & Immutable Assets** | `OgmrContext`, `OgmrLexicon`, `OgmrPattern`, `OgmrGraph` | Dependencies are retained automatically inside Core (`Graph` retains `Lexicon`; `Run` retains `Graph` and `Context`); the host MAY call `ogmr*Release` in **any order**, and `Release(NULL)` is always a safe no-op |
| **Lexicon & Graph Builders** | `OgmrLexiconBuilder`, `OgmrPatternBuilder`, `OgmrCompositionBuilder` | Single-owner mutable builders; calling `Build / BuildGraph` **does not consume** the builder (supporting incremental derived snapshots); destroy explicitly via `ogmr*BuilderRelease` |
| **Runtime Instance & Scoped Tokens** | `OgmrRun` (runtime instance); `OgmrOpenContext`, `OgmrStepContext`, `OgmrLocusSink` (callback-scoped tokens) | `OgmrRun` is single-owner (zero `AddRef`; `Create` and `Release` fire **zero callbacks**); the 3 scoped callback tokens are **valid strictly during their enclosing callback stack frame** and become invalid immediately upon return (out-of-scope or duplicate calls return `OGMR_STATUS_INVALID_STATE`) |

### 1.2 Five Value-Typed IDs (Uniform `0 = OGMR_*_ID_NONE` Sentinel)

- **Context-global unique IDs**: `OgmrMeasureId` and `OgmrConceptId` (`uint32_t`) are allocated monotonically by `OgmrContext`, never colliding across multiple `OgmrLexicon` instances within the same `Context`. Within a single `OgmrLexicon`, measure names and concept names occupy **two separate non-empty unique namespaces**; `ogmrLexiconBuilderImport` deduplicates diamond re-imports of identical IDs idempotently and rejects same-namespace name clashes across distinct IDs with `OGMR_STATUS_ALREADY_EXISTS` (failing atomically with zero partial mutation).
- **Local authoring IDs**: `OgmrNodeId` (1-based within a `Pattern`) and `OgmrInstanceId` (1-based within a `Composition`).
- **Runtime value-typed channel ID**: `OgmrChannelId` (`uint64_t`, 1-based monotonic per `OgmrRun`, never reused) — **zero `OgmrChannel` handle objects, zero reference counting, zero `channelUserdata`**.

---

## 2. Control-Flow Paradigm Rationale: Pure-Callback Paradigm A

| Dimension | **Pure-Callback Paradigm A (v0.9.0)** | Handle-Based Async Channels (Rejected) | Sans-IO Batch Pull / Command Stream (Rejected) |
|---|---|---|---|
| **API Surface & Ergonomics** | **Minimal (35 functions total; only 6 + 6 runtime/scoped functions)** | Bloated (requires `OgmrChannel` refcounts, `UserData`, external mutators) | Bloated (requires `Advance/Pump` state machine, `Consume`, `SubmitMerge`, `union` tags) |
| **State Visibility & Memory Safety** | **100% of channel mutations occur inside Core callbacks**; zero-callback `Create/Release` eliminates destructor UAF | External `SetLocus/Close/Supply` calls risk cross-frame dangling pointers and races | Callback-free, but omitted `Consume` replies degrade to runtime fallbacks |
| **Authoritative `OPEN` Bandwidth** | `openChannel` reads `topologyBandwidth` and directly **`returns double B_eff`** (zero `SetBandwidth` mutator) | Requires stateful `InitBandwidth` guards | Requires multi-batch `OPEN -> STEP` round-trips |
| **`OUT` Consumption Enforcement** | **Compile-time enforced** (`stepChannel` signature returns `double`) | Requires separate `Consume` call | Runtime clamp/warning fallback |
| **Intra-Step `EXACT_SUBSTEP` & Cascades** | **Closed-loop execution inside a single `ogmrRunStep(run, dTau)` call** | Vulnerable to invariant-breaking mid-step external mutations | Forces multi-round `while (pump)` host ping-pong loops |
| **Dormant Wakeup ($B_{\text{eff}} = 0$)** | Single payload-free 1-bit **`ogmrRunWakeChannel(run, channelId)`** -> Stage-0 `stepChannel(0, 0)` on next step | Requires out-of-callback `locus/supplied/gain` payloads | Requires external event-injection queues |

---

## 3. Pure $G=(V,E)$ Authoring Surface and Runtime Contracts

### 3.1 Automatic Boundary Inference and `(instanceId, nodeId)` Provenance

1. **Zero `Port`, zero `Bridge`, zero `WORLD` edges**:
   - `OgmrPatternBuilder` exposes only `AddNode` and `AddChannel` (pure internal directed edges `fromNodeId -> toNodeId` with `bandwidth > 0`);
   - `OgmrCompositionBuilder` exposes only `AddInstance` and `AddWire` (wiring `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)` directly across pattern instances);
   - Every node with **`conceptId != 0`** automatically acts on the world as an `OUT(concept)` node; every node with **`conceptId == 0 && total in-degree == 0`** automatically becomes a concept-less entry `IN` node on `BuildGraph` (runnable `OgmrGraph`s require $\ge 1$ auto-`IN` node; reusable `OgmrPattern`s allow `0`).
2. **Strict parameter arity and eager measure checking**:
   - `conceptId == OGMR_CONCEPT_ID_NONE` MUST pass `paramCount == 0`;
   - `conceptId != OGMR_CONCEPT_ID_NONE` MUST pass `paramCount == concept.paramRangeCount` (otherwise `AddNode` immediately returns `OGMR_STATUS_INVALID_ARGUMENT`), and passing a non-zero `measureId` that disagrees with the concept's bound measure immediately returns `OGMR_STATUS_INVALID_ARGUMENT`. Finite parameters are clamped into `[min, max]`.
3. **Boundary origin provenance `(instanceId, nodeId)` and unit-consistent `topologyBandwidth`**:
   - `OgmrChannelOpen` carries the originating `(instanceId, nodeId)`: `(0, patternNodeId)` for direct single-pattern `BuildGraph`, `(instanceId, patternNodeId)` for composition `BuildGraph`, and `(0, 0)` for terminal unhandled `OUT(NONE)` sinks — allowing multi-entry graphs (such as two-party escrows or dual-reagent rituals) to identify entries deterministically without hardcoding `channelId` guesses;
   - At compile time, Core converts incoming edge bandwidths into the node's own measure via optimal lexicon rate $R^*(m_u \to m_v)$ to derive read-only `topologyBandwidth` on `OgmrChannelOpen`, while `openChannel` authoritatively returns $B_{\text{eff}} \in [0, +\infty]$.

### 3.2 Concept Orthogonality and Dimensionless `ogmrStepContextAddMatch` Coupling Gains

`ogmrStepContextAddMatch(context, hitLocus, gain)` takes a **dimensionless coupling ratio `gain`** rather than a raw measure quota:

- **First-principles concept orthogonality**: In a modular $G=(V,E)$ graph, an upstream carrier concept (such as `ballistic`) **must never assume** whether its `MATCH` exit feeds damage (`boom`), healing (`heal`), freeze, or an unwired `OUT(NONE)` sink, nor may it pierce the Option P1 sealed buffer $q_{\text{after}}$ during an open step.
- **Physical semantics and error/normalization firewall**:
  - While OPEN (without `Close`): Core routes $g_i P$ strictly from the current slice remainder $P = r_{\text{slice}}$ ($q_{\text{after}}$ remains 100% sealed, preventing Zeno bandwidth-piercing);
  - On CLOSE (`ogmrStepContextClose` called in the same step): Core unseals $P = r_{\text{slice}} + q_{\text{after}}$, routing $g_i P$ to `MATCH` and $(1 - \sum g_i) P$ to `REST` (e.g., pierce continuation or shield-shatter recoil);
  - Calling `AddMatch` on `IN` or `OUT(NONE)` returns `OGMR_STATUS_INVALID_STATE`; passing `NaN`, `+-INFINITY`, or `< 0.0` is rejected immediately with `OGMR_STATUS_INVALID_ARGUMENT`; when multiple valid calls in one step sum to $G = \sum g_i > 1.0$, Core normalizes proportionally ($g'_i = g_i / G$) and emits `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` (`reported = G, clamped = 1.0`).

### 3.3 Stage-0 Payload-Free Wakeup and Single-Step Execution Pipeline

When an external world event (escrow settlement, shield shatter, dormant source trigger) occurs outside `ogmrRunStep`, the host calls the **payload-free 1-bit signal** `ogmrRunWakeChannel(run, channelId)`. On the next `ogmrRunStep(run, dTau)` (including `dTau = 0.0` pure event drains), Core advances through deterministic stages:

1. **First-step entry opening**: On the first `ogmrRunStep`, opens all auto-`IN` entries in deterministic order;
2. **Stage 0 (zero-duration wake drain)**: Invokes `stepChannel(dTau = 0.0, budget = 0.0)` on woken active `IN` and `OUT(concept)` channels — `IN` budget is strictly `0.0` (`SetLocus / Close` only; zero instantaneous supply injection and zero double-stepping of infinite-bandwidth `IN`), while `OUT(concept)` may execute `SetLocus / AddMatch / Close` (channels closed in Stage 0 settle immediately with $P = Q$ and skip normal Stage-2 slicing);
3. **Stage 1 (`IN` supply + sub-threshold `.lif` decay + zero-latency pre-cascade)**: Steps active `IN` channels, settles inflows and exponential LIF leakage on `.lif` nodes with $A_v < \Theta_v$ (`FIXED` mode decays across `dTau` in Stage 1; `EXACT_SUBSTEP` mode tracks `nodeDecayedDt` across intra-step crossings and settles remaining decay at the end of Stage 2, while protecting active trickle inflows and deferred ready nodes), and drains zero-latency cascades within `maxActivationsPerStep` (flushing contractive zero-latency cycle dust `< quantumEpsilon` via pigeonhole `zeroHops >= |V_core|` to `OUT(NONE)` with zero acyclic DAG loss);
4. **Stage 2 (unified causal wave: FIFO `IntBuf` -> `OutCh(B_eff = inf)` -> finite-`B` `OutCh` + `EXACT_SUBSTEP` tail decay)**: Slices each `IntBuf` and each active `OutCh` in causal FIFO order at most once per tick with immediate cascading, eliminating multi-stage `IntBuf_1 -> IntBuf_2 -> OutCh` pipeline lag, preserving diamond convergence into `OutCh(B_eff = inf)`, isolating persistent `OUT(NONE)` slots, propagating exact early-depletion `remDt`, and completing remaining `EXACT_SUBSTEP` `.lif` decay;
5. **Stage 3 (liveness check, quiescent dead-state flush, and terminal status firewall)**: If `maxActivationsPerStep` left ready `.lif` nodes ($A_v \ge \Theta_v$) or `pendingTokens` deferred, downstream channels remain open and the `Run` stays `ACTIVE` for the next step; once all boundary channels are closed, all buffers and decaying `.lif` nodes reach zero, and no ready nodes remain, stranded $0 < A_v < \Theta_v$ measure in $\gamma_v = 0$ nodes flushes via one-shot `OUT(NONE)` and transitions to `OGMR_RUN_STATE_FINISHED`. Once a `Run` enters a terminal state (`FINISHED` or `CANCELLED`), calling `ogmrRunStep`, `ogmrRunCancel`, or `ogmrRunWakeChannel` returns `OGMR_STATUS_INVALID_STATE`.

---

## 4. C11 Safety Firewall and Complete 35-Function Index

### 4.1 Five Hard ABI & Safety Invariants

1. **Zero-callback `Create / Release` and terminal state rejection**: `ogmrRunCreate` and `ogmrRunRelease` **never** dereference `adapter->userdata` or invoke any callback; call `ogmrRunCancel(run)` explicitly while `ACTIVE` to abort early and tear down active world channels; calling `Step / Cancel / WakeChannel` on a `FINISHED` or `CANCELLED` `OgmrRun` fires zero callbacks and returns `OGMR_STATUS_INVALID_STATE`.
2. **Per-`OgmrRun` non-reentrancy guard**: Calling `ogmrRunWakeChannel`, `ogmrRunStep`, or `ogmrRunCancel` on the same `OgmrRun` from inside any `openChannel / stepChannel / closeChannel / mergeLoci / onDiagnostic` callback on that `OgmrRun` immediately returns `OGMR_STATUS_REENTRANT_CALL` (distinct `OgmrRun` instances remain independent).
3. **Full IEEE-754 boundary sanitization**:
   - Build / lexicon validation rejects all `NaN`, negative thresholds or leaks, `rate <= 0`, `loss < 0 || loss >= 1`, `weight < 0 || weight > 1`, `bandwidth <= 0`, and `range.min > range.max`, normalizing `-0.0 -> +0.0`;
   - Runtime callback returns: `openChannel` `< 0 / NaN` clamps to `0.0` (`BANDWIDTH_CLAMPED`); **`IN` `stepChannel` returning `NaN / +-INFINITY / < 0` clamps to `0.0` (even when `budget == +INFINITY`, `+INFINITY` is never admitted) and finite excess clamps to `budget` (`SUPPLIED_CLAMPED`)**; `OUT(concept)` `stepChannel` returning `NaN / < 0` clamps to `0.0` and `> budget` clamps to `budget` (`CONSUMED_CLAMPED`).
4. **Irrefusable terminal `OUT(NONE)` sink**: `OUT` channels with `conceptId == OGMR_CONCEPT_ID_NONE` represent physical byproducts, leakage, and unwired dissipation that must return to the world; `openChannel` and `stepChannel` return values are ignored (100% recorded in `unhandled`), and `SetLocus / Close / AddMatch / WakeChannel` are strictly rejected.
5. **Compact standard-layout ABI, stateless callback parameters, 16-byte locus alignment, and uniform ID status codes**:
   - `OgmrBool` and all 7 `*_FORCE32` enums are exact 4-byte types;
   - Every `(count, ptr)` array pair across structs and callbacks follows Vulkan / WebGPU **count-before-pointer** order, while slice views (`OgmrBytesView`, `OgmrStringView`) use `span`-style `(data, size/length)`;
   - Every non-empty `OgmrBytesView.data` passed by Core into Adapter callbacks is guaranteed aligned to at least `alignof(max_align_t)` (16 bytes; `NULL` when `size == 0`) so C/C++ Adapters may cast directly to aligned `Locus` structs without `memcpy` or UB;
   - `OgmrChannelOpen` (`72 B`, zero padding), `OgmrChannelStep` (`72 B`, zero padding), and `OgmrChannelClose` (`64 B`) all carry read-only `(paramCount, params)` and `sourceTag` (`OgmrConceptDesc` `32 B` zero padding, `OgmrNodeDesc` `40 B`);
   - Passing `0` where a valid non-zero ID is required uniformly returns `OGMR_STATUS_INVALID_ARGUMENT`, while passing a non-zero unknown/closed ID uniformly returns `OGMR_STATUS_NOT_FOUND`; every function taking a non-NULL `*out*` pointer clears it to `NULL` or `0` on entry.

### 4.2 Complete 35-Function Export Table

| Module | Exported Functions (35 Total) |
|---|---|
| **Context (2)** | `ogmrContextCreate`, `ogmrContextRelease` |
| **Lexicon (8)** | `ogmrLexiconBuilderCreate`, `ogmrLexiconBuilderImport`, `ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConversion`, `ogmrLexiconBuilderAddConcept`, `ogmrLexiconBuilderBuild`, `ogmrLexiconBuilderRelease`, `ogmrLexiconRelease` |
| **Pattern (7)** | `ogmrPatternBuilderCreate`, `ogmrPatternBuilderAddNode`, `ogmrPatternBuilderAddChannel`, `ogmrPatternBuilderBuild`, `ogmrPatternBuilderBuildGraph`, `ogmrPatternBuilderRelease`, `ogmrPatternRelease` |
| **Composition & Graph (6)** | `ogmrCompositionBuilderCreate`, `ogmrCompositionBuilderAddInstance`, `ogmrCompositionBuilderAddWire`, `ogmrCompositionBuilderBuildGraph`, `ogmrCompositionBuilderRelease`, `ogmrGraphRelease` |
| **Scoped Callbacks (6)** | `ogmrOpenContextSetLocus`, `ogmrOpenContextClose`, `ogmrStepContextSetLocus`, `ogmrStepContextAddMatch`, `ogmrStepContextClose`, `ogmrLocusSinkWrite` |
| **Runtime (6)** | `ogmrRunCreate`, `ogmrRunWakeChannel`, `ogmrRunStep`, `ogmrRunCancel`, `ogmrRunRelease`, `ogmrRunGetState` |
