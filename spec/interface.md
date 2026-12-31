# OGMR Abstract Interface Specification (v1.0)

> Tier 2 — Language-Agnostic Object Model, Abstract API, Authoring, JSON Interchange, and Callback Permissions

This document defines OGMR's language-agnostic abstract interface: object ownership, adapter specialization, and lifetimes (§2), the complete abstract API and callback contract (§3), modular graph composition and canonical JSON interchange (§4), status codes, scalar input domains, and scoped callback permissions (§5), and binding projection requirements (§6).

See [runtime.md](runtime.md) for stepping semantics, [c-api.md](c-api.md) for the concrete native binary ABI projection, and [verification.md](verification.md) for Lean 4 theorem signatures and host TCB obligations.

## Table of Contents

- [1. Overview and Execution Flow](#1-overview-and-execution-flow)
- [2. Object Model, Ownership, and Lifetimes](#2-object-model-ownership-and-lifetimes)
- [3. Abstract API Reference](#3-abstract-api-reference)
- [4. Authoring, Composition, and JSON Interchange](#4-authoring-composition-and-json-interchange)
- [5. Status Codes, Scalar Domains, and Callback Permissions](#5-status-codes-scalar-domains-and-callback-permissions)
- [6. Abstract Interface Projection Requirements](#6-abstract-interface-projection-requirements)
- [7. Formal Verification and Host TCB](#7-formal-verification-and-host-tcb)

---

## 1. Overview and Execution Flow

OGMR partitions compiled rules, stateless callback dispatch, live execution state, and host world data into four layers:

- **Immutable compiled assets** (`Lexicon`, `Graph`): validated once and shared lock-free across threads and executions.
- **Stateless callback table** (`Adapter`): a reusable dispatch table combining optional global fallbacks with specialized `(LocusTag, MeasureId, ConceptId)` handlers, configurable `AdapterStrictFlags`, optional `classifyLocus`, and `UnhandledLocusPolicy`, with no embedded world state.
- **Single-owner live run** (`Execution`): holds one run's mutable buffers, accumulators, and monotonic `ChannelId`s.
- **Per-call host state** (`world`): passed directly into `Step(dTau, world)` and `Cancel(world)` on every call — never stored inside `Adapter` or `Execution`.

```text
Context (allocator policy, guard limits, global Measure/Concept IDs)
  ├── LexiconBuilder  ──Build()──▶  Lexicon  (shared, immutable, lock-free reads)
  ├── GraphBuilder    ──Build()──▶  Graph    (shared, immutable; reusable asset / Core IR when executable)
  ├── AdapterBuilder  ──Build()──▶  Adapter  (shared, immutable, stateless dispatch + specializations)
  │                                   └── ValidateGraph(Graph)  [read-only pre-flight coverage check]
  │
  └── Execution.Create(Graph, Adapter)  [0 callbacks; static coverage + entryCount >= 1]
        │
        ├── Step(dTau, world)  ──▶  Adapter callbacks + stack-frame tokens:
        │                             • classifyLocus (optional)       ──▶ LocusTag (pinned at open)
        │                             • inChannelOpen / outChannelOpen ──▶ OpenScope
        │                             • inChannelStep                  ──▶ InScope
        │                             • outChannelPulse / Stream       ──▶ OutScope (none on OUT(NONE))
        │                             • mergeLoci                      ──▶ LocusSink
        │
        ├── Cancel(world)      ──▶  1:1 close callbacks (CANCELLED) + cancelResidual drain
        └── Release()          ──▶  0 callbacks (call Cancel first if close hooks are needed)
```

**Minimal 5-Step Walkthrough**

A complete execution proceeds from `Context` creation through immutable asset compilation to per-step world dispatch:

```text
// 1. Create a Context (owns allocator policy, step guard limits, and symbol IDs)
ctx = Context.Create(config)                                     // check status == OK

// 2. Build an immutable Lexicon (measures, conversions, concepts)
lexB = LexiconBuilder.Create(ctx)
mana = lexB.AddMeasure("mana")
bolt = lexB.AddConcept("bolt", allowedMeasures = [mana])
lex  = lexB.Build()                                              // check status == OK

// 3. Build an immutable Graph (direct nodes + channels, or nested subgraphs)
gB  = GraphBuilder.Create(lex)
src = gB.AddNode(measure = mana)                                 // no concept, 0 incoming -> automatic IN entry
dst = gB.AddNode(concept = bolt)                                 // inherits unique measure "mana"
gB.AddChannel(from = src, to = dst, exit = NONE, weight = 1.0)   // 0/omitted internal bandwidth -> unbounded
graph = gB.Build()                                               // check status == OK

// 4. Build a stateless Adapter (global IN/OUT fallback callbacks; specialized handlers & optional hooks omitted)
adpB = AdapterBuilder.Create(ctx)
adpB.SetInChannelStep(|world, info, inScope| { inScope.Supply(min(10.0, info.budget)); inScope.Close() })
adpB.SetOutChannelOpen(|world, info, openScope| { /* optional B_eff / outLocus / Close */ })
adpB.SetOutChannelPulse(|world, info, outScope| { if outScope != none: outScope.Consume(info.budget) })
adpB.SetOutChannelStream(|world, info, outScope| { if outScope != none: outScope.Consume(info.budget) })
adpB.SetOutChannelClose(|world, info| { /* revert reversible host effects */ })
adapter = adpB.Build()                                           // check status == OK

// 5. Create an Execution (0 callbacks), step with live world, and release
exec = Execution.Create(graph, adapter, desc = { initialLocus }) // check status == OK
while exec.GetState() == ACTIVE:
    status = exec.Step(dTau = 0.016, world = myWorld)            // automatic IN opens on first Step
    if status != OK: break                                       // stop on error (e.g., OUT_OF_MEMORY)
// For early abort with close/residual hooks, call exec.Cancel(world = myWorld) before Release
exec.Release()                                                   // 0 callbacks; release order is arbitrary
```

### 1.1 Interface Profiles

| Profile | Capabilities | Stability & Verification |
|---|---|---|
| **Core Minimal Interface** | `Context`, `Lexicon`, `Graph`, stateless `Adapter` (10 legacy global fallback callbacks plus optional `classifyLocus` — 11 callback kinds total — alongside additive `(LocusTag, MeasureId, ConceptId)` handler specialization, `AdapterStrictFlags`, `UnhandledLocusPolicy`, per-locus `mergeLoci`, and `ValidateGraph`), `Execution` lifecycle (`Create`/`Step`/`Cancel`/`Release`/`GetState`), value `ChannelId`, 4 scoped callback tokens, and read-only queries. | Required for Core 1.x conformance (additive and source/binary compatible with v1.0); stable across 1.x. |
| **Modular Authoring** | Multi-source `Lexicon` import (diamond-idempotent), unified `GraphBuilder` (`AddNode`/`AddInstance`/`GetInstanceNode`/`AddChannel`), acyclic subgraph instance DAGs, cold-path provenance queries, 1-ULP downward weight projection, `GetLastError`, and `Clear`. | Required for Core v1.0 conformance; lowers into Core IR while preserving runtime callback orthogonality. |
| **JSON Interchange** | Canonical `ogmr-lexicon/1.0.0` and recursive `ogmr-graph/1.0.0` (inline `subgraphs` up to depth 64, symmetric `from`/`to` endpoints, optional `id`/`lexicon` metadata), atomic `LoadJson`, and canonical `DumpJson`. | Required for Core v1.0 conformance; lexical parsing and JSON Schema checks sit at the host interchange boundary. |
| **Future Extensions & Sugar** | Higher-level builders, batch helpers, typed wrappers, and domain-specific loaders. | Optional outside Core conformance; must lower through validated Core flow graphs without breaking runtime invariants or callback orthogonality. |

---

## 2. Object Model, Ownership, and Lifetimes

### 2.1 Three Ownership Classes

Every OGMR object falls into one of three observable ownership classes:

- **Shared Immutable Assets** (`Context`, `Lexicon`, `Graph`, `Adapter`): support lock-free concurrent reads and remain alive while any dependent object references them. **Release order is arbitrary** — releasing a `Lexicon`, child `Graph`, or `Adapter` while an `Execution` or parent `Graph` stays live is valid. Nested child `Graph` instances form an acyclic DAG, preventing ownership cycles.
- **Single-Owner Mutable Objects** (`LexiconBuilder`, `GraphBuilder`, `AdapterBuilder`, `Execution`): require external synchronization across threads. Builders stay intact across `Build` and reset via `Clear` without recycling context-global Measure/Concept IDs. `Execution.Create` and `Execution.Release` invoke **zero Adapter callbacks** — call `Cancel(world)` before `Release` when close notifications or residual drains are needed — and concrete bindings must invalidate released handles rather than dereferencing destroyed objects.
- **Non-Owning Borrowed Views and Stack-Frame Tokens**: scoped callback tokens (`OpenScope`, `InScope`, `OutScope`, `LocusSink`) and callback payload views (`inLocus`, `outLocus`, `locus`, `params`, `entries`) expire when their callback returns; copy any data that must outlive the call. Absent tokens return `INVALID_ARGUMENT`; expired tokens return `INVALID_STATE`. Similarly, `InstanceInfo.graph` returns a borrowed child view valid only while the parent `Graph` lives; retain independent ownership before storing it past the parent's lifetime.

### 2.2 Object Taxonomy

| Object | Profile | Role, Ownership & Concurrency |
|---|---|---|
| `Context` | Core | Root shared handle owning allocation policy, step guard thresholds, and global Measure/Concept ID namespaces. Safe for concurrent shared use; stays alive while any dependent object references it, under arbitrary release order. |
| `Lexicon` | Core | Immutable arbitrage-free vocabulary with precomputed optimal conversion routes. Supports lock-free concurrent reads; stays alive while any dependent builder, `Graph`, or `Execution` references it, under arbitrary release order. |
| `Graph` | Core / Authoring | Immutable compiled `Graph` asset retaining authored topology, acyclic child instance DAG, bidirectional provenance, and executable Core IR (compiled when `entryCount >= 1`). Reusable via `AddInstance` for any `entryCount >= 0`, executable when `entryCount >= 1`, with lock-free concurrent reads and arbitrary release order. Borrowed child graphs from `InstanceInfo.graph` stay valid while the parent lives; retain independent ownership before storing past the parent's lifetime. |
| `Adapter` | Core | Stateless immutable dispatch table supporting global fallback callbacks, optional `(LocusTag, MeasureId, ConceptId)` specialized handlers, optional stateless `classifyLocus`, configurable `AdapterStrictFlags`, `UnhandledLocusPolicy`, per-locus `mergeLoci`, and thread-safe read-only `ValidateGraph` pre-flight checking (see §2.4 and §3.3). Safe to share across worlds and concurrent Executions under arbitrary release order. |
| `Execution` | Core | Single-owner mutable run created from an executable `Graph` (`entryCount >= 1`) and a covering `Adapter` (0-entry graphs or uncovered graph nodes under the `Adapter`'s `AdapterStrictFlags` return `VALIDATION_FAILED`). Receives live world state on `Step`/`Cancel`, invokes zero callbacks on `Create`/`Release`, pins each channel's resolved handler once at open time, and is per-instance non-reentrant. Abstract `GetState` returns `FINISHED` for sentinel `0` or absent/released IDs; concrete bindings must invalidate released handles instead of dereferencing destroyed objects. |
| `OpenScope / InScope / OutScope / LocusSink` | Core | Non-owning stack-frame tokens valid only in their issuing `Context` during the active open, input-step, output-step (`OUT(NONE)` mints no writable token), or `mergeLoci` callback. Absent tokens return `INVALID_ARGUMENT`; expired tokens return `INVALID_STATE`. |
| `LexiconBuilder / GraphBuilder / AdapterBuilder` | Core / Authoring | Single-owner mutable builders paired 1:1 with `Lexicon`, `Graph`, and `Adapter`. Require external synchronization, stay intact across `Build`, and reset via `Clear`. Authoring builders (`LexiconBuilder`, `GraphBuilder`) also support atomic `LoadJson` replacement and structured `GetLastError` diagnostics (see §4). |

### 2.3 Execution Lifecycle and Multi-Run Isolation

```text
Execution.Create (0 callbacks)
          │
          ▼
    ┌──────────┐   natural drain (Stage 3: no keep-alive sources)   ┌──────────┐
    │  ACTIVE  │ ─────────────────────────────────────────────────▶ │ FINISHED │
    └────┬─────┘                                                    └──────────┘
         │  Step(dTau, world) [repeats while ACTIVE; auto IN opens on Step 1]
         │
         │  Cancel(world) [1:1 close callbacks + cancelResidual drain]
         ▼
    ┌───────────┐
    │ CANCELLED │   (Step / Cancel on FINISHED or CANCELLED -> INVALID_STATE)
    └───────────┘
```

Passing `world` on each `Step` and `Cancel` call keeps `Adapter` stateless: one compiled `Adapter` can serve multiple worlds or concurrent executions at once, and host objects need not stay pinned in memory between steps.

#### Multi-Execution Context and Concurrent Isolation

A `Context` hosts multiple concurrent `Execution` instances, each binding its own `Lexicon`,
`Graph`, stateless immutable `Adapter`, and step configuration. Callers pass live host world state
on every `Step` and `Cancel` call rather than storing it inside the `Adapter` or `Execution`. Each
`Execution` owns independent runtime state and a 1-based monotonic `ChannelId` sequence (`0` = none),
while the `Context` tracks the active callback stack and monotonic scope IDs across nested calls.

**Key Properties**

- **Zero-Callback Execution Creation and Release**: `Execution.Create` and `Execution.Release` invoke zero `Adapter` callbacks (global or
  specialized; see §3.3) and never modify host world state. Creation binds a validated stateless
  `Adapter` (incomplete global callback sets or missing `IN` handlers fail `AdapterBuilder.Build`
  with `VALIDATION_FAILED`) to a fresh execution ID; release (including sentinel `0` no-ops) leaves
  all other concurrent Executions untouched. Automatic `IN` channels open on the first `Step`; hosts
  that need `CANCELLED` close notifications or residual drains must call `Cancel` before `Release`.
- **Cross-Execution State Isolation and Terminal-State Guards**: Stepping or cancelling an active `Execution` preserves all runtime conservation and structural
  invariants across the `Context` while leaving every other concurrent `Execution` untouched, and
  `Cancel` transitions `Execution.GetState` to `CANCELLED`. Calling `Step` or `Cancel` on a
  terminal `Execution` (`FINISHED` or `CANCELLED`) returns `INVALID_STATE` (checked after
  reentrancy and duration guards; see Control-Call Guard Precedence below).
- **Execution.GetState Semantics**: In the abstract multi-run model, `Execution.GetState` returns `FINISHED` for sentinel `0` or
  any absent/released execution ID, and returns the current lifecycle state (`ACTIVE`, `FINISHED`,
  or `CANCELLED`) for a live `Execution`. Concrete bindings must invalidate released handles rather
  than dereferencing destroyed objects.
- **Zero-Entry Graph Execution Guard**: `Execution.Create` requires an executable `Graph` with at least one automatic `IN` entry
  (`entryCount >= 1`). Passing a reusable 0-entry `Graph` fails immediately with `VALIDATION_FAILED`
  without invoking any `Adapter` callbacks or modifying `Context` state. For any `Graph` produced by
  `GraphBuilder.Build`, zero-entry rejection holds if and only if `entryCount == 0`.
- **Control-Call Guard Precedence**: Sentinel `0` returns `INVALID_ARGUMENT`. For non-zero execution IDs, `Step` and `Cancel`
  evaluate guards in order: `REENTRANT_CALL` for active-callback reentry, `INVALID_ARGUMENT` for
  a negative `Step` duration, and `INVALID_STATE` for an absent, released, or terminal `Execution`.
  By contrast, unknown non-zero domain IDs in builder and inspection lookups return `NOT_FOUND`,
  while out-of-range positional indices return `INVALID_ARGUMENT`.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_multirun](verification.md#proof-iface_multirun)

#### Adapter Specialization, Strict Coverage, and Locus Dispatch

A `SpecializedAdapter` extends the stateless `Adapter` dispatch table with optional
`(LocusTag, MeasureId, ConceptId)` handler specializations, an optional stateless locus classifier
`classifyLocus`, configurable 5-bit `AdapterStrictFlags`, an `UnhandledLocusPolicy`, and optional
per-locus `mergeLoci` overrides.

- **Strict total-order precedence** (zero diamond ambiguity):
  - `OUT(concept)` for `(L, m, c)`: `(L, m, c)` (when `L != 0`) > `(L, 0, c)` (when `L != 0` and
    not `OUT_CONCEPT_EXACT`) > `(0, m, c)` > `(0, 0, c)` (when not `OUT_CONCEPT_EXACT`) > global
    `(0, 0, 0)` (when neither `OUT_CONCEPT` nor `OUT_CONCEPT_EXACT`).
  - `IN` for `(L, m)`: `(L, m)` (when `L != 0`) > `(0, m)` > global `(0, 0)` (when not `IN`).
  - `OUT(NONE)` for `(L, m)`: `(L, m, 0)` (when `L != 0`) > `(0, m, 0)` > default `OUT(NONE)`
    handler `(0, 0, 0)` > global `outChannelPulse`/`outChannelStream` (when not `OUT_NONE`).
    Registering `(L != 0, 0, 0)` for `OUT(NONE)` is forbidden, eliminating diamond ambiguity.
  - `mergeLoci`: when `entryCount < 2`, Core returns the deterministic `maxWeightLocus` result
    directly without invoking any merge callback; when `entryCount >= 2` and `classifyLocus` is
    present and all incoming entries classify to the same non-zero tag `L` with a registered
    `mergeLociForLocus(L)`, Core invokes that callback (falling back directly to
    first-maximum-weight if it returns `false` or omits `LocusSink.Write`); otherwise Core checks
    global `mergeLoci` and then first-maximum-weight.
- **Static pre-flight coverage on projected Core IR**: `Adapter.ValidateGraph` and
  `Execution.Create` evaluate coverage on the downward-projected graph (`snapFlowGraphExitWeights`)
  and verify `entryCount >= 1`, coverage of every automatic `IN` entry and `OUT(concept)` node,
  and coverage of all five static `OUT(NONE)` emission sources: (1) incomplete projected routing
  splits (`< 1` on conceptless `NONE` or concept `MATCH`/`REST`, including tolerated binary64
  sums such as `0.1 + 0.9` that snap below `1`), (2) LIF threshold storage or positive leakage
  (`threshold > 0` or `leak > 0`), (3) lossy measure conversion hops along positive-weight edges'
  canonical routes (including intermediate hop source measures attributed to the edge's source
  node), (4a) non-LIF nodes reachable along zero-latency positive-weight edges from any directed
  non-LIF zero-latency cycle (quantum cutoff) and (4b) concept nodes lying on any positive-weight
  infinite-bandwidth directed cycle including LIF-mediated cycles (blocked re-entry), and (5)
  concept nodes with uncovered `(0, m, c)` dispatch when `unhandledLocusPolicy = OUT_NONE`.
  Non-zero locus handlers (`L != 0`) never count toward static coverage when `classifyLocus` is
  absent or `LOCUS_TOTAL` is enabled.
- **Open-time channel handler pinning**: each channel classifies its initial `inLocus` once at
  channel open time (tag `0` when `classifyLocus` is absent) and pins the resolved handler for
  its entire `open -> step -> close` lifecycle; subsequent continuous refills (which may update
  `inLocus`) and `SetOutLocus` updates never reclassify or switch the pinned handler. If no
  handler matches at open time, Core emits `UNHANDLED_LOCUS` and applies `UnhandledLocusPolicy`
  without invoking `open` or `close`.

**Key Properties**

- **Strict-Flag Mask Round-Trip and Precedence Monotonicity**: The 5-bit `AdapterStrictFlags` encoding is a bijection on `[0, 31]` (`strictNone = 0`,
  `strictDefault = 3`, `strictAll = 31`), rejecting any bit outside `[0, 31]`. Strengthening strict
  flags monotonically narrows the permitted fallback set for `IN`, `OUT(concept)`, and `OUT(NONE)`
  resolution, and enabling `OUT_CONCEPT_EXACT` disables both `(L, 0, c)` concept-wildcard matching
  and global `(0, 0, 0)` fallback regardless of the `OUT_CONCEPT` bit.
- **Static Coverage Totality under LOCUS_TOTAL**: When `LOCUS_TOTAL` is enabled (or `classifyLocus` is absent), static pre-flight validation
  (`AdapterValidForGraph`) on the downward-projected graph (`snapFlowGraphExitWeights`) guarantees
  total runtime resolution for every runtime locus tag `L`: every automatic `IN` entry, every
  `OUT(concept)` node, and every `OUT(NONE)` requirement across all five static emission sources
  (`graphRequiresOutNone`: incomplete projected routing splits, LIF threshold/leak, lossy conversion
  hops including intermediate hop measures, non-LIF zero-latency cycle reachability and concept
  nodes on positive-weight infinite-bandwidth cycles including LIF-mediated cycles, and `OUT_NONE`
  policy bypass) resolves to a concrete handler, so runtime dispatch can never trigger
  `UNHANDLED_LOCUS`.
- **Binary64 1-ULP Projection Parity for OUT(NONE) Coverage**: Exact IEEE-754 binary64 `0.1 + 0.9` (`36028797018963969 / 36028797018963968 > 1`) is accepted
  by `snapFlowGraphExitWeights` and projected downward to `36028797018963965 / 36028797018963968 < 1`,
  triggering `nodeHasIncompleteProjectedRouting` (and therefore `OUT(NONE)` coverage requirements)
  across all three routing exit kinds (`NONE`, `MATCH`, and `REST`).
- **Runtime Conservation across All Three Unhandled-Locus Roles**: Across all three unhandled-locus roles:
  1. Under both `UnhandledLocusPolicy.rest` and `UnhandledLocusPolicy.outNone`, an unhandled
     `OUT(concept)` arrival emits `UNHANDLED_LOCUS`, invokes neither `open` nor `close`, consumes `0`,
     retains `0` held measure, preserves `flowKind` and non-negativity on every routed `REST` share,
     keeps `dissipated >= 0`, and conserves total arriving measure `Q`
     (`sum(restRoutes) + dissipated + consumed + held = Q`); under `.outNone`, `restRoutes = []`
     and `dissipated = Q`.
  2. An unhandled `IN` entry emits `UNHANDLED_LOCUS`, invokes zero callbacks (`open`/`step`/`close`),
     injects `supplied = 0`, and closes the entry.
  3. An unhandled `OUT(NONE)` delivery emits `UNHANDLED_LOCUS` with `channelId = 0`, invokes zero
     output callbacks, and credits full arriving `Q` directly into `dissipated`.
- **Stateful Channel Handler Pinning and 1:1 Open-Close Pairing**: Stateful channel transition verification of open-time handler pinning and lifecycle pairing:
  1. When `resolve (classify initialIn) = some h`, across any finite sequence `ops` of active
     continuous `inLocus` refills (`refillInLocus`) and `outLocus` step updates (`stepUpdateOutLocus`),
     the pinned handler `h` remains invariant regardless of what `classify` would return on updated
     loci, with `openCount = 1`, `closeCount = 0`, and every trace event attributed to `h`.
  2. Terminating via `closeNormal` or `cancel` produces exact 1:1 pairing (`openCount = 1`,
     `closeCount = 1`) with every event (including `closed h`) dispatched to the same pinned `h`.
  3. Terminating via `releaseNoCallback` invokes zero teardown callbacks (`closeCount = 0`, trace
     unchanged).
  4. When `resolve (classify initialIn) = none`, across any operation sequence the channel stays in
     `unhandledOpen` with `openCount = 0`, `closeCount = 0`, and trace `[unhandledDiag (classify initialIn)]`.
- **Unclassified Invariance and v1.0 Callback Identity**: When `classifyLocus` is absent (non-vacuous even for zero-concept lexicons `nC = 0` or `nM = 0`):
  1. For any `strictFlags`, modifying any non-zero (`L != 0`) entries of `inHandlers`,
     `outExactHandlers`, `outWildcardHandlers`, `outNoneHandlers`, and `mergeLociForLocus` leaves
     every runtime resolution (`effectiveLocusTag`, `resolveIn`, `resolveOutConcept`,
     `resolveOutNone`, `resolveMergeLoci`) and every static coverage predicate (`staticCoversIn`,
     `staticCoversOutConcept`, `staticCoversOutNone`) strictly identical.
  2. An unspecialized v1.0 global `Adapter` wrapped via `ofGlobalAdapter` resolves every channel
     to the exact underlying v1.0 callback bundle, returns `(w, maxWeightLocus fallback entries)`
     with zero callback calls when `entries.length < 2`, and equals `adp.mergeLoci w entries`
     whenever `entries.length >= 2`.
- **Exhaustive Locus-Specialized Merge Dispatch and Rejection Fallback**: Exhaustive deterministic `mergeLoci` dispatch aligned with Tier 1 and native Core:
  1. When `entries.length < 2`: returns `(w, maxWeightLocus fallback entries)` immediately with
     zero merge callback invocations (neither `mergeLociForLocus` nor `mergeLociGlobal` is called).
  2. When `entries.length >= 2`, `classifyLocus = some f`, all entries classify to the same non-zero
     tag `L`, and `mergeLociForLocus L = some fn`: invokes `fn` — `.accepted loc` returns
     `(w', loc)`, whereas `.rejected` falls back directly to `(w', maxWeightLocus fallback entries)`
     without calling `mergeLociGlobal`.
  3. When `entries.length >= 2` and tags are mixed or zero (`uniformNonZeroTag = none`),
     `mergeLociForLocus L = none`, or `classifyLocus = none`: ignores `mergeLociForLocus` and uses
     `mergeLociGlobal` (falling back to `maxWeightLocus` on `.rejected` or `none`).

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_adapter_spec](verification.md#proof-iface_adapter_spec)

---

## 3. Abstract API Reference

This section defines the complete language-agnostic operation surface abstracted from concrete bindings. Per-binding retain/release mechanics (reference counting, RAII, or garbage collection), pointer/length spans, and out-parameter conventions belong to Tier 3 ([c-api.md](c-api.md)).

### 3.1 Value Types, Identifiers, and Enumerations

#### Identifiers and Core Values

| Type | Representation & Semantics |
|---|---|
| `MeasureId` | Context-global 1-based monotonic identifier (`0` = none; on `GraphBuilder.AddNode`, `0` auto-inherits when the concept has a unique allowed measure). |
| `ConceptId` | Context-global 1-based monotonic identifier (`0` = internal node without concept, or read-only `OUT(NONE)` in output callbacks). |
| `NodeId` | 1-based unified node identifier within a `GraphBuilder` or `Graph` (`0` = none). |
| `InstanceId` | 1-based direct child subgraph instance identifier within a `GraphBuilder` or `Graph` (`0` = direct local node or channel). |
| `ChannelId` | 1-based monotonic per-`Execution` boundary channel correlation key (`0` = none, also reported on `ACTIVATION_LIMIT_HIT` and `OUT(NONE)` `UNHANDLED_LOCUS`). |
| `LocusTag` | 32-bit unsigned host-assigned locus classification tag returned by optional `classifyLocus` (`0` = wildcard / unclassified; non-zero selects locus-specialized handlers and `mergeLociForLocus` overrides). |
| `Locus` | Opaque byte sequence owned by the host world (empty sequence allowed). Copied on entry (`Execution.Create`, `SetOutLocus`, `AddMatch`, `LocusSink.Write`) and borrowed read-only inside callbacks. |
| `Range` | Closed real interval `[min, max]` for concept parameters: `min` permits $-\infty$ (never $+\infty$), `max` permits $+\infty$ (never $-\infty$), neither may be `NaN`, and `min <= max`. |
| `ParamDesc` | Concept parameter specification `(name?, range)`: optional UTF-8 name (empty = positional only; non-empty names must be unique within a concept) paired with a validated `Range`. |
| `InHandler` | Specialized `IN` channel handler bundle `(open?, step, close?)` registered via `AdapterBuilder.SetInHandler` (`step` required; `open` and `close` optional). |
| `OutHandler` | Unified specialized `OUT` handler bundle `(open?, pulse, stream, close?)` registered via `AdapterBuilder.SetOutHandler` (`pulse` and `stream` always required; `open` and `close` required for `conceptId != 0` and forbidden/absent for `conceptId = 0`). |

#### Enumerations

| Enumeration | Values & Summary |
|---|---|
| `Status` | `OK`, `INVALID_ARGUMENT`, `INVALID_STATE`, `VALIDATION_FAILED`, `ALREADY_EXISTS`, `REENTRANT_CALL`, `NOT_FOUND`, `OUT_OF_MEMORY` (details in §5.1). |
| `ExitKind` | `NONE` (internal node without concept), `FLOW` (pre-split static exit), `MATCH` (target coupling), `REST` (unconsumed/unmatched residual complement). |
| `StepMode` | `FIXED` (uniform start-of-step LIF decay), `EXACT_SUBSTEP` (splits intra-step LIF crossings at $\tau_0$ and propagates $\Delta\tau - \tau_0$). |
| `ExecutionState` | `FINISHED` (naturally drained terminal state), `ACTIVE` (accepts `Step`/`Cancel`), `CANCELLED` (explicitly cancelled terminal state). |
| `FlowKind` | `CONTINUOUS` (stream from `IN`, finite-bandwidth pipe, or streaming `FLOW` exit), `PULSE` (discrete quantum from LIF firing or unsealing close). |
| `CloseReason` | `DEPLETED` (natural depletion or pulse completion), `BY_WORLD` (explicit host close via scope token), `CANCELLED` (explicit `Execution.Cancel`). |
| `DiagnosticCode` | `NONE`, `BANDWIDTH_CLAMPED`, `SUPPLIED_CLAMPED`, `CONSUMED_CLAMPED`, `MATCH_GAIN_CLAMPED`, `ACTIVATION_LIMIT_HIT`, `UNHANDLED_LOCUS`. |
| `JsonErrorCode` | `NONE`, `SYNTAX`, `SCHEMA_TYPE`, `MISSING_FIELD`, `UNKNOWN_FIELD`, `UNRESOLVED_REF`, `DUPLICATE_NAME`, `VALUE_OUT_OF_RANGE`, `VALIDATION_FAILED`. |
| `ValidationErrorCode` | `NONE`, `ARBITRAGE_CYCLE`, `EMPTY_GRAPH`, `EXIT_WEIGHT_OVERFLOW`, `ZERO_LATENCY_CYCLE`, `UNREACHABLE_CONVERSION`, `UNALLOWED_MEASURE`, `UNRESOLVED_MEASURE`, `INVALID_PARAM_COUNT`, `INVALID_EXIT_KIND`, `UNRESOLVED_CONCEPT`, `UNHANDLED_IN_MEASURE`, `UNHANDLED_OUT_CONCEPT`, `UNHANDLED_OUT_NONE`. |
| `AdapterStrictFlags` | 5-bit mask: `NONE` (`0`), `IN` (`1`), `OUT_CONCEPT` (`2`), `OUT_CONCEPT_EXACT` (`4`), `OUT_NONE` (`8`), `LOCUS_TOTAL` (`16`); presets `DEFAULT` (`3` = `IN \| OUT_CONCEPT`) and `ALL` (`31`). |
| `UnhandledLocusPolicy` | `REST` (`0`, emit `UNHANDLED_LOCUS` and route arriving `OUT(concept)` measure to `REST` preserving `flowKind`), `OUT_NONE` (`1`, emit `UNHANDLED_LOCUS` and dissipate directly to `OUT(NONE)`, bypassing `REST`). |

### 3.2 Object Operations

> **Shared-handle lifecycle**: Concrete bindings expose retain/release (or language-native reference counting, RAII, or GC) for the four shared immutable handles (`Context`, `Lexicon`, `Graph`, `Adapter`). All fallible operations return a `Status` alongside any output value.

#### `Context`

| Operation | Signature & Behavior |
|---|---|
| `Context.Create` | `(config?) -> Context` — creates a root `Context`. Optional `config`: `maxActivationsPerStep` (default `65536`; `0` = default), `quantumEpsilon` (finite $\ge 0$; `0` = default `1e-9`), and optional custom memory allocator policy. |

#### `LexiconBuilder` and `Lexicon`

| Object | Operation | Signature & Behavior |
|---|---|---|
| `LexiconBuilder` | `Create` | `(ctx) -> LexiconBuilder` — creates an empty single-owner builder bound to `ctx`. |
| `LexiconBuilder` | `Import` | `(sourceLexicon) -> Status` — atomically merges symbols and conversions from a same-`Context` `Lexicon` preserving IDs; diamond-idempotent; returns `ALREADY_EXISTS` on distinct-ID name collision. |
| `LexiconBuilder` | `AddMeasure` | `(name) -> MeasureId` — registers a non-empty unique UTF-8 measure name and allocates a context-global `MeasureId`. |
| `LexiconBuilder` | `AddConversion` | `(fromId, toId, rate, loss) -> Status` — adds a directed conversion edge (`rate > 0`, `loss` in $[0, 1)$); parallel edges allowed. |
| `LexiconBuilder` | `AddConcept` | `(name, allowedMeasures, params) -> ConceptId` — registers a unique concept with distinct measure whitelist (`[]` = any, `[m]` = auto-inherit, $\ge 2$ = explicit) and `ParamDesc` list. |
| `LexiconBuilder` | `LoadJson` | `(imports, json) -> (Status, JsonError)` — parses `ogmr-lexicon/1.0.0`, optionally merges `imports`, and atomically replaces staged content (rolls back content and ID allocator on error). |
| `LexiconBuilder` | `Clear` | `() -> Status` — clears staged measures, concepts, and conversions without recycling context-global IDs. |
| `LexiconBuilder` | `Build` | `() -> Lexicon` — validates global no-arbitrage in exact rational arithmetic and compiles optimal routes into an immutable `Lexicon` (leaves builder intact). |
| `LexiconBuilder` | `GetLastError` | `() -> ValidationError` — copies the most recent structured validation error without mutating builder state. |
| `LexiconBuilder` | `Release` | `()` — destroys the single-owner builder without affecting built lexicons. |
| `Lexicon` | `FindMeasure` / `FindConcept` | `(name) -> MeasureId` / `ConceptId` — resolves symbol by UTF-8 name (`NOT_FOUND` if absent). |
| `Lexicon` | `GetMeasureCount` / `GetMeasureAt` / `GetMeasureInfo` | `() -> count`; `(index) -> MeasureInfo`; `(id) -> MeasureInfo` — read-only measure queries (0-based `index` ordered ascending by `MeasureId`). |
| `Lexicon` | `GetConceptCount` / `GetConceptAt` / `GetConceptInfo` | `() -> count`; `(index) -> ConceptInfo`; `(id) -> ConceptInfo` — read-only concept queries (0-based `index` ordered ascending by `ConceptId`). |
| `Lexicon` | `GetConversionCount` / `GetConversionAt` | `() -> count`; `(index) -> ConversionInfo` — read-only queries over raw directed conversion edges. |
| `Lexicon` | `GetConversionRoute` | `(fromId, toId) -> ConversionRoute` — queries compiled canonical optimal route (`reachable`, `hops`, `rate`, `retention`). |
| `Lexicon` | `DumpJson` | `() -> string` — exports canonical lossless `ogmr-lexicon/1.0.0` UTF-8 JSON. |

*Records*: `MeasureInfo(id, name)`, `ConceptInfo(id, name, allowedMeasures, params)`, `ConversionInfo(fromMeasureId, toMeasureId, rate, loss)`, `ConversionRoute(reachable, hops, rate, retention)`, `ValidationError(code, instanceId, nodeId, exitKind, measureId, toMeasureId, conceptId, value)`, `JsonError(byteOffset, line, column, code)`.

#### `GraphBuilder` and `Graph`

| Object | Operation | Signature & Behavior |
|---|---|---|
| `GraphBuilder` | `Create` | `(lexicon) -> GraphBuilder` — creates an empty single-owner graph builder bound to `lexicon`. |
| `GraphBuilder` | `AddNode` | `(measureId?, conceptId?, threshold, leak, params) -> NodeId` — adds a direct local node (`instanceId = 0`), validating concept whitelist, parameter arity, and finite non-negative `threshold`/`leak`. |
| `GraphBuilder` | `AddInstance` | `(graph) -> InstanceId` — instantiates a compiled same-`Context` child `Graph` (`entryCount >= 0`) as a contiguous node slice, checking symbol presence in the target `Lexicon`. |
| `GraphBuilder` | `GetInstanceNode` | `(instanceId, childNodeId) -> NodeId` — maps a 1-based child node ID inside `instanceId` to its unified parent `NodeId` (`firstNodeId + childNodeId - 1`). |
| `GraphBuilder` | `AddChannel` | `(fromNodeId, toNodeId, exitKind, weight, bandwidth) -> Status` — adds a direct channel (`instanceId = 0`) between any two unified nodes (`weight` in $[0, 1]$; `bandwidth` in $[0, +\infty]$, with `0` lowered to $+\infty$). |
| `GraphBuilder` | `LoadJson` | `(namedGraphs, json) -> (Status, JsonError)` — parses recursive `ogmr-graph/1.0.0` with external `(name, graph)` assets and atomically replaces staged content (rolls back on error). |
| `GraphBuilder` | `Clear` | `() -> Status` — clears staged nodes, instances, and channels, restarting local `NodeId` and `InstanceId` numbering at `1`. |
| `GraphBuilder` | `Build` | `() -> Graph` — validates and compiles staged topology, child instance DAG, provenance, and (when `entryCount >= 1`) executable Core IR (leaves builder intact; rejects 0-node graphs with `EMPTY_GRAPH`). |
| `GraphBuilder` | `GetLastError` | `() -> ValidationError` — copies the most recent structured validation error without mutating builder state. |
| `GraphBuilder` | `Release` | `()` — destroys the single-owner builder without affecting built graphs. |
| `Graph` | `GetNodeCount` / `GetNodeAt` / `GetNodeInfo` | `() -> count`; `(index) -> NodeInfo`; `(nodeId) -> NodeInfo` — read-only unified node metadata and provenance (`id = index + 1`). |
| `Graph` | `GetChannelCount` / `GetChannelAt` | `() -> count`; `(index) -> ChannelInfo` — read-only internal channel metadata and provenance. |
| `Graph` | `GetInstanceCount` / `GetInstanceAt` / `GetInstanceInfo` | `() -> count`; `(index) -> InstanceInfo`; `(instanceId) -> InstanceInfo` — read-only direct child instance metadata (`id = index + 1`; `InstanceInfo.graph` is a borrowed view). |
| `Graph` | `GetEntryCount` / `GetEntryAt` | `() -> count`; `(index) -> GraphEntryInfo` — read-only canonical automatic `IN` entries in opening order (`0` for reusable 0-entry graphs). |
| `Graph` | `DumpJson` | `() -> string` — exports canonical flat `ogmr-graph/1.0.0` UTF-8 JSON. |

*Records*: `NodeInfo(id, instanceId, sourceNodeId, measureId, conceptId, threshold, leak, params)`, `ChannelInfo(fromNodeId, toNodeId, exitKind, instanceId, weight, bandwidth)`, `InstanceInfo(id, firstNodeId, nodeCount, graph)`, `GraphEntryInfo(measureId, topologyBandwidth)`.

#### `AdapterBuilder` and `Adapter`

| Object | Operation | Signature & Behavior |
|---|---|---|
| `AdapterBuilder` | `Create` | `(ctx) -> AdapterBuilder` — creates a builder bound to `ctx` with all callbacks and specialized handlers unset, `strictFlags = NONE`, and `unhandledLocusPolicy = REST`. |
| `AdapterBuilder` | Global `IN`/`OUT` setters (7) | `SetInChannelOpen`, `SetInChannelStep`, `SetInChannelClose`, `SetOutChannelOpen`, `SetOutChannelPulse`, `SetOutChannelStream`, `SetOutChannelClose` — sets or clears global fallback callbacks (global `IN` requires `inChannelStep` if any global `IN` callback is set; global `OUT` must be all 4 set or all 4 unset at `Build`). |
| `AdapterBuilder` | Global hook setters (4) | `SetMergeLoci`, `SetDiagnostic`, `SetCancelResidual`, `SetClassifyLocus` — sets or clears optional global hooks (`classifyLocus` absent treats every locus as tag `0`). |
| `AdapterBuilder` | `SetStrictFlags` | `(strictFlags) -> Status` — sets the 5-bit `AdapterStrictFlags` mask (default `NONE`; rejects unknown bits above `ALL` with `INVALID_ARGUMENT`). |
| `AdapterBuilder` | `SetUnhandledLocusPolicy` | `(policy) -> Status` — sets runtime `UnhandledLocusPolicy` (`REST` or `OUT_NONE`; default `REST`; rejects unknown values with `INVALID_ARGUMENT`). |
| `AdapterBuilder` | `SetInHandler` | `(locusTag, measureId, handler?) -> Status` — registers, replaces, or removes (`absent`) a specialized `InHandler` for `(locusTag, measureId)` (`measureId` must be non-zero; `handler.step` required). |
| `AdapterBuilder` | `SetOutHandler` | `(locusTag, measureId, conceptId, handler?) -> Status` — registers, replaces, or removes (`absent`) a specialized `OutHandler`. For `conceptId != 0`, all 4 callbacks are required. For `conceptId = 0` (`OUT(NONE)`), `(locusTag != 0, 0, 0)` is forbidden, `open`/`close` must be absent, and `pulse`/`stream` are required. |
| `AdapterBuilder` | `SetMergeLociForLocus` | `(locusTag, fn?) -> Status` — registers, replaces, or removes (`absent`) a locus-specific `mergeLoci` override for non-zero `locusTag` (used when all incoming merge entries classify to the same non-zero tag). |
| `AdapterBuilder` | `Clear` | `() -> Status` — clears all global callbacks, specialized handlers, `classifyLocus`, and `mergeLociForLocus` overrides, and resets `strictFlags = NONE` and `unhandledLocusPolicy = REST` while keeping `Context` binding. |
| `AdapterBuilder` | `Build` | `() -> Adapter` — validates that global `IN` is either valid (`inChannelStep` set) or completely unset with at least one `SetInHandler`, and global `OUT` is either all 4 set or all 4 unset (`VALIDATION_FAILED` on partial global sets or missing `IN` coverage), and compiles a stateless immutable `Adapter` (leaves builder intact). |
| `AdapterBuilder` | `Release` | `()` — destroys the single-owner builder without affecting built adapters. |
| `Adapter` | `ValidateGraph` | `(graph) -> (Status, ValidationError)` — pure, thread-safe read-only pre-flight check performing the exact static coverage validation run by `Execution.Create` on the projected graph (checks same `Context`, `entryCount >= 1`, every `IN` entry, every `OUT(concept)` node, and all 5 static `OUT(NONE)` sources: incomplete projected splits `< 1`, `threshold > 0` or `leak > 0`, lossy conversion hops including intermediate hop source measures attributed to edge source `nodeId`, (4a) non-LIF zero-latency cycle reachability for quantum cutoff and (4b) concept nodes on positive-weight infinite-bandwidth cycles including LIF-mediated cycles for blocked re-entry, and `OUT_NONE` policy bypass). |

#### `Execution`

| Operation | Signature & Behavior |
|---|---|
| `Execution.Create` | `(graph, adapter, desc?) -> Execution` — creates an `ACTIVE` run binding same-`Context` `graph` (`entryCount >= 1`) and `adapter` after running the exact static coverage check of `Adapter.ValidateGraph` (0-entry or uncovered graphs return `VALIDATION_FAILED`). Optional `desc`: `initialLocus` (default empty), `sourceTag` (default `0`), `stepMode` (default `FIXED`). Copies `initialLocus`; invokes **0 callbacks**. |
| `Execution.Step` | `(dTau, world) -> Status` — advances an `ACTIVE` run by finite `dTau >= 0`, passing `world` to all invoked callbacks; enforces per-`Execution` non-reentrancy. |
| `Execution.Cancel` | `(world) -> Status` — closes all open `IN` and `OUT(concept)` channels (`CANCELLED`), drains positive held residuals in 4-pass order via optional `cancelResidual`, zeroes held measure, and transitions to `CANCELLED`. |
| `Execution.GetState` | `() -> ExecutionState` — returns `ACTIVE`, `FINISHED`, or `CANCELLED` (sentinel `0` / absent ID returns `FINISHED` in the abstract model; never call on a released handle). |
| `Execution.Release` | `()` — destroys the `Execution` with **0 callbacks** (call `Cancel` first if close or residual callbacks are needed). |

#### Scoped Callback Tokens (`OpenScope`, `InScope`, `OutScope`, `LocusSink`)

| Token | Operation | Signature & Behavior |
|---|---|---|
| `OpenScope` | `SetBandwidth` | `(bandwidth) -> Status` — sets effective boundary bandwidth $B_{\text{eff}}$ (last write wins; default $+\infty$; `0` = sealed hold; `< 0`/`NaN`/$-\infty$ clamps to `0` + `BANDWIDTH_CLAMPED`). |
| `OpenScope` | `SetOutLocus` | `(locus) -> Status` — copies initial persistent world-owned `outLocus` (last write wins; isolated from `inLocus`). |
| `OpenScope` | `Close` | `() -> Status` — requests immediate `BY_WORLD` close (on `outChannelOpen`, routes arrival to `REST` preserving `flowKind`). |
| `InScope` | `Supply` | `(amount) -> Status` — submits continuous external supply (last write wins; default `0`; clamped to `[0, budget]` + `SUPPLIED_CLAMPED`). |
| `InScope` | `SetOutLocus` | `(locus) -> Status` — copies updated persistent `outLocus` (last write wins; isolated from `inLocus`; carried on emitted tokens). |
| `InScope` | `Close` | `() -> Status` — schedules `BY_WORLD` close at the end of `inChannelStep` (delivers optional `inChannelClose`). |
| `OutScope` | `Consume` | `(amount) -> Status` — submits consumption drawn from `budget` (last write wins; default `0`; clamped to `[0, budget]` + `CONSUMED_CLAMPED`). |
| `OutScope` | `AddMatch` | `(hitLocus, gain) -> Status` — appends a target coupling share applied to the unconsumed residual pool; rejects `< 0` or non-finite `gain` with `INVALID_ARGUMENT`; sum `> 1` within one callback normalizes proportionally + `MATCH_GAIN_CLAMPED`. |
| `OutScope` | `SetOutLocus` | `(locus) -> Status` — copies updated persistent `outLocus` (last write wins; isolated from `inLocus`; carried on subsequent callbacks and exits). |
| `OutScope` | `Close` | `() -> Status` — on `outChannelStream`, schedules `BY_WORLD` close and unseals $q_{\text{after}}$ as `PULSE`; on `outChannelPulse`, no-op returning `OK` (pulses always close `DEPLETED`). |
| `LocusSink` | `Write` | `(locus) -> Status` — copies merged locus bytes inside `mergeLoci` (last successful write wins). |

### 3.3 Adapter Callbacks and Firing Sequence

Every callback receives the per-call host `world` passed to `Execution.Step(dTau, world)` or `Execution.Cancel(world)`. Borrowed payload views (`inLocus`, `outLocus`, `locus`, `params`, `entries`) and scoped tokens expire when the callback returns. No callback exposes graph topology, node IDs, instance IDs, or downstream exit weights (`FLOW`, `MATCH`, `REST`). When specialized handlers are registered, Core classifies a channel's initial `inLocus` once at channel open time via optional `classifyLocus` (tag `0` when absent), resolves the highest-precedence handler per §2.3, and pins that handler across the channel's entire `open -> step -> close` lifecycle; subsequent continuous refills (which may update `inLocus`) and `SetOutLocus` updates do not reclassify or switch the pinned handler. If no handler matches at open time, Core emits `UNHANDLED_LOCUS` and applies `UnhandledLocusPolicy` without invoking `open` or `close`.

| Callback | Req. | When Invoked | Payload Fields | Scope Token | Default (if optional) / Host Contract |
|---|---|---|---|---|---|
| `inChannelOpen` | Opt. | Once per automatic `IN` entry in canonical order on the first `Step` (Stage 0). | `channelId`, `measureId`, `entryIndex` (0-based), `entryCount`, `topologyBandwidth`, `inLocus`, `sourceTag` | `OpenScope` | Default: $B_{\text{eff}} = +\infty$, `outLocus = inLocus`, stay open. |
| `inChannelStep` | **Bundle** | Once per open `IN` channel on every `Step` (Stage 1), including $\Delta\tau = 0$ (`budget = 0`). | `channelId`, `measureId`, `dTau`, `budget`, `inLocus`, `outLocus`, `sourceTag` | `InScope` | Required inside `InHandler` and global `IN` fallback. Submit supply via `InScope.Supply` (default `0`, clamped to `[0, budget]`), optionally update `outLocus` or `Close`. |
| `inChannelClose` | Opt. | Once when an open `IN` channel closes (`BY_WORLD` or `CANCELLED`; skipped on `Release`). | `channelId`, `measureId`, `reason`, `inLocus`, `outLocus`, `sourceTag` | None (read-only) | Default: no-op. |
| `outChannelOpen` | **Bundle** | When an `OUT(concept)` channel opens (Stages 0–2; never for `OUT(NONE)` or continuous `StreamKey` reuse). | `channelId`, `flowKind`, `measureId`, `conceptId`, `params`, `topologyBandwidth`, `inLocus`, `sourceTag` | `OpenScope` | Required inside `OUT(concept)` `OutHandler` and global `OUT` fallback (forbidden for `OUT(NONE)`). Configure $B_{\text{eff}}$ (default $+\infty$; `0` = sealed hold), `outLocus`, or immediate `Close` (routes arrival to `REST` preserving `flowKind`). |
| `outChannelPulse` | **Bundle** | Instantaneous `OUT(concept)` (`PULSE`, $B_{\text{eff}} = +\infty$) or discrete read-only `OUT(NONE)` spill (`conceptId = 0`). | `channelId`, `measureId`, `conceptId`, `params`, `budget`, `inLocus`, `outLocus`, `sourceTag` | `OutScope` (`none` on `OUT(NONE)`) | Required inside `OutHandler` and global `OUT` fallback. On `OUT(concept)`: `Consume` / `AddMatch` / `SetOutLocus` (`Close` is a no-op; closes `DEPLETED`). On `OUT(NONE)`: read-only, unrefusable. |
| `outChannelStream` | **Bundle** | Time-stepped `OUT(concept)` (`CONTINUOUS`, or `PULSE` with finite $B_{\text{eff}}$) or coalesced continuous `OUT(NONE)` flush (`conceptId = 0`, once per active stream origin per step at Stage 2 end). | `channelId`, `measureId`, `conceptId`, `params`, `dTau`, `budget`, `inLocus`, `outLocus`, `sourceTag` | `OutScope` (`none` on `OUT(NONE)`) | Required inside `OutHandler` and global `OUT` fallback. On `OUT(concept)`: `Consume` / `AddMatch` / `SetOutLocus` / `Close` (unseals $q_{\text{after}}$ as `PULSE`, closes `BY_WORLD`). On `OUT(NONE)`: read-only, unrefusable. |
| `outChannelClose` | **Bundle** | Paired 1:1 with `outChannelOpen` on `DEPLETED`, `BY_WORLD`, or `CANCELLED` (skipped on `Release`; never for `OUT(NONE)`). | `channelId`, `measureId`, `conceptId`, `reason`, `params`, `inLocus`, `outLocus`, `sourceTag` | None (read-only) | Required inside `OUT(concept)` `OutHandler` and global `OUT` fallback (forbidden for `OUT(NONE)`). Clean up channel-scoped or reversible host effects. |
| `classifyLocus` | Opt. | On channel open, `OUT(NONE)` dispatch, and `mergeLoci` uniform-tag checks (invoked with live `world` under the non-reentrancy guard). | `locus` | None (read-only) | Returns `LocusTag` (`0` = wildcard/unclassified). Default when absent: every locus maps to `0`. |
| `mergeLoci` | Opt. | Whenever $\ge 2$ positive-weight branches merge into a shared pool (LIF, finite-bandwidth pipe on positive discharge, or continuous `OUT` `inLocus`). | `entries`: sequence of `(locus, weight)` (`weight >= 0`; tiny relative weights may rescale to `0`) | `LocusSink` | Checks `SetMergeLociForLocus(L)` first when all entries classify to one non-zero tag `L` (if that override returns `false` or omits `LocusSink.Write`, falls back directly to first-maximum-weight without calling global `mergeLoci`); otherwise checks global `mergeLoci` and then first-maximum-weight. |
| `diagnostic` | Opt. | On any boundary clamping event (`BANDWIDTH_CLAMPED`, `SUPPLIED_CLAMPED`, `CONSUMED_CLAMPED`, `MATCH_GAIN_CLAMPED`), `ACTIVATION_LIMIT_HIT`, or `UNHANDLED_LOCUS`. | `code`, `channelId` (`0` for `ACTIVATION_LIMIT_HIT` and `OUT(NONE)` `UNHANDLED_LOCUS`), `reported` (`locusTag` for `UNHANDLED_LOCUS`), `clamped` (`0` for `UNHANDLED_LOCUS`), `sourceTag` | None (read-only) | Default: ignored. |
| `cancelResidual` | Opt. | During `Execution.Cancel` after all open channels close, once per positive held residual slot in 4-pass order (`outChannels`, `nodeAcc`, `intBufs`, `pendingTokens`). | `measureId`, `amount`, `locus`, `sourceTag` | None (read-only) | Default: residual notifications suppressed (open-channel close callbacks still run). |

#### Callback Firing Sequence

```text
Execution.Create(graph, adapter, desc?)
  └── 0 callbacks (runs Adapter.ValidateGraph static coverage check)

Execution.Step(dTau, world)
  ├── Stage 0: First step opens auto-IN -> optional classifyLocus -> inChannelOpen [Opt, OpenScope]
  │              (or diagnostic(UNHANDLED_LOCUS) + zero-supply close if unmatched)
  │              (optional diagnostic(BANDWIDTH_CLAMPED); if closed -> inChannelClose(BY_WORLD))
  │            Initial cascade for carried work & ready LIFs (*)
  ├── Stage 1: Each open IN -> pinned inChannelStep [InScope]
  │              (optional diagnostic(SUPPLIED_CLAMPED); if closed -> inChannelClose(BY_WORLD))
  │            FIXED-mode LIF decay (dTau > 0) + zero-latency input cascade (*)
  ├── Stage 2: Causal condensation-DAG wave (each dispatch followed by cascade (*)):
  │              • finite-bandwidth pipes (dTau > 0; mergeLoci if >= 2 positive entries)
  │              • OUT(concept) channels: pinned outChannelPulse or outChannelStream
  │                -> diagnostic (if clamped) -> discrete OUT(NONE) outChannelPulse
  │                -> pinned outChannelClose (DEPLETED on pulse; BY_WORLD if stream closed)
  │            EXACT_SUBSTEP tail LIF decay (dTau > 0) + remaining cascades (*)
  │            Coalesced continuous OUT(NONE) flush -> resolved outChannelStream (OutScope = none)
  │              (or diagnostic(UNHANDLED_LOCUS) + direct dissipated ledger record if unmatched)
  │            If activation cap hit with work left -> diagnostic(ACTIVATION_LIMIT_HIT)
  └── Stage 3: Close drained OUT(concept) -> pinned outChannelClose(DEPLETED; continuous only if dTau > 0)
               Retire empty OUT(NONE) sinks (no callback)
               If no keep-alive work -> flush dead lossless LIFs (outChannelPulse, OUT(NONE)) -> FINISHED

(*) Cascade callbacks on token arrival / LIF firing: mergeLoci (>= 2 positive entries; checks
    mergeLociForLocus on uniform non-zero tag first), optional classifyLocus -> outChannelOpen
    (new OUT(concept) channels; or diagnostic(UNHANDLED_LOCUS) + UnhandledLocusPolicy routing
    without open/close) -> optional diagnostic(BANDWIDTH_CLAMPED) -> optional outChannelClose(BY_WORLD)
    on immediate open-rejection, and discrete OUT(NONE) outChannelPulse spills.

Execution.Cancel(world)
  ├── Close all open IN -> pinned inChannelClose(CANCELLED) [Opt]
  ├── Close all open OUT(concept) -> pinned outChannelClose(CANCELLED)  (OUT(NONE) retired silently)
  └── 4-pass residual drain (outChannels -> nodeAcc -> intBufs -> pendingTokens)
        -> cancelResidual [Opt]  (no step, cascade, mergeLoci, or diagnostic callbacks) -> CANCELLED

Execution.Release()
  └── 0 callbacks (call Cancel first if close or residual callbacks are needed)
```

---

## 4. Authoring, Composition, and JSON Interchange

OGMR provides three composable authoring workflows that compile into validated immutable assets:

- **Lexicons**: separate UTF-8 namespaces for measures and concepts, global no-arbitrage conversion routing, and atomic diamond-idempotent `Import`.
- **Unified `GraphBuilder` & `Graph`**: direct node/channel authoring or arbitrary-depth subgraph nesting via `AddInstance` + `GetInstanceNode`. Non-empty 0-entry graphs build as reusable fragments (`Execution.Create` requires `entryCount >= 1`), and cold-path provenance queries stay isolated from runtime callbacks.
- **JSON Interchange**: `ogmr-lexicon/1.0.0` and recursive `ogmr-graph/1.0.0` support atomic `LoadJson` replacement and canonical `DumpJson` export (details in §4.2).

### 4.1 Example: Nested Graph JSON (`ogmr-graph/1.0.0`)

Assuming a `Lexicon` with measures `mana` and `fire`, a conversion `mana -> fire`, and a 0-parameter concept `heat_wave` uniquely bound to `fire`, the payload below combines a direct local entry (`in_mana`), an inline reusable 0-entry subgraph (`sub.heat_sink`), a named child instance (`fire_branch`), symmetric local/instance endpoints in `channels`, and optional `lexicon` metadata:

```json
{
  "format": "ogmr-graph/1.0.0",
  "lexicon": "demo.frostfire",
  "subgraphs": {
    "sub.heat_sink": {
      "nodes": [
        { "name": "heat", "concept": "heat_wave" }
      ]
    }
  },
  "nodes": [
    { "name": "in_mana", "measure": "mana" }
  ],
  "instances": [
    { "graph": "sub.heat_sink", "name": "fire_branch" }
  ],
  "channels": [
    {
      "from": "in_mana",
      "to": { "instance": "fire_branch", "node": "heat" },
      "weight": 1.0,
      "bandwidth": 10.0
    }
  ]
}
```

`GraphBuilder.LoadJson` validates and stages this hierarchy atomically while preserving instance provenance for cold-path inspection. `Graph.DumpJson` exports the canonical flattened graph (preserving topology, authored weights, node definitions, `entryCount`, and executable behavior while omitting `subgraphs`, `instances`, and optional metadata).

### 4.2 Authoring, Composition, and Interchange Contracts

#### Lexicon Import and Build Soundness

`LexiconBuilder` merges independent Lexicons from the same `Context` via `Import` and
compiles them into an immutable `Lexicon` via `Build`:

1. Importing a `Lexicon` from another `Context` returns `INVALID_ARGUMENT`.
2. If two distinct Context IDs share the same UTF-8 name within a namespace, `Import` fails
   atomically with `ALREADY_EXISTS` without mutating staged content or ID allocator state.
3. Re-importing the same `Lexicon` (including across diamond dependency graphs) is idempotent.
4. `Build` sorts sparse Context measure IDs in ascending order into compact internal indices for
   deterministic tie-breaking, preserves every concept's `allowedMeasures` whitelist and
   parameter bounds (with optional non-empty names), validates conversion edges, and verifies
   global no-arbitrage (Tier 0 §1).
5. For fixed context-global IDs, permuting staged measure, concept, and conversion records yields
   the same compiled symbol indices and canonical routing table.

**Key Properties**

- **Builder Status Precedence and Validation**: `LexiconBuilder` and `GraphBuilder` share uniform error precedence and delegate static checks
  to Tier 0–1 validators:

  1. Sentinel `0` IDs, duplicate whitelist entries, duplicate non-empty parameter names (unnamed
     positional parameters are permitted), and out-of-domain builder scalars (see §5.2 for full
     scalar domains) return `INVALID_ARGUMENT` before unknown non-zero domain ID lookups return
     `NOT_FOUND`. Out-of-range 0-based positional indices in inspection queries return
     `INVALID_ARGUMENT`.
  2. Concept measure resolution follows `allowedMeasures`: an empty whitelist requires an explicit
     measure, a single-element whitelist `[m]` allows omitting the measure (inheriting `m`) or
     passing `m`, and whitelists of two or more require an explicit listed member.
  3. Node threshold and leak rules follow Tier 1 ($\Theta = 0$ accepts any $\gamma \ge 0$), channel
     exit rules follow Tier 1, and authored internal-channel bandwidth rejects `< 0` with
     `INVALID_ARGUMENT` while lowering `0` to $+\infty$ (unlike boundary `OpenScope.SetBandwidth`,
     where `0` seals a channel in hold mode and `< 0` clamps to `0` with `BANDWIDTH_CLAMPED`).
  4. `GraphBuilder.AddInstance` rejects cross-`Context` child graphs with `INVALID_ARGUMENT`;
     `GraphBuilder.GetInstanceNode` rejects sentinel `0` IDs with `INVALID_ARGUMENT` before unknown
     non-zero instance or child-node IDs return `NOT_FOUND`.
- **Builder Clear Semantics**: Calling `Clear` on either authoring builder idempotently removes staged items while keeping
  its `Context` and `Lexicon` bindings intact:

  1. `LexiconBuilder.Clear` clears staged measures, concepts, and conversions without resetting or
     recycling context-global measure or concept IDs.
  2. `GraphBuilder.Clear` clears staged nodes, channels, and child instances while keeping its
     owning `Context` and target `Lexicon`, restarting both local 1-based node IDs and local
     1-based instance IDs from `1`.
- **Structured Builder Validation Error Contract**: `LexiconBuilder` and `GraphBuilder` each hold a structured `ValidationError` slot queryable
  via `GetLastError`, separate from staged authored content:

  1. New builders start with an empty error (`NONE`, all IDs and `value` zeroed). Accepted mutable
     operations (including `Clear`, `Build`, and `LoadJson`) reset `lastError` on entry; on
     validation failure they record a structured `ValidationError` while preserving prior staged
     content (and ID allocator state on `LexiconBuilder`).
  2. Read-only queries (`GetLastError`, `GetInstanceNode`) preserve `lastError` and staged content:
     `GetLastError` returns `INVALID_ARGUMENT` if a required argument is absent, and otherwise
     returns a copy of `lastError`. (Native output-slot initialization and custom-allocator
     reentry belong to Tier 3.)
  3. On `VALIDATION_FAILED`, `LexiconBuilder.Build` populates `lastError` — reporting
     `ARBITRAGE_CYCLE` (with offending measure IDs) whenever exact rational cycle gain exceeds $1$.
     Because a binary64 diagnostic `value` may round to `1.0` for sub-ULP gains, check the error
     code rather than `value > 1.0`.
  4. On `VALIDATION_FAILED`, `GraphBuilder.Build` populates `EMPTY_GRAPH` (0-node graphs),
     `EXIT_WEIGHT_OVERFLOW` (`nodeId`, `instanceId`), `ZERO_LATENCY_CYCLE` (`nodeId`, `instanceId`,
     cycle gain `value >= 1`), or `UNREACHABLE_CONVERSION` (`nodeId`, `instanceId`, `measureId`,
     `toMeasureId`).
  5. `AddNode`, `AddInstance`, and `AddChannel` populate `UNRESOLVED_MEASURE`, `UNALLOWED_MEASURE`,
     `UNRESOLVED_CONCEPT`, `INVALID_PARAM_COUNT`, and `INVALID_EXIT_KIND` with the offending symbol
     or node provenance.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_lexicon_builder](verification.md#proof-iface_lexicon_builder)

#### Unified Graph Authoring, Nested Composition, and Permutation Invariance

Unified `GraphBuilder` authoring and acyclic subgraph instance DAG composition separate the
authored `Graph` asset (topology, child instance DAG, and provenance) from executable Core IR
while keeping composition invisible to runtime callbacks:

1. **Unified build gate**: `GraphBuilder.Build` rejects empty 0-node graphs (`EMPTY_GRAPH`),
   builds non-empty 0-entry graphs as reusable subgraphs without executable Core IR, and compiles
   executable Core IR whenever `entryCount >= 1`.
2. **Automatic entry propagation**: a local node is an automatic `IN` entry iff it has no concept
   and no incoming channel; an instantiated child node is an automatic `IN` entry iff it was an
   entry in the child graph and receives no incoming channel from the parent.
3. **Flattening transparency**: a composed `Graph` whose flattened flow topology matches a
   directly authored graph compiles to identical Core IR (exposing no provenance to callbacks)
   and produces identical runtime traces across all worlds, adapters, configurations, and
   schedules.
4. **Instance-order invariance**: swapping two adjacent child instances and updating channel
   endpoints yields an isomorphic flow graph; when automatic `IN` entries have distinct
   topological signatures, their canonical opening order is unchanged.

**Key Properties**

- **Unified Graph Builder Soundness**: `GraphBuilder.Build` compiles both 0-entry reusable subgraphs and executable graphs into one
  immutable `Graph` asset:

  1. Empty 0-node graphs fail with `VALIDATION_FAILED` (`EMPTY_GRAPH`).
  2. Any successful `Build` yields a non-empty `Graph` retaining exact authored topology, acyclic
     child instance DAG, and provenance, while absorbing binary64 exit-weight excess in
     $(1, 1 + n \cdot 2^{-52}]$ via downward projection during compilation.
  3. Executable Core IR is compiled iff `entryCount >= 1`: 0-entry assets omit Core IR (reusable
     via `AddInstance`, rejected by `Execution.Create` with `VALIDATION_FAILED`), while
     `entryCount >= 1` produces valid, well-typed Core IR ready for execution.
- **Authoring 1-ULP Downward Weight Projection**: Binary64 weights such as `0.1 + 0.9` (exact rational sum $1 + 2^{-55}$) can slightly exceed
  `1` from representation rounding. During Core IR compilation, `GraphBuilder.Build` applies
  deterministic downward weight projection while keeping authored weights untouched:

  1. For an outgoing `(node, exit)` group of $n$ positive weights with exact rational sum
     $S = \sum w_i$:
     - If $S \le 1$, weights pass through unchanged.
     - If $1 < S \le 1 + n \cdot 2^{-52}$, compilation projects the group downward to $w'_i$ with
       $0 < w'_i \le w_i$ and $\sum w'_i \le 1$: on binary64 inputs, it repeatedly decrements the
       largest positive weight by 1 binary64 ULP (breaking ties by smallest edge index) until
       $\sum w'_i \le 1$, falling back to exact proportional scaling $w_i / S$ on non-binary64
       rationals. The authored `Graph` and `DumpJson` keep the original weights intact.
     - If $S > 1 + n \cdot 2^{-52}$, compilation fails with `EXIT_WEIGHT_OVERFLOW`.
  2. Projection preserves all endpoints, exit kinds, bandwidths, and positive signs, guaranteeing
     sub-Markov conservation ($\sum w'_i \le 1$) in Core IR.
- **Bidirectional Node, Channel, and Instance Provenance Soundness**: Cold-path inspection maintains a bidirectional provenance map between a parent `Graph` (or
  `GraphBuilder`) and its direct child instances:

  1. **Forward lookup**: `GraphBuilder.GetInstanceNode(instanceId, childNodeId)` succeeds with
     parent `nodeId` iff `Graph.GetInstanceInfo(instanceId)` reports a contiguous slice
     `[firstNodeId, firstNodeId + nodeCount)` with `1 <= childNodeId <= nodeCount` and
     `nodeId = firstNodeId + (childNodeId - 1)`, in which case `Graph.GetNodeInfo(nodeId)` reports
     `(instanceId, sourceNodeId = childNodeId)`.
  2. **Reverse lookup**: for every 1-based `nodeId`, `Graph.GetNodeInfo(nodeId)` reports either a
     direct local node (`instanceId == 0`, `sourceNodeId == 0`, outside every instance slice) or an
     instantiated child node (`instanceId != 0`) matching `GetInstanceInfo` and `GetInstanceNode`.
  3. **Channel provenance**: every channel from `Graph.GetChannelAt` carries either
     `instanceId == 0` (direct parent channel) or a direct child `instanceId` matching both
     endpoints' `Graph.GetNodeInfo`.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_composition](verification.md#proof-iface_composition)

#### Extension Lowering Soundness

Any higher-level authoring builder, domain DSL, or custom loader built on top of OGMR
satisfies three soundness rules when lowered into the core flow-graph validator:

1. Compilation succeeds if and only if the extension lowers to a flow graph that passes all static
   validation checks.
2. Every compiled result automatically inherits all Core IR type and validity guarantees, as well
   as runtime measure conservation, unique `ChannelId` allocation, and the global no-arbitrage
   valuation bound across every schedule.
3. Two extensions that lower to the same flow graph compile to identical Core IR and produce
   identical runtime traces under every execution schedule.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_extension](verification.md#proof-iface_extension)

#### Typed JSON Interchange Codec and Exact Round-Trip

OGMR defines two canonical JSON interchange formats — `ogmr-lexicon/1.0.0` for lexicons and
recursive `ogmr-graph/1.0.0` for graphs — with deterministic lowering, atomic builder loading,
and canonical export:

1. **Parsing, metadata, and parameter naming**: lexical parsing and JSON Schema checks run before
   semantic lowering and report structured diagnostics. Lexicons are unnamed in Core: `id` and
   `lexicon` metadata are optional on input and omitted on export. Unnamed positional concept
   parameters omit `"name"`, while any explicit `"name"` must be non-empty and unique within the
   concept.
2. **Recursive graph loading**: `ogmr-graph/1.0.0` resolves external pre-compiled `Graph` assets
   (multiple aliases may reference the same handle), lexically scoped inline `subgraphs` (an
   acyclic DAG capped at depth 64; omitted `format`/`lexicon`/`id` inherit outer context), local
   `nodes` (1-based `1..L`), named or anonymous `instances` (1-based `1..K`, flattened to parent
   node IDs `L+1..`), and symmetric `channels` between any local or instance endpoints. Omitted
   `measure` inherits a concept's unique bound measure; parameters accept positional arrays or
   named objects; omitted, `null`, or `0` internal bandwidth lowers to $+\infty$, while negative
   bandwidth is rejected. Empty 0-node graphs and cyclic subgraph references fail validation
   (contractive or buffered flow feedback cycles are valid); 0-entry graphs load cleanly without
   executable Core IR.
3. **Atomic replacement**: accepted `LoadJson` calls reset `lastError` on entry and commit only
   after full validation succeeds; any failure rolls back staged content (and ID allocator state
   on `LexiconBuilder`), recording semantic validation errors in `lastError`.
4. **Canonical export**: `DumpJson` emits measures, conversions, concept whitelists, parameter
   bounds (omitting `"name"` on unnamed parameters), 1-based node order, and flat local-endpoint
   channels. Compiled lexicons round-trip losslessly; valid graphs (including accepted weight
   excess in $(1, 1 + n \cdot 2^{-52}]$ and 0-entry fragments) round-trip losslessly in flattened
   topology, authored weights, node definitions, and executable behavior (omitting optional
   metadata and instance DAG provenance).

**Key Properties**

- **Lexicon JSON Exact Round-Trip**: Exporting any compiled `Lexicon` via `DumpJson` and reloading via `LoadJson` always succeeds
  as an exact round-trip, preserving all measure and concept names, `allowedMeasures` whitelists,
  parameter bounds (including optional non-empty names), conversion edges, and optimal conversion
  routes.
- **Graph JSON Exact Round-Trip**: Exporting any valid `Graph` via `DumpJson` and reloading via `LoadJson` preserves vertex
  count, 1-based node order, node definitions, exact authored weights (including accepted binary64
  excess in $(1, 1 + n \cdot 2^{-52}]$), `entryCount`, and compiled Core IR (when
  `entryCount >= 1`), covering both 0-entry reusable fragments and composed graphs. Export flattens
  `subgraphs`, `instances`, optional metadata, and child instance DAG provenance into canonical
  flat form.
- **Graph JSON Lowering Soundness**: Whenever lowering an `ogmr-graph/1.0.0` payload succeeds:

  1. Every supplied external `Graph` belongs to the same `Context` and matches its source `Lexicon`
     symbols.
  2. Every child instance (inline subgraph or cross-Lexicon external `Graph`) embeds into the
     parent's context-global measure and concept IDs while preserving symbol identity on every node.
  3. The resulting `Graph` is non-empty, retains its acyclic child instance DAG and bidirectional
     provenance, passes authoring validation, and compiles valid, well-typed Core IR iff
     `entryCount >= 1`.
- **Atomic Builder LoadJson Replacement**: `LoadJson` replaces staged builder content atomically and rolls back completely on failure:

  1. **Commit-or-rollback staging**: candidate content commits only after full syntax, schema, and
     semantic validation succeed; any failure leaves prior staged state unchanged (and semantic
     validation failures update `lastError` per the builder error contract).
  2. **`LexiconBuilder.LoadJson`**: enforces same-`Context` ownership on pre-compiled `imports`,
     merges imported symbols under their context-global IDs (idempotent on diamond re-imports,
     rejecting distinct-ID name collisions), permits unnamed positional parameters while requiring
     explicit `"name"` values to be non-empty, allocates fresh monotonic IDs only for newly
     declared JSON symbols, and rolls back both staged lexicon state and ID allocator counters on
     error.
  3. **`GraphBuilder.LoadJson`**: preserves the builder's `Context` and target `Lexicon`, verifies
     same-`Context` ownership on all external `Graph` assets, and stages a buildable graph on
     success while leaving prior staged content untouched on error.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_json_codec](verification.md#proof-iface_json_codec)

---

## 5. Status Codes, Scalar Domains, and Callback Permissions

### 5.1 Status Codes

| Status | Semantics |
|---|---|
| `OK` | Operation succeeded. |
| `INVALID_ARGUMENT` | Missing required input, absent scoped callback token (including on read-only `OUT(NONE)`), empty name, out-of-domain or non-finite scalar on a rejecting domain (see §5.2), out-of-range 0-based positional index (unknown non-zero domain IDs return `NOT_FOUND`), cross-Context asset or live foreign callback token, or sentinel `0` ID. |
| `INVALID_STATE` | Expired callback token (regardless of former Context), terminal `Execution` (`FINISHED`/`CANCELLED`), or action disallowed for the active callback role. |
| `VALIDATION_FAILED` | Lexicon arbitrage cycle, empty 0-node graph, sub-Markov exit weight sum exceeding $1 + n \cdot 2^{-52}$, unreachable measure conversion, non-contractive zero-latency cycle, 0-entry `Graph` passed to `Execution.Create` or `Adapter.ValidateGraph`, `Adapter` lacking required `IN` or `OUT` handler coverage on `AdapterBuilder.Build` / `Adapter.ValidateGraph` / `Execution.Create`, or invalid JSON payload / cyclic subgraph reference. |
| `ALREADY_EXISTS` | Duplicate symbol name within a Lexicon namespace, or distinct-ID name collision during atomic `Import`. |
| `REENTRANT_CALL` | Control call (`Step` or `Cancel`) targeting an `Execution` that is currently executing an `Adapter` callback (directly or across nested callbacks). Custom allocator callback reentry into mutable builders belongs to Tier 3. |
| `NOT_FOUND` | Unknown non-zero domain ID (Measure, Concept, Node, or Instance) or absent symbol name in a read-only lookup query (out-of-range positional indices return `INVALID_ARGUMENT`). |
| `OUT_OF_MEMORY` | Underlying memory allocator failed to satisfy an allocation request. |

### 5.2 Scalar Input Domains (Reject vs. Clamp)

Authoring inputs, step durations, and match gains reject out-of-domain or non-finite values with `INVALID_ARGUMENT`, whereas runtime open-bandwidth, supply, and consumption callbacks clamp out-of-domain inputs and emit a diagnostic event:

| Operation & Parameter | Valid Domain | Special Values | Out-of-Domain Behavior |
|---|---|---|---|
| `Context.Create` (`quantumEpsilon`) | Finite $\ge 0$ | `0` selects default `1e-9` | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $\pm\infty$ |
| `Context.Create` (`maxActivationsPerStep`) | Non-negative integer | `0` selects default `65536` | **Reject** (`INVALID_ARGUMENT`) on $< 0$ or non-integer (always valid on unsigned integer types) |
| `LexiconBuilder.AddConversion` (`rate`) | Finite $> 0$ | — | **Reject** (`INVALID_ARGUMENT`) on $\le 0$, `NaN`, or $\pm\infty$ |
| `LexiconBuilder.AddConversion` (`loss`) | Finite $[0, 1)$ | `0` = lossless | **Reject** (`INVALID_ARGUMENT`) on $< 0$, $\ge 1$, `NaN`, or $\pm\infty$ |
| `LexiconBuilder.AddConcept` (`ParamDesc.range`) | `min <= max`, no `NaN` | `min` allows $-\infty$ (not $+\infty$); `max` allows $+\infty$ (not $-\infty$) | **Reject** (`INVALID_ARGUMENT`) on `NaN`, `min > max`, `min` $= +\infty$, or `max` $= -\infty$ |
| `GraphBuilder.AddNode` (`threshold`, `leak`) | Finite $\ge 0$ | `threshold = 0` allows any finite `leak >= 0` (ignored on lowering) | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $\pm\infty$ |
| `GraphBuilder.AddNode` (`params[i]`) | Any finite binary64 | Values outside `[min, max]` are accepted and clamped during compilation | **Reject** (`INVALID_ARGUMENT`) on `NaN` or $\pm\infty$ |
| `GraphBuilder.AddChannel` (`weight`) | Finite $[0, 1]$ | Exit group sums in $(1, 1 + n \cdot 2^{-52}]$ project down in Core IR on `Build` | **Reject** (`INVALID_ARGUMENT`) on $< 0$, $> 1$, `NaN`, or $\pm\infty$ (group sum $> 1 + n \cdot 2^{-52}$ fails `Build` with `VALIDATION_FAILED`) |
| `GraphBuilder.AddChannel` (`bandwidth`) *(authored internal)* | $[0, +\infty]$ (not `NaN`) | **`0` and $+\infty$ both lower to unbounded $+\infty$** (contrast `OpenScope.SetBandwidth` below) | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $-\infty$ |
| `Execution.Step` (`dTau`) | Finite $\ge 0$ | `0` = zero-duration step (0 finite-bandwidth capacity; instantaneous work & close still run) | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $\pm\infty$ (after `REENTRANT_CALL` check) |
| `OpenScope.SetBandwidth` (`bandwidth`) *(runtime boundary)* | $[0, +\infty]$ | Default $+\infty$; **`0` seals channel in hold mode** (contrast authored internal `bandwidth` above) | **Clamp** $< 0$, `NaN`, or $-\infty$ to `0` (`OK` + `BANDWIDTH_CLAMPED`) |
| `InScope.Supply` / `OutScope.Consume` (`amount`) | Finite $[0, \text{budget}]$ | Default `0` | **Clamp** $< 0$ or non-finite to `0`, finite $> \text{budget}$ to `budget` (`OK` + `SUPPLIED_CLAMPED` / `CONSUMED_CLAMPED`) |
| `OutScope.AddMatch` (`gain`) | Finite $\ge 0$ | Per-callback sum $> 1$ normalizes all gains in that callback proportionally (`MATCH_GAIN_CLAMPED`) | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $\pm\infty$ |

### 5.3 Scoped Callback Permission Matrix

| Action | `IN` | `OUT(concept)` | `OUT(NONE)` | Out of Scope |
|---|---|---|---|---|
| `OpenScope.SetBandwidth` | Allowed (`inChannelOpen`; default $+\infty$; $0$ = hold) | Allowed (`outChannelOpen`; default $+\infty$; $0$ = hold) | Not called (no `outChannelOpen`) | `INVALID_STATE` |
| `OpenScope.SetOutLocus` | Allowed (`inChannelOpen`) | Allowed (`outChannelOpen`) | Not called (no `outChannelOpen`) | `INVALID_STATE` |
| `OpenScope.Close` | Allowed (`inChannelOpen`; closes `BY_WORLD`) | Allowed (`outChannelOpen`; routes to `REST`, closes `BY_WORLD`) | Not called (no `outChannelOpen`) | `INVALID_STATE` |
| `InScope.Supply` | Allowed (`inChannelStep`; clamped to `[0, budget]`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `INVALID_STATE` |
| `InScope.SetOutLocus` | Allowed (`inChannelStep`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `INVALID_STATE` |
| `InScope.Close` | Allowed (`inChannelStep`; closes `BY_WORLD`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `INVALID_STATE` |
| `OutScope.Consume` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (clamped to `[0, budget]`) | No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token) | `INVALID_STATE` |
| `OutScope.AddMatch` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (finite gain $\ge 0$) | No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token) | `INVALID_STATE` |
| `OutScope.SetOutLocus` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed | No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token) | `INVALID_STATE` |
| `OutScope.Close` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (`outChannelStream`: unseals $q_{\text{after}}$, closes `BY_WORLD`; `outChannelPulse`: no-op returning `OK`) | No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token) | `INVALID_STATE` |
| `LocusSink.Write` | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | `INVALID_STATE` |

### 5.4 Input Clamping and Diagnostics

See [runtime.md](runtime.md#input-clamping-and-diagnostics) (§4) for the clamping rules and diagnostic triggers, and §2.3 for `UNHANDLED_LOCUS` dispatch under `UnhandledLocusPolicy`. At the abstract interface boundary, `OutScope.AddMatch` rejects negative or non-finite gains with `INVALID_ARGUMENT` immediately before appending (see §5.2), so `MATCH_GAIN_CLAMPED` applies only when per-callback positive gains sum to $> 1$.

### 5.5 Non-Reentrancy and Token Isolation

#### Per-Execution Non-Reentrancy Guard

Per-`Execution` non-reentrancy is enforced through the `Context`'s active callback stack:

1. At any nesting depth (including indirect cycles such as `A → B → A`), calling `Step` (for any
   $\Delta\tau$, checked before negative-duration validation) or `Cancel` on an `Execution` already
   on the active callback stack returns `REENTRANT_CALL` without mutating state. Calling `Release`
   on that `Execution` is a no-op.
2. Other Executions not on the active callback stack remain unblocked and can be stepped or
   cancelled freely.
3. Exiting a callback frame restores the previous active callback stack and live scope set while
   advancing scope IDs monotonically.

**Key Properties**

- **Nested Reentrancy and Scope Expiration**: Guarded dispatch across the six token-minting callbacks (`inChannelOpen`, `outChannelOpen`,
  `inChannelStep`, `outChannelPulse`, `outChannelStream`, `mergeLoci`) enforces three
  frame-lifetime rules:

  1. Each frame's scoped token expires immediately on callback exit; read-only `OUT(NONE)`
     deliveries mint no writable token, and `OutScope.Close` inside `outChannelPulse` leaves
     closing state unchanged.
  2. Any saved token used after its callback frame returns `INVALID_STATE` on all eleven
     same-context scoped actions, both immediately after return and inside any later callback
     frame.
  3. Implementations must push and pop the active callback stack on every callback entry and exit
     so the nested reentrancy guard holds across arbitrary callback depth.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_reentrancy](verification.md#proof-iface_reentrancy)

#### Scoped Callback Token Permissions

The four scoped callback tokens (`OpenScope`, `InScope`, `OutScope`, and `LocusSink`) enforce
the 11-action permission matrix in §5.3 across all 11 `Adapter` callbacks (see §3.3):

1. **Role-scoped minting and rejection**: each active callback mints only its designated token and
   rejects actions outside its permitted subset with `INVALID_STATE`. Read-only `OUT(NONE)`
   deliveries (which never invoke `outChannelOpen`) and read-only callbacks (`inChannelClose`,
   `outChannelClose`, `classifyLocus`, `diagnostic`, `cancelResidual`) mint no writable token;
   invoking any scoped action with an absent token returns `INVALID_ARGUMENT`, whereas an expired
   token returns `INVALID_STATE`.
2. **Match-gain domain guard**: `OutScope.AddMatch` accepts finite `gain >= 0` and rejects
   negative or non-finite gains with `INVALID_ARGUMENT`.
3. **Pulse close semantics**: inside `outChannelPulse` for `OUT(concept)`, `OutScope.Close` is a
   no-op returning `OK` (pulses always close as `DEPLETED`), whereas inside `outChannelStream` it
   requests `BY_WORLD` closure and unseals held measure.

**Key Properties**

- **Cross-Context Callback Token Isolation**: Across distinct `Context` instances, passing a live callback token belonging to another
  `Context` returns `INVALID_ARGUMENT` on all eleven scoped operations (`OpenScope`, `InScope`,
  `OutScope`, and `LocusSink`), even if the target `Context` has a live callback frame with the same
  numeric scope ID. Expired tokens always return `INVALID_STATE` regardless of which `Context`
  originally issued them.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_scoped_tokens](verification.md#proof-iface_scoped_tokens)

---

## 6. Abstract Interface Projection Requirements

1. **Faithful Core Semantics and Callback Surface**: Preserve zero-callback `Execution.Create`/`Release`, per-call host world state on `Step`/`Cancel`, and stateless immutable `Adapter` handles exposing the global fallback callbacks, optional `(LocusTag, MeasureId, ConceptId)` specialized handlers, optional `classifyLocus`, configurable `AdapterStrictFlags`, `UnhandledLocusPolicy`, per-locus `mergeLoci`, and `Adapter.ValidateGraph`. Maintain open-time channel handler pinning, monotonic value `ChannelId` correlation (`0` = none), logical dissipation accounting across physical callback projections, per-Execution non-reentrancy, and all 8 status outcomes.
2. **Graph Orthogonality and Locus Isolation**: Keep runtime `Adapter` callbacks independent of subgraph instance IDs, node IDs, internal topology, and downstream exit weights (`FLOW`, `MATCH`, or `REST`; `budget` already excludes the `FLOW` share). Enforce upstream `inLocus` / world-owned `outLocus` isolation ($x_{\text{in}} \perp x_{\text{out}}$), and confine static graph introspection to cold-path `Graph` queries outside callbacks.
3. **Canonical JSON Interchange and Atomic Loading**: Implement `LoadJson` for `ogmr-lexicon/1.0.0` (with pre-compiled `imports`) and recursive `ogmr-graph/1.0.0` (with external `Graph` assets, acyclic inline `subgraphs` up to depth 64, and symmetric `from`/`to` endpoints) as atomic builder replacement: roll back staged content and ID allocator state on any failure while recording semantic validation errors in `lastError` (see §4.2). Implement `DumpJson` as canonical export — lossless for lexicons, and behaviorally lossless for flattened graphs with exact authored weights and node definitions.
4. **Observable Ownership, Borrowing, and Error Boundaries**: Preserve observable ownership and error boundaries across concrete bindings: shared immutable handles (`Context`, `Lexicon`, `Graph`, `Adapter`) stay valid under arbitrary release orders while referenced; scoped callback tokens expire on callback return and cannot be retained; borrowed callback views (`inLocus`, `outLocus`, `locus`, `params`, `entries`) must be copied to outlive the call. Borrowed child graphs (`InstanceInfo.graph`) stay valid while their parent lives and require explicit ownership retention to outlive it; released `Execution` handles must be invalidated rather than dereferenced; and higher-level extensions must lower through validated Core flow graphs without breaking status precedence or callback isolation.

> **Concrete Binary ABI Projection**: See [c-api.md](c-api.md) for the concrete native binary ABI reference covering v1.0 Core.

---

## 7. Formal Verification and Host TCB

Tier 2 interface invariants are proved in Lean 4, and host-runtime boundary obligations are tracked in the verification appendix.

- [Tier 2 Host-Interface TCB Inventory → verification.md#tcb-tier2](verification.md#tcb-tier2)
- [Tier 2 Table Backing → verification.md#backing-interface](verification.md#backing-interface)

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`).*
