# OGMR Abstract Interface Specification (v1.0)

> Tier 2 — Object Model, Modular Authoring, JSON Interchange, and Callback Permissions

This document defines the language-agnostic OGMR interface contract used by host-language bindings and authoring extensions.

See [runtime.md](runtime.md) for runtime semantics, [c-api.md](c-api.md) for the native binary ABI projection, and [verification.md](verification.md) for Lean 4 proofs and host TCB obligations.

## Table of Contents

- [1. Interface Profiles](#1-interface-profiles)
- [2. Object Model and Multi-Execution Isolation](#2-object-model-and-multi-execution-isolation)
- [3. Modular Authoring, JSON Interchange, and Extensions](#3-modular-authoring-json-interchange-and-extensions)
- [4. Status Codes, Callback Permissions, and Input Clamping](#4-status-codes-callback-permissions-and-input-clamping)
- [5. Language Binding Projection Rules](#5-language-binding-projection-rules)
- [6. Formal Verification and Host TCB](#6-formal-verification-and-host-tcb)

---

## 1. Interface Profiles

| Profile | Capabilities | Stability & Verification |
|---|---|---|
| **Core Minimal Interface** | `Context`, `Lexicon` registration and no-arbitrage build, `Graph` compilation, stateless 9-callback `Adapter`, `Execution` lifecycle (`Create`, `Step`, `Cancel`, `Release`, `GetState`), value `ChannelId`, 4 scoped callback tokens (`OpenScope` / `InScope` / `OutScope` / `LocusSink`), and read-only inspection queries. | Required in every v1.0 language binding; stable across 1.x. |
| **Modular Authoring** | Multi-source `Lexicon` import (diamond-idempotent), reusable `Pattern` subgraphs, multi-instance `GraphBuilder` composition, and resettable builders (`Clear`). | Verified in Lean (`OGMR.Interface.Authoring`) to lower into Core IR while preserving graph orthogonality. |
| **JSON Interchange** | Typed JSON interchange (`OGMR.JsonLexicon`, `OGMR.JsonPattern`, `OGMR.JsonGraph`), atomic `LoadJson` on authoring builders, and canonical `DumpJson` export. | Verified in Lean (`OGMR.Interface.JsonCodec`) for lowering soundness and exact round-trip completeness. Lexical parsing and schema validation are audited host TCB. |
| **Future Extensions & Sugar** | Higher-level builders, batch helpers, typed wrappers, and language-idiomatic APIs. | Must prove `extension_lowering_soundness` in Lean before admission into Core. |

---

## 2. Object Model and Multi-Execution Isolation

### 2.1 Object Taxonomy

| Object | Profile | Role, Ownership & Concurrency |
|---|---|---|
| `Context` | Core | Owns allocator policy, step guard thresholds, and global Measure/Concept ID namespaces; thread-safe for shared immutable handle use. |
| `Lexicon` | Core | Immutable arbitrage-free vocabulary with canonical all-pairs conversion routes; supports lock-free concurrent reads. |
| `Pattern` | Authoring | Immutable reusable flow-graph fragment $G = (V, E)$ for modular composition; lock-free concurrent reads. |
| `Graph` | Core | Compiled executable Core IR graph (requires $\ge 1$ automatic `IN` entry); lock-free concurrent reads, retained internally by active Executions. |
| `Adapter` | Core | Stateless immutable callback dispatch handle bound at `Execution.Create`; safe to share concurrently across Executions with per-call world state. |
| `Execution` | Core | Single-owner mutable run instance taking per-call world state on `Step`/`Cancel`; enforces zero-callback `Create`/`Release` and per-Execution non-reentrancy. |
| `OpenScope / InScope / OutScope / LocusSink` | Core | Non-owning stack-frame tokens valid only in their issuing Context during the enclosing `inChannelOpen`/`outChannelOpen`, `inChannelStep`, `outChannelPulse`/`outChannelStream` (absent on read-only `OUT(NONE)`), or `mergeLoci` callback. |
| `Lexicon / Pattern / Graph / Adapter Builders` | Core / Authoring | Single-owner mutable builders left intact across `Build` calls, resettable via `Clear`, with atomic `LoadJson` on authoring builders; require external synchronization. |

### 2.2 Multi-Execution Context and Isolation

#### Multi-Execution Context and Concurrent Isolation

A `Context` hosts concurrent `Execution` instances, each with its own Lexicon, Graph,
stateless immutable `Adapter`, and configuration. Callers supply mutable host World state $W$ on
each `Step` or `Cancel` call, and distinct contexts carry distinct context IDs. Each `Execution`
maintains independent runtime state, a 1-based monotonic `ChannelId` sequence (`0` = none), and
its runtime invariant (`RunInv`). The `Context` tracks the active callback stack and monotonic
callback scope IDs across nested calls.

**Key Properties**

- **Zero-Callback Execution Creation and Release**: `Execution.Create` and `Execution.Release` invoke no `Adapter` callbacks (`inChannelOpen`, `inChannelStep`,
  `inChannelClose`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`, `mergeLoci`, or `onDiagnostic`) and
  leave host World $W$ unchanged. Creation binds a stateless immutable `Adapter` to a fresh execution
  ID while preserving `ContextInv`. Release (including sentinel `0` no-ops) preserves `ContextInv` and
  leaves all other concurrent Executions untouched. Automatic `IN` channels open on the first
  `Execution.Step`; callers that need `CANCELLED` close callbacks must call `Execution.Cancel` before
  `Execution.Release`.
- **Cross-Execution State Isolation and Terminal-State Guards**: Stepping or cancelling an active `Execution` preserves `ContextInv` and every `Execution`'s
  `RunInv` while leaving other concurrent Executions untouched. `Cancel` transitions
  `Execution.GetState` to `CANCELLED`. For non-zero IDs, reentering an active callback returns
  `REENTRANT_CALL` before a negative `Step` duration returns `INVALID_ARGUMENT`. Calling `Step` or
  `Cancel` on a terminal `Execution` returns `INVALID_STATE`.
- **Execution.GetState Semantics**: `Execution.GetState` returns `FINISHED` for sentinel `0` and for any absent or released
  `Execution`. For a live `Execution`, it returns its current lifecycle state (`ACTIVE`, `FINISHED`,
  or `CANCELLED`).
- **Control-Call Guard Precedence**: Sentinel `0` returns `INVALID_ARGUMENT`. For non-zero IDs, `Step` and `Cancel` evaluate
  guards in order: `REENTRANT_CALL` for active-callback reentry, `INVALID_ARGUMENT` for a negative
  `Step` duration, and `INVALID_STATE` for an absent or released `Execution`. By contrast, unknown
  non-zero asset IDs in builder lookups return `NOT_FOUND`.

> **Formal Proof**: [`OGMR.ApiContract.MultiRunContext` + 4 properties → verification.md#proof-iface_multirun](verification.md#proof-iface_multirun)

---

## 3. Modular Authoring, JSON Interchange, and Extensions

### Lexicon Import and Build Soundness

`LexiconBuilder` composes independent Lexicons from the same `Context` via `Import` and
compiles them into immutable Lexicons via `Build`:

1. Importing a Lexicon from another `Context` returns `INVALID_ARGUMENT`.
2. If distinct Context IDs share a UTF-8 name in the Measure or Concept namespace, `Import` fails
   atomically with `ALREADY_EXISTS` and leaves the builder unchanged.
3. Re-importing the same source Lexicon (including across diamond dependencies) is idempotent.
4. `Build` sorts sparse Context measure IDs in ascending order into dense indices so lexicographic
   tie-breaking matches original Context measure ID order. It preserves each concept's
   `allowedMeasures` whitelist and named `ParamRange` bounds, checks every conversion edge domain,
   and establishes a global no-arbitrage valuation (Tier 0 §1).
5. Permuting measure, concept, or conversion declaration order produces the same compiled symbol
   indices and canonical conversion routing table (rates, retentions, hop counts, and edge
   sequences).

**Key Properties**

- **Builder Status Precedence and Validation**: `LexiconBuilder`, `PatternBuilder`, and `GraphBuilder` enforce uniform error precedence and
  delegate static checks to Tier 0–1 validators:

  1. Sentinel `0` IDs, duplicate measure whitelists, invalid `ParamRange` bounds, duplicate or empty
     parameter names, and out-of-domain scalars return `INVALID_ARGUMENT` before existence or bounds
     lookups return `NOT_FOUND`.
  2. Concept measure resolution follows `allowedMeasures`: an empty whitelist requires an explicit
     measure, a single-element whitelist `[m]` allows omitting the measure (auto-inheriting `m`) or
     passing `m`, and whitelists of size $\ge 2$ require an explicit listed member.
  3. Node threshold and leak checks delegate to Tier 1 node validation (accepting $\Theta = 0$ with
     any $\gamma \ge 0$), channel exit checks delegate to Tier 1 exit-kind validation, and surface
     internal-channel bandwidth rejects negative values while lowering `0` to $+\infty$ so staged
     edges and wires satisfy Core IR `validInternalBandwidth`.
  4. `GraphBuilder.AddInstance` rejects patterns from other Contexts with `INVALID_ARGUMENT`, and
     `GraphBuilder.Build` produces a `CoreGraph` satisfying `CoreGraphValid` and
     `CoreGraphWellTyped`.
- **Builder Clear Semantics**: Calling `Clear` on an authoring builder idempotently removes its staged elements while keeping
  its owning `Context` or target `Lexicon` binding:

  1. `LexiconBuilder.Clear` empties staged measures, concepts, and conversions while preserving the
     owning `Context` and builder well-formedness. Context-global measure and concept ID counters do
     not reset and never recycle IDs.
  2. `PatternBuilder.Clear` empties staged nodes and channels while keeping the bound `Lexicon`,
     restarting local 1-based node IDs from `1`.
  3. `GraphBuilder.Clear` empties staged instances and inter-instance channels while keeping the
     owning `Context` and target `Lexicon`, restarting local 1-based instance IDs from `1`.

> **Formal Proof**: [`OGMR.lexiconBuilder_import_and_build_sound` + 2 properties → verification.md#proof-iface_lexicon_builder](verification.md#proof-iface_lexicon_builder)

### Modular Pattern Composition and Permutation Invariance

`PatternBuilder` and multi-instance `GraphBuilder` compositions lower to unified Core IR while
preserving graph semantics and Adapter graph orthogonality:

1. `PatternBuilder.Build` produces a validated non-empty reusable `Pattern`.
   `PatternBuilder.BuildGraph` compiles a standalone executable `Graph`, requiring at least one
   automatic `IN` entry and producing a valid, well-typed `CoreGraph`.
2. In a multi-instance `GraphBuilder` composition, a flattened node becomes an automatic `IN`
   entry if and only if it is a zero-in-degree conceptless node in its source `Pattern` and
   receives no incoming inter-instance `GraphChannel`.
3. When a composed `GraphBuilder` topology flattens to a validated `FlowGraph`, it compiles to the
   same `CoreGraph` and produces identical `(world, run)` trajectories across all Worlds, Adapters,
   configurations, and step schedules.
4. Swapping the first two instances and remapping their `GraphChannel` endpoints yields an
   isomorphic `FlowGraph` (`FlowGraphIso`), preserving canonical automatic `IN` opening order when
   entry signatures are distinct.

**Key Properties**

- **Pattern and Standalone Graph Builder Soundness**: `PatternBuilder.Build` validates and compiles a non-empty reusable `Pattern` fragment.
  Standalone `PatternBuilder.BuildGraph` compilation requires at least one automatic `IN` entry and
  produces a valid, well-typed `CoreGraph` (`CoreGraphValid` and `CoreGraphWellTyped`).

> **Formal Proof**: [`OGMR.authoring_builder_and_composition_sound` + 1 property → verification.md#proof-iface_composition](verification.md#proof-iface_composition)

### Extension Lowering Soundness

Any higher-level authoring abstraction, domain sugar, or data loader built on
`compileExtension` satisfies three soundness properties:

1. Compilation succeeds if and only if the extension lowers to a `FlowGraph` that passes static
   graph validation, yielding its lowered `CoreGraph`.
2. Every compiled `CoreGraph` satisfies `CoreGraphValid` and `CoreGraphWellTyped`, and every
   execution schedule preserves `RunInv`, `ChannelIdInv`, and the global `LedgerLyapunov` bound.
3. Any two extensions that lower to the same `FlowGraph` compile to the same `CoreGraph` and
   produce identical `(world, run)` trajectories under every execution schedule.

> **Formal Proof**: [`OGMR.extension_lowering_soundness` → verification.md#proof-iface_extension](verification.md#proof-iface_extension)

### Typed JSON Interchange Codec and Exact Round-Trip

The typed JSON interchange model (`JsonLexicon`, `JsonPattern`, `JsonGraph`) defines
deterministic lowering to Core representations, atomic builder replacement, and canonical export:

1. Lexical JSON parsing and schema validation run before typed AST lowering, returning either a
   typed AST or a structured `JsonErrorCode` diagnostic.
2. Lowering (`lowerJsonLexicon`, `lowerJsonPattern`, `lowerJsonPatternGraph`, and `lowerJsonGraph`)
   resolves symbolic references across external and inline patterns, named instances, and
   inter-instance channels. It inherits unique bound measures when `measure` is omitted, decodes
   positional or named parameters, maps omitted, `null`, or `0` bandwidth to $+\infty$ (rejecting
   negative bandwidth with `valueOutOfRange`), and delegates static
   validation to Tier 0–1 Core validators.
3. Builder `LoadJson` operations replace staged state only when semantic validation succeeds; any
   error leaves prior builder state unchanged.
4. Canonical exporters (`exportJsonLexicon` and `exportJsonPattern`) emit measures, conversion
   edges, concept whitelists, named parameter ranges, 1-based node order, and channels so every
   compiled Lexicon and validated Pattern achieves an exact round-trip.

**Key Properties**

- **Pattern JSON to CoreGraph Soundness**: Whenever `lowerJsonPatternGraph` succeeds, the resulting `CoreGraph` satisfies
  `CoreGraphValid` and `CoreGraphWellTyped`, preserving all Tier 0–1 static invariants.
- **Lexicon JSON Exact Round-Trip**: Exporting any `CompiledLexicon` via `exportJsonLexicon` and lowering it back via
  `lowerJsonLexicon` succeeds as an exact round-trip. Measure and concept counts, names,
  `allowedMeasures` whitelists, named `ParamRange` intervals, conversion edges, and compiled
  canonical conversion routes are preserved.
- **Pattern JSON Exact Round-Trip**: Exporting any validated `Pattern` via `exportJsonPattern` and lowering it back via
  `lowerJsonPattern` succeeds as an exact round-trip, preserving the vertex count, 1-based node
  order and definitions, and channel list.
- **Graph JSON Lowering Soundness**: Whenever `lowerJsonGraph` succeeds, the flattened `CoreGraph` satisfies `CoreGraphValid` and
  `CoreGraphWellTyped`. Modular JSON composition across external and inline patterns, named
  instances, and inter-instance channels preserves all Tier 0–1 static invariants.
- **Atomic Builder LoadJson Replacement**: Builder `LoadJson` operations replace staged state atomically and roll back on failure:

  1. The staging combinator (`atomicLoadStage`) commits the candidate state only on success and
     leaves the prior state unchanged on any error.
  2. `LexiconBuilder.LoadJson` preserves the owning `Context` and builder well-formedness, advances
     monotonic Context ID counters, and stages a compilable lexicon on success; on error, both the
     ID allocator and builder remain unchanged.
  3. `PatternBuilder.LoadJson` preserves the bound `Lexicon` and stages a validated `FlowGraph` on
     success; on error, the builder remains unchanged.
  4. `GraphBuilder.LoadJson` preserves the owning `Context` and target `Lexicon` and stages a
     composition that compiles to a valid, well-typed `CoreGraph` on success; on error, the builder
     remains unchanged.

> **Formal Proof**: [`OGMR.JsonLexicon` + 5 properties → verification.md#proof-iface_json_codec](verification.md#proof-iface_json_codec)

---

## 4. Status Codes, Callback Permissions, and Input Clamping

### 4.1 Status Codes

| Status | Semantics |
|---|---|
| `OK` | Operation succeeded. |
| `INVALID_ARGUMENT` | Missing required input, empty name, out-of-domain or non-finite scalar, $B < 0$ (note: $B = 0$ defaults to $+\infty$), negative or non-finite $\Delta\tau$, cross-Context asset or live foreign callback token, or sentinel-zero ID. |
| `INVALID_STATE` | Expired callback token (regardless of former Context), terminal `Execution` (`FINISHED`/`CANCELLED`), or disallowed action for the active channel role. |
| `VALIDATION_FAILED` | Lexicon arbitrage cycle, sub-Markovian weight sum $> 1$, unreachable measure conversion, non-contractive zero-latency cycle, missing automatic `IN` entry, or invalid JSON payload. |
| `ALREADY_EXISTS` | Duplicate symbol name within a Lexicon namespace, or distinct-ID name collision during atomic `Import`. |
| `REENTRANT_CALL` | Control call (`Step` or `Cancel`) targeting an `Execution` inside an active Adapter callback, or same-thread allocator callback reentry into a mutable builder. |
| `NOT_FOUND` | Unknown non-zero Measure, Concept, Node, or Instance ID, or absent symbol in a read-only inspection query. |
| `OUT_OF_MEMORY` | Underlying memory allocator failed to satisfy an allocation request. |

### 4.2 Scoped Callback Permissions

| Action | `IN` | `OUT(concept)` | `OUT(NONE)` | Out of Scope |
|---|---|---|---|---|
| `OpenScope.SetBandwidth` | Allowed (`inChannelOpen`; default $+\infty$; $0$ = hold) | Allowed (`outChannelOpen`; default $+\infty$; $0$ = hold) | Not called (no `outChannelOpen`) | `INVALID_STATE` |
| `OpenScope.SetOutLocus` | Allowed (`inChannelOpen`) | Allowed (`outChannelOpen`) | Not called (no `outChannelOpen`) | `INVALID_STATE` |
| `OpenScope.Close` | Allowed (`inChannelOpen`; closes `BY_WORLD`) | Allowed (`outChannelOpen`; routes to `REST`, closes `BY_WORLD`) | Not called (no `outChannelOpen`) | `INVALID_STATE` |
| `InScope.Supply` | Allowed (`inChannelStep`; clamped to `[0, budget]`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `INVALID_STATE` |
| `InScope.SetOutLocus` | Allowed (`inChannelStep`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `INVALID_STATE` |
| `InScope.Close` | Allowed (`inChannelStep`; closes `BY_WORLD`) | Not applicable (`inChannelStep` only) | Not applicable (`inChannelStep` only) | `INVALID_STATE` |
| `OutScope.Consume` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (clamped to `[0, budget]`) | Read-only (no context minted) | `INVALID_STATE` |
| `OutScope.AddMatch` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (finite gain $\ge 0$) | Read-only (no context minted) | `INVALID_STATE` |
| `OutScope.SetOutLocus` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed | Read-only (no context minted) | `INVALID_STATE` |
| `OutScope.Close` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (`outChannelStream`: unseals $q_{\text{after}}$, closes `BY_WORLD`; `outChannelPulse`: no-op returning `OK`) | Read-only (no context minted) | `INVALID_STATE` |
| `LocusSink.Write` | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | `INVALID_STATE` |

### 4.3 Input Clamping and Diagnostics

| Input Source | Out-of-Range / Invalid Input | Mandatory Core Action | Diagnostic Event |
|---|---|---|---|
| `IN` `inChannelOpen` or `OUT(concept)` `outChannelOpen` bandwidth $B_{\text{eff}}$ | `NaN`, $-\infty$, or $< 0$ | Clamped to $0$ (sealed hold); $+\infty$ and default remain unbounded | `BANDWIDTH_CLAMPED` |
| `IN` `inChannelStep` supplied amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite or $< 0 \to 0$; $> \text{budget} \to \text{budget}$ ($0$ when $\Delta\tau = 0$) | `SUPPLIED_CLAMPED` |
| `OUT(concept)` `outChannelPulse` / `outChannelStream` consumed amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite or $< 0 \to 0$; $> \text{budget} \to \text{budget}$ | `CONSUMED_CLAMPED` |
| Cumulative per-step `AddMatch` gains | $\sum g_k > 1$ within a step | Proportionally normalized to sum to $1$, preserving pairwise ratios | `MATCH_GAIN_CLAMPED` |
| Synchronous cascade and wave activations | Reaches `maxActivationsPerStep` with wave work remaining | Remaining ready tokens and LIF nodes preserved for the next step | `ACTIVATION_LIMIT_HIT` |

### 4.4 Non-Reentrancy and Token Isolation

#### Per-Execution Non-Reentrancy Guard

Per-`Execution` non-reentrancy is enforced through the `Context`'s active callback stack:

1. At any callback nesting depth (including `A → B → A`), calling `Step` (for any $\Delta\tau$,
   checked before negative-duration validation) or `Cancel` on an `Execution` currently on the
   active callback stack returns `REENTRANT_CALL` without modifying state. Calling `Release` on
   that `Execution` is a no-op.
2. Distinct Executions not on the active callback stack remain unblocked and can be stepped or
   cancelled independently.
3. Exiting a callback frame restores the prior active callback stack and active scope set while
   keeping monotonic scope ID advancement across nested frames.

**Key Properties**

- **Nested Reentrancy and Scope Expiration**: Guarded dispatch for `inChannelOpen`, `outChannelOpen`, `inChannelStep`, `outChannelPulse`, `outChannelStream`, and `mergeLoci`
  preserves `ContextInv` and enforces three frame-lifecycle rules:

  1. Exiting a callback frame restores the active callback stack and active scope set, preserves
     `contextId`, advances the monotonic scope ID counter across nested calls, omits writable tokens
     on `OUT(NONE)` (`conceptId = none`), leaves `shouldClose = false` on `outChannelPulse`, and marks
     returned tokens inactive.
  2. Any outer or nested `OpenScope`, `InScope`, `OutScope`, or `LocusSink` token retained after its
     frame exits returns `INVALID_STATE` on all eleven same-context scoped actions, both immediately
     after return and inside later callback frames at arbitrary nesting depth.
  3. During nested callbacks (`A → B → A`), `Step` and `Cancel` are blocked on both `A` and `B` while
     any distinct `Execution` `C` remains unblocked. Installing and popping the active callback stack
     at runtime is an audited host obligation.

> **Formal Proof**: [`OGMR.ApiContract.api_perRun_nonReentrancy_guard` + 1 property → verification.md#proof-iface_reentrancy](verification.md#proof-iface_reentrancy)

#### Scoped Callback Token Permissions

The four scoped callback tokens (`OpenScope`, `InScope`, `OutScope`, and `LocusSink`) enforce
the full eleven-action callback permission matrix across all nine `Adapter` callbacks:

1. Inactive tokens (`active = false`) and absent tokens (`none`) reject all eleven actions with
   `INVALID_STATE`.
2. Read-only `OUT(NONE)` deliveries (`conceptId = none` on `outChannelPulse` and `outChannelStream`; `outChannelOpen`
   is never invoked for `OUT(NONE)` and likewise mints no handle) and read-only callbacks
   (`inChannelClose`, `outChannelClose`, `onDiagnostic`) mint no writable handle (`none`) and reject all eleven
   actions with `INVALID_STATE`.
3. Inside `inChannelOpen` and `outChannelOpen` (`conceptId ≠ none`), `OpenScope` permits `SetBandwidth`,
   `SetOutLocus`, and `Close`, while all eight non-open actions return `INVALID_STATE`.
4. Inside `inChannelStep`, `InScope` permits `Supply`, `SetOutLocus`, and `Close`, while all eight
   non-input actions return `INVALID_STATE`.
5. Inside `outChannelPulse` (`conceptId ≠ none`), `OutScope` permits `Consume`, `SetOutLocus`, and
   `AddMatch` (for `gain ≥ 0`; `gain < 0` returns `INVALID_ARGUMENT`), treats `Close` as a pure
   no-op returning `OK` without changing closing state (pulses always close with `DEPLETED`), and
   rejects all seven non-output actions with `INVALID_STATE`.
6. Inside `outChannelStream` (`conceptId ≠ none`), `OutScope` permits `Consume`, `SetOutLocus`,
   `AddMatch` (for `gain ≥ 0`; `gain < 0` returns `INVALID_ARGUMENT`), and `Close` (setting
   `shouldClose = true` to close `BY_WORLD`), while rejecting all seven non-output actions with
   `INVALID_STATE`.
7. Inside `mergeLoci`, `LocusSink` permits `Write` and rejects all ten other actions with
   `INVALID_STATE`.

**Key Properties**

- **Cross-Context Callback Token Isolation**: Across contexts with distinct context IDs, all eleven scoped operations across `OpenScope`,
  `InScope`, `OutScope`, and `LocusSink` reject live foreign tokens (`active = true`,
  `tok.contextId ≠ ctx.contextId`) with `INVALID_ARGUMENT`, leaving any live frame in the target
  context with a matching local scope ID unchanged. Genuinely expired tokens (`active = false`)
  return `INVALID_STATE` across all eleven operations regardless of their former context.

> **Formal Proof**: [`OGMR.ApiContract.scoped_callback_firewall_exact` + 1 property → verification.md#proof-iface_scoped_tokens](verification.md#proof-iface_scoped_tokens)

---

## 5. Language Binding Projection Rules

Host-language bindings projecting Tier 2 must satisfy four structural rules:

1. **Faithful Core Projection**: Preserve zero-callback `Execution.Create`/`Release`, stateless `Adapter` handles with per-call world state, monotonic value `ChannelId` correlation (`0` = none), per-Execution non-reentrancy, and all 8 status outcomes.
2. **Strict Graph Orthogonality**: Keep Adapter callbacks independent of `Pattern` instance IDs, node IDs, and internal graph topology, and isolate upstream `inLocus` from world-owned `outLocus` ($x_{\text{in}} \perp x_{\text{out}}$).
3. **Exact Canonical JSON Interchange & Atomic Load**: Implement `LoadJson` as atomic replacement on staging builders and `DumpJson` as exact canonical export preserving `OGMR.JsonLexicon` and `OGMR.JsonPattern` round-trip completeness. Syntax or schema failures must leave builder state untouched.
4. **Prove Before Extending**: Any new authoring builder, domain sugar, or loader MUST prove lowering soundness via `extension_lowering_soundness` in `formal/OGMR/Interface/` before public exposure.

> **Native Binding**: See [c-api.md](c-api.md) for the native binary ABI projection covering v1.0.0 Core.

---

## 6. Formal Verification and Host TCB

Tier 2 interface invariants are proved in Lean 4; `13` host-runtime boundary obligations (allocator failure, thread safety, callback stack frames, and JSON lexical/schema checks) are tracked as audited TCB.

- [Tier 2 Host-Interface TCB Inventory → verification.md#tcb-tier2](verification.md#tcb-tier2)
- [Tier 2 Table Backing → verification.md#backing-interface](verification.md#backing-interface)

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`; axioms: `propext`, `Classical.choice`, `Quot.sound`).*
