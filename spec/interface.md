# OGMR Abstract Interface Specification (v1.0)

> Tier 2 — Language-Agnostic Object Model, Modular Authoring, JSON Interchange, and Callback Permissions

This document defines OGMR's language-agnostic abstract interface: object lifetimes, modular graph composition, canonical JSON interchange, status precedence, and scoped callback permissions.

See [runtime.md](runtime.md) for stepping semantics, [c-api.md](c-api.md) for the concrete native binary ABI projection, and [verification.md](verification.md) for Lean 4 theorem signatures and host TCB obligations.

## Table of Contents

- [1. Object Relationships and Execution Flow](#1-object-relationships-and-execution-flow)
- [2. Object Model, Ownership, and Lifetimes](#2-object-model-ownership-and-lifetimes)
- [3. Authoring, Nested Composition, and JSON Interchange](#3-authoring-nested-composition-and-json-interchange)
- [4. Status Codes, Callback Permissions, and Safety](#4-status-codes-callback-permissions-and-safety)
- [5. Abstract Interface Projection Requirements](#5-abstract-interface-projection-requirements)
- [6. Formal Verification and Host TCB](#6-formal-verification-and-host-tcb)

---

## 1. Object Relationships and Execution Flow

OGMR partitions compiled rules, stateless callback dispatch, live execution state, and host world data into four layers:

- **Immutable compiled assets** (`Lexicon`, `Graph`): validated once and shared lock-free across threads and executions.
- **Stateless callback table** (`Adapter`): a reusable 10-callback dispatch interface (5 required, 5 optional) with no embedded world state.
- **Single-owner live run** (`Execution`): holds one run's mutable buffers, accumulators, and monotonic `ChannelId`s.
- **Per-call host state** (`world`): passed directly into `Step(dTau, world)` and `Cancel(world)` on every call — never stored inside `Adapter` or `Execution`.

```text
Context (allocator policy, guard limits, global Measure/Concept IDs)
  ├── LexiconBuilder  ──Build()──▶  Lexicon  (shared, immutable, lock-free reads)
  ├── GraphBuilder    ──Build()──▶  Graph    (shared, immutable; reusable asset / Core IR when executable)
  ├── AdapterBuilder  ──Build()──▶  Adapter  (shared, immutable, stateless 10 callbacks)
  │
  └── Execution.Create(Graph, Adapter)  [0 callbacks; requires entryCount >= 1]
        │
        ├── Step(dTau, world)  ──▶  Adapter callbacks + stack-frame tokens:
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

// 4. Build a stateless Adapter (all 5 required callbacks registered; 5 optional omitted)
adpB = AdapterBuilder.Create(ctx)
adpB.OnInStep(|world, chId, budget, inScope| { inScope.Supply(min(10.0, budget)); inScope.Close() })
adpB.OnOutOpen(|world, chId, flowKind, openScope| { /* optional B_eff / outLocus / Close */ })
adpB.OnOutPulse(|world, chId, concept, budget, outScope| { if outScope != none: outScope.Consume(budget) })
adpB.OnOutStream(|world, chId, concept, budget, outScope| { if outScope != none: outScope.Consume(budget) })
adpB.OnOutClose(|world, chId, reason| { /* revert reversible host effects */ })
adapter = adpB.Build()                                           // check status == OK

// 5. Create an Execution (0 callbacks), step with live world, and release
exec = Execution.Create(graph, adapter, initLocus)               // check status == OK
while exec.GetState() == ACTIVE:
    status = exec.Step(dTau = 0.016, world = myWorld)            // automatic IN opens on first Step
    if status != OK: break                                       // stop on error (e.g., OUT_OF_MEMORY)
// For early abort with close/residual hooks, call exec.Cancel(world = myWorld) before Release
exec.Release()                                                   // 0 callbacks; release order is arbitrary
```

### 1.1 Interface Profiles

| Profile | Capabilities | Stability & Verification |
|---|---|---|
| **Core Minimal Interface** | `Context`, `Lexicon`, `Graph`, stateless 10-callback `Adapter` (5 required, 5 optional), `Execution` lifecycle (`Create`/`Step`/`Cancel`/`Release`/`GetState`), value `ChannelId`, 4 scoped callback tokens, and read-only queries. | Conformance classification (not a theorem-backed table entry; object and callback proofs are tracked in §§2–4): required for Core v1.0 conformance and stable across 1.x. |
| **Modular Authoring** | Multi-source `Lexicon` import (diamond-idempotent), unified `GraphBuilder` (`AddNode`/`AddInstance`/`GetInstanceNode`/`AddChannel`), acyclic subgraph instance DAGs, cold-path provenance queries, 1-ULP downward weight projection, `GetLastError`, and `Clear`. | Conformance classification (not a theorem-backed table entry; authoring proofs are tracked in §3): required for Core v1.0 conformance; lowers into Core IR while preserving runtime callback orthogonality. |
| **JSON Interchange** | `ogmr-lexicon/1.0.0` and recursive `ogmr-graph/1.0.0` (inline `subgraphs` up to depth 64, symmetric `from`/`to` endpoints, optional `id`/`lexicon` metadata), atomic `LoadJson`, and canonical `DumpJson` (lossless for lexicons, and lossless on graphs with respect to flattened topology, authored weights, node definitions, and executable behavior, omitting optional metadata and instance DAG provenance). | Conformance classification (not a theorem-backed table entry; codec proofs and host TCB are tracked in §3 & §6): required for Core v1.0 conformance; lexical parsing and JSON Schema validation sit at the host interchange boundary. |
| **Future Extensions & Sugar** | Higher-level builders, batch helpers, typed wrappers, and domain-specific loaders. | Conformance classification (not a theorem-backed table entry; lowering soundness is tracked in §3): optional outside Core conformance; must lower through validated Core flow graphs without breaking runtime invariants or callback orthogonality. |

---

## 2. Object Model, Ownership, and Lifetimes

### 2.1 Three Ownership Classes

Every OGMR object falls into one of three observable ownership classes:

- **Shared Immutable Assets** (`Context`, `Lexicon`, `Graph`, `Adapter`): support lock-free concurrent reads and stay alive as long as any dependent object references them. **Release order is arbitrary** — releasing a `Lexicon`, child `Graph`, or `Adapter` while an `Execution` or parent `Graph` remains alive is valid. Because nested child `Graph` instances form an acyclic DAG, ownership cycles cannot occur.
- **Single-Owner Mutable Objects** (`LexiconBuilder`, `GraphBuilder`, `AdapterBuilder`, `Execution`): require external synchronization across threads. Builders stay intact across `Build` calls and reset via `Clear` without recycling context-global Measure/Concept IDs. `Execution.Create` and `Execution.Release` invoke **zero Adapter callbacks** (automatic `IN` channels open on the first `Step`), so call `Cancel(world)` before `Release` whenever close notifications or residual drains are needed. Concrete bindings must invalidate released handles rather than dereferencing destroyed objects.
- **Non-Owning Borrowed Views and Stack-Frame Tokens**: scoped callback tokens (`OpenScope`, `InScope`, `OutScope`, `LocusSink`) and callback payload views (`inLocus`, `outLocus`, `params`) expire when their enclosing callback frame returns; copy any payload data that must outlive the callback. Calling a scoped action with an absent token returns `INVALID_ARGUMENT`, while calling with an expired token returns `INVALID_STATE`. Likewise, `InstanceInfo.graph` returns a borrowed child `Graph` view valid only while the parent `Graph` remains alive; retain independent ownership before storing it beyond the parent's lifetime.

### 2.2 Object Taxonomy

| Object | Profile | Role, Ownership & Concurrency |
|---|---|---|
| `Context` | Core | Root shared handle owning memory allocation policy, step guard thresholds, and global Measure/Concept ID namespaces. Safe for concurrent shared use; remains valid as long as any dependent object holds a reference, and release order is arbitrary. |
| `Lexicon` | Core | Immutable arbitrage-free vocabulary with precomputed optimal conversion routes. Lock-free concurrent reads; remains valid while any dependent builder, `Graph`, or `Execution` holds a reference, with arbitrary release order. |
| `Graph` | Core / Authoring | Immutable compiled `Graph` asset retaining authored topology, acyclic child instance dependency DAG, bidirectional provenance, and executable Core IR (compiled when `entryCount >= 1`). Reusable via `AddInstance` for any `entryCount >= 0`, executable when `entryCount >= 1`, lock-free concurrent reads, arbitrary release order. Borrowed child graphs from `InstanceInfo.graph` remain valid while the parent `Graph` is alive; retain independent ownership before storing beyond the parent's lifetime. |
| `Adapter` | Core | Stateless immutable 10-callback dispatch table bound at `Execution.Create`: 5 required callbacks (`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`) and 5 optional callbacks (`inChannelOpen`, `inChannelClose`, `mergeLoci`, `diagnostic`, `cancelResidual`). Building an `Adapter` missing a required callback returns `VALIDATION_FAILED`. Safe to share across worlds and concurrent Executions with arbitrary release order. |
| `Execution` | Core | Single-owner mutable run created from an executable `Graph` (`entryCount >= 1`; 0-entry `Graph` assets return `VALIDATION_FAILED`). Receives live world state per `Step`/`Cancel`; zero-callback `Create`/`Release`; per-instance non-reentrant. In the abstract multi-run model, `GetState` returns `FINISHED` for sentinel `0` or absent/released IDs; concrete bindings must invalidate released native handles rather than dereferencing destroyed objects. |
| `OpenScope / InScope / OutScope / LocusSink` | Core | Non-owning stack-frame tokens valid only in their issuing `Context` during the active open, input-step, output-step (`OUT(NONE)` mints no writable token), or `mergeLoci` callback. Calling a scoped action with an absent token returns `INVALID_ARGUMENT`, while calling with an expired token returns `INVALID_STATE`. |
| `LexiconBuilder / GraphBuilder / AdapterBuilder` | Core / Authoring | Single-owner mutable builders paired 1:1 with `Lexicon`, `Graph`, and `Adapter`. Stay intact across `Build`, reset via `Clear`, and require external synchronization. Authoring builders (`LexiconBuilder`, `GraphBuilder`) also support atomic `LoadJson` replacement (preserving prior staged authored content, and ID allocator state on `LexiconBuilder`, on failure) and read-only `GetLastError` (preserved by read-only queries such as `GetLastError`/`GetInstanceNode`; reset on entry by accepted mutable operations and populated on validation failure). |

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

A `Context` can host multiple concurrent `Execution` instances at once, each with its own
`Lexicon`, `Graph`, stateless immutable `Adapter`, and step configuration. Callers pass live host
world state on every `Step` and `Cancel` call rather than storing world state inside the `Adapter`
or `Execution`. Each `Execution` tracks independent runtime state and its own 1-based monotonic
`ChannelId` sequence (`0` = none), while the `Context` tracks the active callback stack and
monotonic callback scope IDs across nested calls.

**Key Properties**

- **Zero-Callback Execution Creation and Release**: `Execution.Create` and `Execution.Release` invoke zero `Adapter` callbacks — neither the
  five required callbacks (`inChannelStep`, `outChannelOpen`, `outChannelPulse`,
  `outChannelStream`, `outChannelClose`) nor the five optional callbacks (`inChannelOpen`,
  `inChannelClose`, `mergeLoci`, `diagnostic`, `cancelResidual`) — and never modify host world
  state. Creation binds a validated stateless `Adapter` (building an `Adapter` without all five
  required callbacks returns `VALIDATION_FAILED`) to a fresh execution ID; release (including
  sentinel `0` no-ops) leaves all other concurrent Executions untouched. Automatic `IN` channels
  open on the first `Execution.Step`; if your host needs `CANCELLED` close callbacks or residual
  drains, call `Execution.Cancel` before `Execution.Release`.
- **Cross-Execution State Isolation and Terminal-State Guards**: Stepping or cancelling an active `Execution` preserves all runtime conservation and structural
  invariants across the `Context` while leaving every other concurrent `Execution` untouched.
  `Cancel` transitions `Execution.GetState` to `CANCELLED`. For non-zero IDs, reentering an active
  callback returns `REENTRANT_CALL` before a negative `Step` duration returns `INVALID_ARGUMENT`.
  Calling `Step` or `Cancel` on a terminal `Execution` (`FINISHED` or `CANCELLED`) returns
  `INVALID_STATE`.
- **Execution.GetState Semantics**: In the abstract multi-run model, `Execution.GetState` returns `FINISHED` for sentinel `0` or
  for any absent or released execution ID, and returns the current lifecycle state (`ACTIVE`,
  `FINISHED`, or `CANCELLED`) for a live `Execution`. Concrete bindings must invalidate released
  native handles rather than dereferencing destroyed objects.
- **Zero-Entry Graph Execution Guard**: `Execution.Create` requires an executable `Graph` with at least one automatic `IN` entry
  (`entryCount >= 1`). Passing a reusable 0-entry `Graph` fails immediately with `VALIDATION_FAILED`
  without invoking any `Adapter` callbacks or modifying `Context` state. For any `Graph` produced by
  `GraphBuilder.Build`, zero-entry rejection holds if and only if `entryCount == 0`.
- **Control-Call Guard Precedence**: Sentinel `0` returns `INVALID_ARGUMENT`. For non-zero execution IDs, `Step` and `Cancel`
  check guards in order: `REENTRANT_CALL` for active-callback reentry, `INVALID_ARGUMENT` for a
  negative `Step` duration, and `INVALID_STATE` for an absent, released, or terminal `Execution`.
  By contrast, unknown non-zero domain IDs in builder and inspection lookups return `NOT_FOUND`
  (while out-of-range positional indices return `INVALID_ARGUMENT`).

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_multirun](verification.md#proof-iface_multirun)

---

## 3. Authoring, Nested Composition, and JSON Interchange

OGMR supports three authoring workflows producing validated immutable assets (with executable graphs compiling to Core IR):

- **Lexicons**: measures and concepts live in separate UTF-8 namespaces, conversions compile to canonical optimal routes under global no-arbitrage, and multi-source `Import` is atomic and diamond-idempotent.
- **Unified `GraphBuilder` and `Graph`**: add direct nodes and channels without `Instance` boilerplate, or combine `AddInstance` + `GetInstanceNode` to nest reusable subgraphs to arbitrary depth. Non-empty 0-entry graphs build as reusable fragments, while `Execution.Create` requires `entryCount >= 1`. Cold-path provenance queries (`GetInstanceCount`/`GetInstanceAt`/`GetInstanceInfo`, `NodeInfo.(instanceId, sourceNodeId)`, `ChannelInfo.instanceId`) support editors and debuggers while remaining isolated from runtime callbacks.
- **JSON Interchange**: `ogmr-lexicon/1.0.0` and unified recursive `ogmr-graph/1.0.0` provide atomic `LoadJson` replacement on builders and canonical `DumpJson` export (lossless for lexicons, and lossless on graphs with respect to flattened topology, authored weights, node definitions, and executable behavior, omitting optional metadata and instance DAG provenance).

### 3.1 Example: Nested Graph JSON (`ogmr-graph/1.0.0`)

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

`GraphBuilder.LoadJson` validates and stages this hierarchy atomically (retaining instance provenance for cold-path inspection). `Graph.DumpJson` exports the canonical flat form — lossless with respect to flattened topology, authored weights, node definitions, `entryCount`, and executable behavior, while omitting optional `lexicon`/`id` metadata, `subgraphs`, `instances`, and child instance DAG provenance.

### 3.2 Authoring, Composition, and Interchange Contracts

#### Lexicon Import and Build Soundness

`LexiconBuilder` merges independent Lexicons from the same `Context` via `Import` and
compiles them into an immutable `Lexicon` via `Build`:

1. Importing a `Lexicon` from another `Context` returns `INVALID_ARGUMENT`.
2. If two distinct Context IDs share the same UTF-8 name within the Measure or Concept namespace,
   `Import` fails atomically with `ALREADY_EXISTS` and preserves prior staged authored content
   (and ID allocator state on `LexiconBuilder`), while resetting `lastError` on entry per the
   builder error contract.
3. Re-importing the same `Lexicon` (including across diamond dependency graphs) is idempotent.
4. `Build` orders sparse Context measure IDs in ascending order into compact internal indices so
   tie-breaking stays deterministic, preserves every concept's `allowedMeasures` whitelist and
   parameter bounds (with optional non-empty names), validates conversion parameters, and verifies
   global no-arbitrage (Tier 0 §1).
5. For a fixed set of symbols with previously assigned context-global IDs, permuting stored
   measure, concept, and conversion records yields the same compiled symbol indices and canonical
   routing table; initial symbol registration assigns context-global IDs.

**Key Properties**

- **Builder Status Precedence and Validation**: `LexiconBuilder` and `GraphBuilder` share uniform error precedence and delegate static checks
  to Tier 0–1 validators:

  1. Sentinel `0` IDs, duplicate whitelist entries, invalid parameter bounds (`min > max`, `NaN`,
     $+\infty$ lower, or $-\infty$ upper; $-\infty$ lower and $+\infty$ upper are permitted),
     duplicate non-empty parameter names (unnamed positional parameters are permitted), and invalid
     builder scalars (negative threshold or leak, negative authored internal bandwidth, channel
     weight outside `[0, 1]`, non-positive conversion rate, conversion loss outside `[0, 1)`, or
     non-finite builder scalars except $+\infty$ on authored internal bandwidth; finite concept
     parameter values outside `[lo, hi]` are accepted and clamped during compilation) return
     `INVALID_ARGUMENT` before unknown non-zero domain ID lookups return `NOT_FOUND` (whereas
     out-of-range 0-based positional indices in inspection queries return `INVALID_ARGUMENT`).
  2. Concept measure resolution follows `allowedMeasures`: an empty whitelist requires an explicit
     measure, a single-element whitelist `[m]` allows omitting the measure (inheriting `m`) or
     passing `m`, and whitelists of two or more require an explicit listed member.
  3. Node threshold and leak checks follow Tier 1 node rules ($\Theta = 0$ accepts any $\gamma \ge 0$),
     channel exit checks follow Tier 1 exit rules, and authored internal-channel bandwidth rejects
     negative values with `INVALID_ARGUMENT` while lowering `0` to unbounded ($+\infty$) (distinct
     from boundary `OpenScope.SetBandwidth`, where `0` seals a channel in hold mode and negative
     values clamp to `0` with `BANDWIDTH_CLAMPED`).
  4. `GraphBuilder.AddInstance` rejects child graphs from another `Context` with `INVALID_ARGUMENT`;
     `GraphBuilder.GetInstanceNode` rejects sentinel `0` IDs with `INVALID_ARGUMENT` before unknown
     non-zero instance or child-node IDs return `NOT_FOUND`; `GraphBuilder.Build` produces a
     validated `Graph` asset ready for reuse or execution.
- **Builder Clear Semantics**: Calling `Clear` on either authoring builder idempotently removes staged items while keeping
  its `Context` and `Lexicon` bindings intact:

  1. `LexiconBuilder.Clear` clears staged measures, concepts, and conversions without resetting or
     recycling context-global measure or concept IDs.
  2. `GraphBuilder.Clear` clears staged nodes, channels, and child instances while keeping its
     owning `Context` and target `Lexicon`, restarting both local 1-based node IDs and local
     1-based instance IDs from `1`.
- **Structured Builder Validation Error Contract**: `LexiconBuilder` and `GraphBuilder` each maintain a structured `ValidationError` diagnostic
  slot queryable via `GetLastError`, distinct from the builder's staged authored content:

  1. Newly created builders start with an empty error (`NONE`, all IDs and `value` zeroed). Accepted
     mutable builder operations (including `Clear`, `Build`, and `LoadJson`) reset `lastError` to
     empty on entry and record a new structured `ValidationError` in `lastError` when validation
     fails, while preserving prior staged authored content (and ID allocator state on
     `LexiconBuilder`).
  2. Read-only queries (`GetLastError` and `GetInstanceNode`) preserve `lastError` without modifying
     staged content: `GetLastError` returns `INVALID_ARGUMENT` if a required argument is absent, and
     otherwise returns a copy of `lastError`. (Native output-slot initialization and custom-allocator
     callback reentry belong to Tier 3.)
  3. When `LexiconBuilder.Build` returns `VALIDATION_FAILED`, `lastError` is populated — reporting
     `ARBITRAGE_CYCLE` (with the offending measure IDs) whenever an arbitrage cycle has exact
     rational gain exceeding $1$; because a binary64 diagnostic `value` may round to `1.0` for
     sub-ULP gains, callers must check the error code rather than `value > 1.0`.
  4. When `GraphBuilder.Build` returns `VALIDATION_FAILED`, `lastError` is populated: `EMPTY_GRAPH`
     for 0-node graphs, `EXIT_WEIGHT_OVERFLOW` with the offending 1-based `nodeId` and owning
     `instanceId`, `ZERO_LATENCY_CYCLE` with `nodeId`, `instanceId`, and cycle gain `value >= 1`,
     and `UNREACHABLE_CONVERSION` with `nodeId`, `instanceId`, `measureId`, and `toMeasureId`.
  5. `AddNode`, `AddInstance`, and `AddChannel` populate `UNRESOLVED_MEASURE`, `UNALLOWED_MEASURE`,
     `UNRESOLVED_CONCEPT`, `INVALID_PARAM_COUNT`, and `INVALID_EXIT_KIND` with the offending symbol
     or node provenance.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_lexicon_builder](verification.md#proof-iface_lexicon_builder)

#### Unified Graph Authoring, Nested Composition, and Permutation Invariance

Unified `GraphBuilder` authoring and acyclic subgraph instance DAG composition separate the
authored `Graph` asset (topology, child instance DAG, and provenance) from executable Core IR
without exposing composition structure to runtime callbacks:

1. `GraphBuilder.Build` rejects empty 0-node graphs with `EMPTY_GRAPH` (`VALIDATION_FAILED`),
   accepts non-empty 0-entry `Graph` assets as reusable subgraphs without executable Core IR, and
   compiles executable Core IR whenever `entryCount >= 1`.
2. In a composed `Graph` asset mixing local nodes, child `Graph` instances, and channels, a local
   node becomes an automatic `IN` entry iff it has no concept and no incoming channel; a child
   instance node becomes an automatic `IN` entry iff it was already an entry in the child graph and
   receives no incoming channel from the parent.
3. **Flattening transparency**: a composed `Graph` asset whose flattened flow topology matches a
   directly authored graph compiles to the same Core IR (with no provenance exposed to callbacks)
   and produces identical runtime traces across all worlds, adapters, configurations, and schedules.
4. **Instance-order invariance**: swapping the registration order of two adjacent child instances
   and updating channel endpoints yields an isomorphic flow graph; whenever automatic `IN` entries
   have distinct topological signatures, their canonical opening order is unchanged.

**Key Properties**

- **Unified Graph Builder Soundness**: `GraphBuilder.Build` validates both 0-entry reusable fragments and executable graphs into one
  immutable `Graph` asset handle:

  1. Empty graphs (0 nodes) fail with `VALIDATION_FAILED` and structured error `EMPTY_GRAPH`.
  2. Every successful `Build` produces a non-empty `Graph` asset retaining its lossless authored
     topology, acyclic child instance dependency DAG, and node/channel provenance, while tolerating
     binary64 rounding excess in $(1, 1 + n \cdot 2^{-52}]$ via downward weight projection during
     compilation.
  3. Executable Core IR is compiled only when `entryCount >= 1`; a non-empty `Graph` asset with
     `entryCount == 0` omits executable Core IR (reusable via `AddInstance`, rejected by
     `Execution.Create` with `VALIDATION_FAILED`).
  4. Whenever `entryCount >= 1`, `Build` compiles valid, well-typed executable Core IR ready for
     `Execution.Create`.
- **Authoring 1-ULP Downward Weight Projection**: Because binary64 weights such as `0.1 + 0.9` (exact rational sum $1 + 2^{-55} > 1$) can
  slightly exceed `1` due to representation rounding, `GraphBuilder.Build` applies deterministic
  downward weight projection when compiling Core IR while leaving authored weights untouched:

  1. For an outgoing `(node, exit)` group of $n$ positive weights with exact rational sum
     $S = \sum w_i$:
     - If $S \le 1$, weights pass through unchanged.
     - If $1 < S \le 1 + n \cdot 2^{-52}$, compilation projects the group downward into weights
       $w'_i$ satisfying $0 < w'_i \le w_i$ and $\sum w'_i \le 1$: on binary64 inputs, downward
       projection repeatedly decrements the largest current positive weight by 1 binary64 ULP,
       breaking equal-weight ties by smallest edge index, until $\sum w'_i \le 1$ (with exact
       proportional rational scaling $w_i / S$ as fallback for non-binary64 rationals). The authored
       `Graph` asset and `DumpJson` output retain the original authored weights losslessly.
     - If $S > 1 + n \cdot 2^{-52}$, compilation fails with `EXIT_WEIGHT_OVERFLOW`.
  2. Across the whole graph, projection preserves all endpoints, exit kinds, bandwidths, and
     positive weight signs, ensuring sub-Markov conservation ($\sum w'_i \le 1$) inside Core IR.
- **Bidirectional Node, Channel, and Instance Provenance Soundness**: Cold-path inspection preserves a bidirectional provenance map between a parent `Graph` (or
  `GraphBuilder`) and its direct child instances:

  1. **Forward correspondence**: `GraphBuilder.GetInstanceNode(instanceId, childNodeId)` agrees with
     `Graph.GetInstanceInfo(instanceId)` on the built `Graph`: the builder lookup succeeds with
     parent `nodeId` if and only if `Graph.GetInstanceInfo(instanceId)` reports a contiguous parent
     node slice `[firstNodeId, firstNodeId + nodeCount)` with `1 <= childNodeId <= nodeCount` and
     `nodeId = firstNodeId + (childNodeId - 1)`, in which case `Graph.GetNodeInfo(nodeId)` reports
     `(instanceId, sourceNodeId = childNodeId)`.
  2. **Reverse lookup**: for every 1-based `nodeId` in the built `Graph`, `Graph.GetNodeInfo(nodeId)`
     identifies either a direct local node (`instanceId == 0` and `sourceNodeId == 0`, outside every
     child instance slice) or an instantiated child node (`instanceId != 0`, where
     `Graph.GetInstanceInfo(instanceId)` covers `nodeId = firstNodeId + (sourceNodeId - 1)` and
     matches `GraphBuilder.GetInstanceNode(instanceId, sourceNodeId)`).
  3. **Channel provenance**: every channel reported by `Graph.GetChannelAt` carries either
     `instanceId == 0` (added directly on the parent) or a valid direct child `instanceId` matching
     the owning instance reported by `Graph.GetNodeInfo` for both endpoints.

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

1. **Parsing, metadata, and parameter naming**: lexical JSON parsing and JSON Schema validation run
   before semantic lowering and report structured error diagnostics. Lexicons remain unnamed in
   Core: `id` and `lexicon` metadata fields are optional on input and omitted on export. In JSON
   encoding, an unnamed positional concept parameter omits `"name"`, whereas an explicitly supplied
   `"name"` must be non-empty (and unique within the concept).
2. **Recursive graph loading**: `ogmr-graph/1.0.0` resolves external pre-compiled `Graph` assets
   (multiple distinct aliases may reference the same `Graph` handle), lexically scoped inline
   `subgraphs` (an acyclic instance dependency DAG capped at depth 64; optional
   `format`/`lexicon`/`id` may be omitted to inherit outer context), direct local `nodes`
   (1-based `1..L`), named or anonymous `instances` (1-based `1..K`, whose flattened parent-node
   IDs begin after local nodes at `L+1..`), and symmetric `channels` connecting any local or
   instance endpoints. Omitted `measure` inherits a concept's unique bound measure; parameters
   accept positional arrays or named objects; omitted, `null`, or `0` internal-channel bandwidth
   lowers to unbounded ($+\infty$), while negative bandwidth is rejected. Empty 0-node graphs and
   cyclic subgraph references fail validation (flow-graph feedback cycles are valid when
   contractive or buffered); 0-entry reusable `Graph` assets load cleanly without executable
   Core IR.
3. **Atomic builder replacement**: accepted `LoadJson` calls on `LexiconBuilder` and `GraphBuilder`
   reset `lastError` on entry and commit staged authored content only when every check succeeds;
   any error preserves prior staged authored content (and ID allocator state on `LexiconBuilder`),
   while semantic validation failures record a new structured validation error in `lastError`
   (read-only queries such as `GetLastError` and `GetInstanceNode` preserve `lastError`).
4. **Canonical export**: `DumpJson` emits measures, conversions, concept whitelists, parameter
   bounds (omitting `"name"` on unnamed positional parameters), 1-based node order, and flat
   local-endpoint channels so every compiled `Lexicon` round-trips losslessly and every valid
   `Graph` asset (including accepted rounding excess in $(1, 1 + n \cdot 2^{-52}]$ and 0-entry
   fragments) exports losslessly with respect to flattened topology, authored weights, node
   definitions, and executable behavior (omitting optional metadata and instance DAG provenance).

**Key Properties**

- **Lexicon JSON Exact Round-Trip**: Exporting any compiled `Lexicon` with `DumpJson` and loading it back with `LoadJson` always
  succeeds as an exact round-trip, preserving all measure and concept names, `allowedMeasures`
  whitelists, parameter bounds (with optional non-empty names), conversion edges, and optimal
  conversion routes.
- **Graph JSON Exact Round-Trip**: Exporting any valid `Graph` asset with `DumpJson` and loading it back with `LoadJson` is
  lossless with respect to flattened topology, authored weights, node definitions, and executable
  behavior (omitting optional metadata and instance DAG provenance) — including graphs with binary64
  rounding excess in $(1, 1 + n \cdot 2^{-52}]$, 0-entry reusable fragments, and composed graphs.
  Vertex count, 1-based node order, node definitions, authored weights, `entryCount`, and (when
  `entryCount >= 1`) compiled executable Core IR all round-trip identically, while `subgraphs`,
  `instances`, optional metadata, and child instance DAG provenance are flattened on export.
- **Graph JSON Lowering Soundness**: Whenever loading an `ogmr-graph/1.0.0` payload succeeds:

  1. Every external pre-compiled `Graph` asset supplied to the loader belongs to the same `Context`
     and matches its source `Lexicon` symbols consistently.
  2. Every instantiated child graph (whether an inline subgraph or an external cross-Lexicon `Graph`
     asset) embeds into the parent's `Context`-global measure and concept IDs while preserving symbol
     identity on every vertex.
  3. The resulting `Graph` asset is non-empty, records its acyclic child instance DAG and
     bidirectional provenance, passes authoring validation, and compiles valid, well-typed executable
     Core IR if and only if `entryCount >= 1`.
- **Atomic Builder LoadJson Replacement**: `LoadJson` on both `LexiconBuilder` and `GraphBuilder` replaces staged authored content
  atomically and rolls back on failure:

  1. Accepted `LoadJson` calls reset `lastError` on entry and commit candidate staged content only
     after full validation succeeds; any syntax, schema, or semantic failure preserves prior staged
     authored content (and ID allocator state on `LexiconBuilder`) while recording a new structured
     validation error in `lastError` when validation fails. Read-only queries (`GetLastError` and
     `GetInstanceNode`) preserve `lastError`.
  2. `LexiconBuilder.LoadJson` (with optional pre-compiled `imports`) enforces same-`Context`
     ownership, merges imports while preserving Context-global symbol IDs (idempotent on diamond
     re-imports, rejecting distinct-ID name collisions), accepts unnamed positional parameters that
     omit `"name"` (requiring any explicitly supplied `"name"` to be non-empty), allocates fresh
     monotonic IDs only for newly declared JSON symbols, and preserves both the ID allocator state
     and prior staged lexicon content on any error.
  3. `GraphBuilder.LoadJson` preserves the owning `Context` and target `Lexicon`, enforces `Context`
     ownership on all external `Graph` assets, and stages a buildable graph on success while
     preserving prior staged graph content on any error.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_json_codec](verification.md#proof-iface_json_codec)

---

## 4. Status Codes, Callback Permissions, and Safety

### 4.1 Status Codes

| Status | Semantics |
|---|---|
| `OK` | Operation succeeded. |
| `INVALID_ARGUMENT` | Missing required input or absent scoped callback token (including on read-only `OUT(NONE)`), empty name, out-of-domain or non-finite scalar on rejected scalar domains — specifically negative threshold or leak, negative authored internal-channel bandwidth $B < 0$ (authored $B = 0$ and $+\infty$ lower to $+\infty$), channel weight outside `[0, 1]`, non-positive conversion rate, conversion loss outside `[0, 1)`, invalid parameter bounds (`min > max`, `NaN`, $+\infty$ lower, or $-\infty$ upper; parameter bounds permit $-\infty$ lower and $+\infty$ upper), negative or non-finite $\Delta\tau$, negative or non-finite `OutScope.AddMatch` gains, or non-finite builder scalars (except $+\infty$ on authored internal bandwidth and $-\infty$ lower / $+\infty$ upper on parameter bounds; finite concept parameter values outside `[lo, hi]` are accepted and clamped to `[lo, hi]` during compilation; by contrast, boundary `OpenScope.SetBandwidth` treats $0$ as sealed hold and clamps $< 0$ / `NaN` / $-\infty$ to $0$ with `BANDWIDTH_CLAMPED`, while `InScope.Supply` and `OutScope.Consume` clamp out-of-range or non-finite values with `SUPPLIED_CLAMPED` / `CONSUMED_CLAMPED`) — out-of-range 0-based positional index (unlike unknown non-zero domain IDs, which return `NOT_FOUND`), cross-Context asset or live foreign callback token, or sentinel-zero ID. |
| `INVALID_STATE` | Expired callback token (regardless of former Context), terminal `Execution` (`FINISHED`/`CANCELLED`), or action disallowed for the active callback role. |
| `VALIDATION_FAILED` | Lexicon arbitrage cycle, empty 0-node graph, sub-Markov weight sum exceeding $1 + n \cdot 2^{-52}$, unreachable measure conversion, non-contractive zero-latency cycle, executing a 0-entry `Graph` asset in `Execution.Create`, building an `Adapter` missing a required callback (`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, or `outChannelClose`), or invalid JSON payload / cyclic subgraph references. |
| `ALREADY_EXISTS` | Duplicate symbol name within a Lexicon namespace, or distinct-ID name collision during atomic `Import`. |
| `REENTRANT_CALL` | Control call (`Step` or `Cancel`) targeting an `Execution` that is currently executing an `Adapter` callback (directly or across nested callbacks). Custom allocator callback reentry into mutable builders belongs to Tier 3. |
| `NOT_FOUND` | Unknown non-zero domain ID (Measure, Concept, Node, or Instance) or absent symbol name in a read-only lookup query (out-of-range positional indices return `INVALID_ARGUMENT`). |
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
| `OutScope.Consume` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (clamped to `[0, budget]`) | No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token) | `INVALID_STATE` |
| `OutScope.AddMatch` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (finite gain $\ge 0$) | No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token) | `INVALID_STATE` |
| `OutScope.SetOutLocus` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed | No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token) | `INVALID_STATE` |
| `OutScope.Close` | Not applicable (`outChannelPulse`/`outChannelStream` only) | Allowed (`outChannelStream`: unseals $q_{\text{after}}$, closes `BY_WORLD`; `outChannelPulse`: no-op returning `OK`) | No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token) | `INVALID_STATE` |
| `LocusSink.Write` | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | Allowed (`mergeLoci` only) | `INVALID_STATE` |

### 4.3 Input Clamping and Diagnostics

See [runtime.md](runtime.md#input-clamping-and-diagnostics) (§4) for the authoritative input clamping rules and diagnostic triggers.

### 4.4 Non-Reentrancy and Token Isolation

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

- **Nested Reentrancy and Scope Expiration**: Guarded callback dispatch for `inChannelOpen`, `outChannelOpen`, `inChannelStep`,
  `outChannelPulse`, `outChannelStream`, and `mergeLoci` enforces three frame-lifetime rules:

  1. On callback exit, the frame's scoped token expires immediately; read-only `OUT(NONE)`
     deliveries mint no writable token (`INVALID_ARGUMENT` on absent token, `INVALID_STATE` on
     expired token), and `OutScope.Close` inside `outChannelPulse` leaves closing state unchanged.
  2. Any saved `OpenScope`, `InScope`, `OutScope`, or `LocusSink` token used after its callback
     frame returns `INVALID_STATE` on all eleven same-context scoped actions — both immediately
     after return and inside any later callback frame.
  3. Implementations must push and pop the active callback stack on callback entry and exit so the
     nested reentrancy guard above holds across arbitrary callback depth.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_reentrancy](verification.md#proof-iface_reentrancy)

#### Scoped Callback Token Permissions

The four scoped callback tokens (`OpenScope`, `InScope`, `OutScope`, and `LocusSink`) enforce
the 11-action permission matrix in §4.2 across all 10 `Adapter` callbacks (5 required:
`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`; 5
optional: `inChannelOpen`, `inChannelClose`, `mergeLoci`, `diagnostic`, `cancelResidual`):

1. **Role-scoped minting and rejection**: each active callback mints only its designated token and
   rejects actions outside its permitted subset with `INVALID_STATE`. Read-only `OUT(NONE)`
   deliveries (which never invoke `outChannelOpen`) and read-only notifications (`inChannelClose`,
   `outChannelClose`, `diagnostic`, `cancelResidual`) mint no writable token; invoking any scoped
   action with an absent token returns `INVALID_ARGUMENT`, whereas invoking with an expired token
   returns `INVALID_STATE`.
2. **Match-gain domain guard**: `OutScope.AddMatch` accepts finite `gain >= 0` and rejects
   negative or non-finite gains with `INVALID_ARGUMENT`.
3. **Pulse close semantics**: inside `outChannelPulse` for `OUT(concept)`, `OutScope.Close` is a
   pure no-op returning `OK` (pulses always close as `DEPLETED`), whereas inside `outChannelStream`
   it requests `BY_WORLD` closure and unseals held measure.

**Key Properties**

- **Cross-Context Callback Token Isolation**: Across distinct `Context` instances, passing a live callback token belonging to another
  `Context` returns `INVALID_ARGUMENT` on all eleven scoped operations (`OpenScope`, `InScope`,
  `OutScope`, and `LocusSink`), even if the target `Context` has a live callback frame with the same
  numeric scope ID. Expired tokens always return `INVALID_STATE` regardless of which `Context`
  originally issued them.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-iface_scoped_tokens](verification.md#proof-iface_scoped_tokens)

---

## 5. Abstract Interface Projection Requirements

1. **Faithful Core Semantics and Callback Surface**: Preserve zero-callback `Execution.Create`/`Release`, stateless immutable `Adapter` handles with 5 required (`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`) and 5 optional (`inChannelOpen`, `inChannelClose`, `mergeLoci`, `diagnostic`, `cancelResidual`) callbacks receiving per-call world state on `Step`/`Cancel`, monotonic value `ChannelId` correlation (`0` = none), logical dissipation accounting across physical callback projections, per-Execution non-reentrancy, and all 8 status outcomes.
2. **Graph Orthogonality and Locus Isolation**: Keep runtime `Adapter` callbacks independent of subgraph instance IDs, node IDs, internal graph topology, and downstream exit weights (`FLOW`, `MATCH`, or `REST`; `budget` already excludes the `FLOW` share), and isolate upstream `inLocus` from world-owned `outLocus` ($x_{\text{in}} \perp x_{\text{out}}$). Cold-path static introspection on `Graph` remains outside callbacks.
3. **Canonical JSON Interchange and Atomic Loading**: Implement `LoadJson` as atomic replacement on `LexiconBuilder` (supporting pre-compiled `imports`) and `GraphBuilder` (supporting external pre-compiled `Graph` assets) for `ogmr-lexicon/1.0.0` and recursive `ogmr-graph/1.0.0` (optional `id`/`lexicon` metadata, acyclic inline `subgraphs` up to depth 64, symmetric `from`/`to` endpoints). Implement `DumpJson` as canonical export — lossless for lexicons, and lossless on graphs with respect to flattened topology, authored weights, node definitions, and executable behavior (omitting optional metadata and instance DAG provenance). Accepted `LoadJson` calls reset `lastError` on entry; syntax, schema, or semantic failures preserve prior staged authored content (and ID allocator state on `LexiconBuilder`) while recording a new structured validation error in `lastError` on semantic validation failures.
4. **Observable Ownership, Borrowing, and Error Boundaries**: Preserve observable lifetime and error contracts across concrete APIs: shared immutable assets (`Context`, `Lexicon`, `Graph`, `Adapter`) remain valid under arbitrary release orders while any dependent references them; scoped callback tokens always expire on callback return (never retainable); borrowed callback payloads (`inLocus`, `outLocus`, `params`) must be copied if needed after the callback returns; a borrowed child graph (`InstanceInfo.graph`) remains valid while its parent lives and may outlive the parent only when independent ownership is retained beforehand; released `Execution` handles are invalidated rather than dereferenced; and higher-level extensions lower through validated Core flow graphs without breaking status precedence or callback isolation.

> **Concrete Binary ABI Projection**: See [c-api.md](c-api.md) for the concrete native binary ABI reference covering v1.0 Core.

---

## 6. Formal Verification and Host TCB

Tier 2 interface invariants are proved in Lean 4, and host-runtime boundary obligations are tracked in the verification appendix.

- [Tier 2 Host-Interface TCB Inventory → verification.md#tcb-tier2](verification.md#tcb-tier2)
- [Tier 2 Table Backing → verification.md#backing-interface](verification.md#backing-interface)

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`).*
