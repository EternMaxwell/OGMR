# OGMR Abstract Interface and Extension Specification (v0.9)

> Tier 2 (Language-Agnostic Interface · Audited Host TCB) — Object Model, Authoring Abstractions, Callback Firewall, and Extension Rules

This document specifies the **language-agnostic** OGMR interface contract guiding concrete host-language bindings and future convenience/extension APIs, paired with an explicit CompCert-style inventory of all host-boundary TCB obligations.

For the authoritative reference native binary ABI projection, see [c-api.md](c-api.md).

## Table of Contents

- [1. Core Minimal Interface, Authoring Extensions, and Non-Core Profiles](#1-core-minimal-interface-authoring-extensions-and-non-core-profiles)
- [2. Abstract Object Model, Ownership, and Multi-Run Isolation](#2-abstract-object-model-ownership-and-multi-run-isolation)
- [3. Authoring Abstractions and Extension Lowering Soundness](#3-authoring-abstractions-and-extension-lowering-soundness)
- [4. Abstract Statuses, Callback Firewall, and Numeric Sanitization](#4-abstract-statuses-callback-firewall-and-numeric-sanitization)
- [5. Language Binding Projection Rules](#5-language-binding-projection-rules)
- [6. Audited Host-Interface TCB Boundary Inventory](#6-audited-host-interface-tcb-boundary-inventory)

---

## 1. Core Minimal Interface, Authoring Extensions, and Non-Core Profiles

Authoring conveniences such as `Pattern`, `Composition`, `LexiconImport`, and future ergonomic helpers do not exist in pure continuous flow theory. This section separates the minimal Core Interface from verified authoring extensions, admission rules for future sugar, and deferred non-core profiles (JSON interchange and read-only inspection queries).

| Interface Profile | Capabilities | Stability & Lean Verification Requirement |
|---|---|---|
| **Core Minimal Interface** | `Context`, `Lexicon` registration & no-arbitrage build, direct `FlowGraph` compilation, `Run` lifecycle (`Create`, `Step`, `Cancel`, `Release`, `GetState`), first-class `Channel` (`GetRun`, `Wake`), and `Adapter` callbacks + scoped tokens. | Normative core required by every language binding; stable once 1.0 ships. |
| **Standard Authoring Extensions** | Multi-source `LexiconImport` (diamond idempotent), reusable `Pattern` subgraphs (zero auto-`IN` permitted), and multi-instance `Composition` wiring. | Formally verified in Lean (`OGMR.Interface.Authoring`) to lower losslessly to Core IR with zero origin-ID leakage. |
| **Future Convenience & Domain Sugar** | Higher-level builders, batch helpers, typed wrappers, and language-idiomatic ergonomic APIs. | Must be backed by a Lean lowering proof instantiating `extension_lowering_soundness` before promotion. |
| **Deferred Non-Core Profiles (JSON & Read-Only Queries)** | JSON interchange schemas/helpers (`ogmr_json.h`, `spec/schemas/*.json`, `spec/vectors/*.json`) and read-only Lexicon/Graph inspection queries (e.g., symbol lookup & reflection queries). | Explicitly outside the formal Core; prioritized after Core stabilization and subject to dedicated Lean formalization. |

---

## 2. Abstract Object Model, Ownership, and Multi-Run Isolation

### 2.1 Abstract Object Taxonomy and Concurrency

| Abstract Object | Profile | Lifetime & Concurrency Semantics | Formal Theorem / Gate Backing |
|---|---|---|---|
| `Context` | Core | Owns allocator policy, `maxActivationsPerStep` / `quantumEpsilon` guards, and Context-global Measure/Concept ID namespaces. | `api_createRun_preserves_contextInv`; TCB (Gate 4 (Host Conformance Suite)) |
| `Lexicon` | Core | Immutable arbitrage-free vocabulary with canonical 4-tuple all-pairs conversion routes; lock-free concurrent read sharing. | `validateLexicon_sound`; `compileApsp_canonical_optimal_and_invariant`; TCB (Gate 4 (Host Conformance Suite)) |
| `Graph` | Core | Immutable compiled Core IR graph ($\ge 1$ auto-`IN` entry); lock-free concurrent read sharing; internally retained by active Runs. | `lowerGraph_wellTyped`; TCB (Gate 4 (Host Conformance Suite)) |
| `Run` | Core | Single-owner mutable execution instance; zero-callback `Create`/`Release`; strict per-Run non-reentrancy. | `api_createRun_and_releaseRun_zero_callbacks`; `api_perRun_nonReentrancy_guard`; TCB (Gate 4 (Host Conformance Suite)) |
| `Channel` | Core | First-class arena-owned boundary identity owned by its `Run` (valid until `Run` release; $O(1)$ owning-Run lookup; no independent refcount). | `channelHandle_disjoint_across_runs`; `api_channelGetRun_exact`; TCB (Gate 4 (Host Conformance Suite)) |
| `OpenScope / StepScope / LocusSink` | Core | Non-owning tokens are valid only in their issuing Context during the enclosing Adapter callback. | `scoped_callback_firewall_exact`; `api_cross_context_token_isolation`; `api_guardedDispatch_reentrancy_and_scope_lifetime`; TCB (Gate 4 (Host Conformance Suite)) |
| `Pattern` | Authoring | Immutable reusable pure subgraph $G = (V, E)$ permitting zero auto-`IN` entries; lock-free concurrent reads. | `patternBuilderBuild_sound`; TCB (Gate 4 (Host Conformance Suite)) |
| `Lexicon / Pattern / Composition Builders` | Authoring | Single-owner mutable staging builders left intact across `Build` calls; never shared concurrently without synchronization. | `builders_status_matrix_sound`; `lexiconBuilder_import_and_build_sound` |

### 2.2 Formal Object Model and Multi-Run Isolation Contracts

#### Multi-Run Context and Concurrent Isolation

A single `Context` hosts arbitrarily many heterogeneous concurrent `Run` instances
(with distinct Lexicons, Graphs, Adapters, and configurations) sharing one mutable host World $W$.
Hosts assign distinct context IDs when sharing tokens across contexts. Same-thread allocator
callback reentry into a mutable builder returns `REENTRANT_CALL`.
Each `Run` carries an independent execution state, its own monotonic collision-free `Channel` arena,
and its own verified `RunInv`, alongside an active callback call stack `activeCallbackRuns`.

**Verified Properties (Lean 4 Theorems)**

- **Zero-Callback Run Creation and Release** (`OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks`): `Run.Create` and `Run.Release` NEVER invoke any Adapter callback (including `openChannel`,
`stepChannel`, `closeChannel`, `mergeLoci`, or `onDiagnostic`) and never mutate host World $W$.
Creating a heterogeneous `Run` allocates a fresh collision-free `runId` while preserving
`ContextInv`; releasing any `Run` (including sentinel `0` no-op) preserves `ContextInv` and leaves
all other concurrent Runs untouched. Automatic `IN` channels open deterministically on the first
`Run.Step` call; callers wishing explicit `CANCELLED` close callbacks must call `Run.Cancel` prior
to `Run.Release`.
- **Cross-Run State Isolation and Terminal-State Guards** (`OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv`): Stepping, cancelling, or waking any active `Run` inside a heterogeneous multi-run `Context`
preserves context-wide invariants (`ContextInv`) and every `Run`'s `RunInv`, leaves the state of
every distinct concurrent `Run` (`otherId ≠ targetRunId`) strictly untouched, keeps `world`
unchanged on `Wake`, transitions `Run.GetState` to `CANCELLED` on `Cancel`, and applies ordered guards.
For nonzero Run IDs, reentry yields `REENTRANT_CALL` before negative Step durations yield
`INVALID_ARGUMENT`. Otherwise Step and Cancel on terminal Runs yield `INVALID_STATE`.
- **Exact Run.GetState Semantics Across Sentinel, Released, and Live Runs** (`OGMR.ApiContract.api_runGetState_exact`): `Run.GetState` returns `FINISHED` for sentinel `0` or any absent/released `Run` ID, and
returns the exact live lifecycle status (`ACTIVE`, `FINISHED`, or `CANCELLED`) for every live `Run`.
- **Direct Owning-Run Projection via Channel.GetRun** (`OGMR.ApiContract.api_channelGetRun_exact`): `Channel.GetRun` returns `none` for a missing or foreign handle and projects a local handle's
owning `runId` directly from the handle without scanning the Context (concrete host bindings enforce
constant-time $O(1)$ lookup and arena validity as an audited TCB obligation).
- **Channel Identity Across Contexts** (`OGMR.ApiContract.channelHandle_disjoint_across_contexts`): Different context IDs distinguish handles even when both arenas assign the same
run and slot numbers.
- **Sentinel-Zero, Negative-dTau, and Missing-Run Control Guards** (`OGMR.ApiContract.api_stepRun_cancelRun_guards_complete`): The zero sentinel returns `INVALID_ARGUMENT`. For nonzero IDs the guard order is
`REENTRANT_CALL`, then `INVALID_ARGUMENT` for a negative Step duration, then
`INVALID_STATE` for an absent or released Run. `NOT_FOUND` applies to unknown nonzero
asset identifiers in builder lookups.

<details>
<summary>Formal Lean 4 Specification (structure <code>OGMR.ApiContract.MultiRunContext</code> + 6 proved property theorems)</summary>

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
        (∀ (ctx ctx' : OGMR.ApiContract.MultiRunContext W Locus)
            (ch : OGMR.ChannelHandle),
            OGMR.ApiContract.ContextInv ctx →
              OGMR.ApiContract.ctxChannelWake ctx (some ch) = Except.ok ctx' →
                OGMR.ApiContract.ContextInv ctx' ∧
                  ctx'.world = ctx.world ∧
                    ∀ (otherId : Nat),
                      otherId ≠ ch.runId →
                        OGMR.ApiContract.ctxFindLiveRun ctx' otherId =
                          OGMR.ApiContract.ctxFindLiveRun ctx otherId) ∧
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
theorem OGMR.ApiContract.api_channelGetRun_exact :
  ∀ {W L : Type} (ctx : OGMR.ApiContract.MultiRunContext W L) (ch : OGMR.ChannelHandle),
    OGMR.ApiContract.ctxChannelGetRun ctx none = none ∧
      OGMR.ApiContract.ctxChannelGetRun ctx (some ch) =
        if ch.contextId = ctx.contextId then some ch.runId else none
```

```lean
theorem OGMR.ApiContract.channelHandle_disjoint_across_contexts :
  ∀ (a b : OGMR.ChannelHandle), a.contextId ≠ b.contextId → a ≠ b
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

---

## 3. Authoring Abstractions and Extension Lowering Soundness

This section specifies kernel-verified lossless lowering contracts for multi-source lexicon authoring, modular pattern composition, and future convenience extensions.

### Multi-Source Lexicon Authoring, Diamond Import, and Build Soundness

Cross-domain Lexicon authoring composes independent Lexicons from the same Context via
`lexiconBuilderImport` and compiles them via `lexiconBuilderBuild`:

1. **Cross-Context Isolation**: importing a Lexicon from a different Context fails cleanly with
   `INVALID_ARGUMENT`;
2. **Atomic Namespace Conflict Rejection**: distinct Context IDs colliding on the same UTF-8 name
   within the Measure or Concept namespace fail atomically (`ALREADY_EXISTS`);
3. **Diamond Idempotency**: re-importing the same source Lexicon is an exact identity;
4. **Canonical Build Soundness**: `lexiconBuilderBuild` maps sparse Context measure IDs
   strictly ascending into dense `Fin nM` (preserving 4th-key canonicality) and guarantees
   `ValidEdge` + Theorem 2 global no-arbitrage valuation `IsValidValuation`;
5. **Import/Declaration-Order Invariance**: permuting measure, concept, or conversion declaration
   order yields identical compiled symbol indices and identically equal canonical `ConvRoute`
   conversion routing tables (rates, retentions, hop counts, and exact directed edge sequences).

*Primary Theorem: `OGMR.lexiconBuilder_import_and_build_sound`*

**Verified Properties (Lean 4 Theorems)**

- **Complete Builder Status Matrix and Tier 0/1 Validator Delegation** (`OGMR.builders_status_matrix_sound`): Complete status-matrix and Tier 0/1 validator-delegation soundness across `LexiconBuilder`,
`PatternBuilder`, and `CompositionBuilder`: validates sentinel `0` IDs and scalar domains
(`INVALID_ARGUMENT`) strictly before existence/bounds lookups (`NOT_FOUND`), delegates node
threshold/leak validation to Tier 1 `validNodeBasic` (accepting $\Theta = 0$ with any $\gamma \ge 0$),
delegates channel exit compatibility to `validChannelExit`, enforces cross-Context isolation on
`CompositionBuilder.AddInstance`, and guarantees `CoreGraphValid` and `CoreGraphWellTyped` on
`CompositionBuilder.BuildGraph`.

<details>
<summary>Formal Lean 4 Proof (main theorem <code>OGMR.lexiconBuilder_import_and_build_sound</code> + 1 attached property theorem)</summary>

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
      (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC)
          (desc : OGMR.RawNodeDesc nM nC),
          OGMR.validNodeBasic desc.threshold desc.leak = false →
            OGMR.patternBuilderAddNode pb desc =
              Except.error OGMR.ApiStatus.invalidArgument) ∧
        (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC) (m : Fin nM) (leak : Rat),
            0 ≤ leak →
              OGMR.patternBuilderAddNode pb { measureId := some m, leak := leak } =
                Except.ok
                  ({ clex := pb.clex,
                      nodes := pb.nodes ++ [{ measure := m, leak := leak }],
                      edges := pb.edges },
                    pb.nodes.length + 1)) ∧
          (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC)
              (ch : OGMR.RawChannelDesc),
              ch.fromNodeId = 0 ∨
                  ch.toNodeId = 0 ∨
                    OGMR.validChannelWeight ch.weight = false ∨
                      OGMR.validInternalBandwidth ch.bandwidth = false →
                OGMR.patternBuilderAddChannel pb ch =
                  Except.error OGMR.ApiStatus.invalidArgument) ∧
            (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC)
                (ch : OGMR.RawChannelDesc),
                ch.fromNodeId ≠ 0 →
                  ch.toNodeId ≠ 0 →
                    OGMR.validChannelWeight ch.weight = true →
                      OGMR.validInternalBandwidth ch.bandwidth = true →
                        ch.fromNodeId > pb.nodes.length ∨ ch.toNodeId > pb.nodes.length →
                          OGMR.patternBuilderAddChannel pb ch =
                            Except.error OGMR.ApiStatus.notFound) ∧
              (∀ {nM1 nC1 nM2 nC2 nV : Nat} (cb : OGMR.CompositionBuilderState nM2 nC2)
                  (srcCtx : Nat) (pat : OGMR.Pattern nM1 nC1 nV)
                  (eM : Fin nM1 → Option (Fin nM2)) (eC : Fin nC1 → Option (Fin nC2)),
                  cb.contextId ≠ srcCtx →
                    OGMR.compositionBuilderAddInstance cb srcCtx pat eM eC =
                      Except.error OGMR.ApiStatus.invalidArgument) ∧
                (∀ {nM nC : Nat} (cb : OGMR.CompositionBuilderState nM nC)
                    (w : OGMR.WireDesc),
                    w.fromInstanceId = 0 ∨
                        w.fromNodeId = 0 ∨
                          w.toInstanceId = 0 ∨
                            w.toNodeId = 0 ∨
                              OGMR.validChannelWeight w.weight = false ∨
                                OGMR.validInternalBandwidth w.bandwidth = false →
                      OGMR.compositionBuilderAddWire cb w =
                        Except.error OGMR.ApiStatus.invalidArgument) ∧
                  ∀ {nM nC : Nat} (cb : OGMR.CompositionBuilderState nM nC)
                    (cg : OGMR.CoreGraph nM nC (2 * OGMR.compTotalNodes cb.instances)),
                    OGMR.compositionBuilderBuildGraph cb = Except.ok cg →
                      OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped cb.clex cg
```

</details>

### Builder-to-Topology Faithfulness, Modular Composition, and Permutation Invariance

Reusable modular subgraphs (`Pattern`, permitting zero automatic `IN` entries), `PatternBuilder`,
and multi-instance wired `Composition`s lower cleanly into OGMR's unified Core IR with zero origin-ID
leakage:

1. **Builder-to-Core Soundness**: `patternBuilderBuildPattern` produces a validated non-empty `Pattern`
   (0 auto-`IN` permitted), and `patternBuilderBuildGraph` produces a valid, well-typed `CoreGraph`;
2. **Exact Auto-`IN` Boundary Deduction**: for ANY multi-instance wired `Composition`, a resolved
   node `(instId, nodeId) ↦ v` becomes an automatic `IN` entry **if and only if** it is an auto-`IN`
   node of its source Pattern AND receives zero inter-instance wires;
3. **General Multi-Instance Wired Runtime Equivalence**: whenever a multi-instance wired
   `Composition` flattens to `manualFg` (`flattenComposition comp = some manualFg`) **and** passes
   static validation (`validateGraph clex manualFg = true`), it compiles to the identically equal
   `CoreGraph` and produces identically equal final `(world, run)` states across every World,
   Adapter, configuration, and finite schedule (and hence every schedule prefix by reapplication);
4. **First-Two-Instance Swap Graph Isomorphism**: swapping the first two instances in a
   `Composition` while remapping inter-instance wires via `swapFirstTwoWires` induces a
   `FlowGraphIso` (which combines with `autoIn_canonical_order_iso_equivariant` under distinct
   automatic-`IN` topological signatures to preserve Order-B canonical opening order).

*Primary Theorem: `OGMR.authoring_builder_and_composition_sound`*

**Verified Properties (Lean 4 Theorems)**

- **Pattern and Standalone Graph Builder Soundness** (`OGMR.patternBuilderBuild_sound`): `patternBuilderBuildPattern` guarantees a non-empty modular `Pattern` satisfying
`validateModularPattern` (0 auto-`IN` permitted), and `patternBuilderBuildGraph` guarantees a
non-empty standalone `CoreGraph` satisfying `CoreGraphValid` and `CoreGraphWellTyped`.

<details>
<summary>Formal Lean 4 Proof (main theorem <code>OGMR.authoring_builder_and_composition_sound</code> + 1 attached property theorem)</summary>

```lean
theorem OGMR.authoring_builder_and_composition_sound :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC),
    (∀ (pb : OGMR.PatternBuilderState nM nC),
        (∀ (p : OGMR.Pattern nM nC pb.nodes.length),
            OGMR.patternBuilderBuildPattern pb = Except.ok p →
              0 < pb.nodes.length ∧ OGMR.validateModularPattern pb.clex p = true) ∧
          ∀ (cg : OGMR.CoreGraph nM nC (2 * pb.nodes.length)),
            OGMR.patternBuilderBuildGraph pb = Except.ok cg →
              0 < pb.nodes.length ∧
                OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped pb.clex cg) ∧
      (∀ (comp : OGMR.Composition nM nC)
          (fg : OGMR.FlowGraph nM nC (OGMR.compTotalNodes comp.instances)),
          OGMR.flattenComposition comp = some fg →
            ∀ (instId nodeId : Nat) (v : Fin (OGMR.compTotalNodes comp.instances)),
              OGMR.compResolveEndpoint comp.instances instId nodeId = some v →
                ∃ inst hk,
                  comp.instances[instId - 1]? = some inst ∧
                    (v ∈ OGMR.autoInNodes fg ↔
                      ⟨nodeId - 1, hk⟩ ∈ OGMR.autoInNodes inst.pattern.toFlowGraph ∧
                        ∀ (w : OGMR.WireDesc),
                          w ∈ comp.wires →
                            ¬(w.toInstanceId = instId ∧ w.toNodeId = nodeId))) ∧
        (∀ (comp : OGMR.Composition nM nC)
            (manualFg : OGMR.FlowGraph nM nC (OGMR.compTotalNodes comp.instances)),
            OGMR.flattenComposition comp = some manualFg →
              OGMR.validateGraph clex manualFg = true →
                ∀ {W Locus : Type} [inst : DecidableEq Locus]
                  (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (w0 : W)
                  (initLocus : Locus) (sourceTag runId : Nat)
                  (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
                  OGMR.compileComposition clex comp =
                      some (OGMR.lowerGraph clex manualFg) ∧
                    ∀
                      (cg :
                        OGMR.CoreGraph nM nC (2 * OGMR.compTotalNodes comp.instances)),
                      OGMR.compileComposition clex comp = some cg →
                        have rComp :=
                          OGMR.runStepsCore clex cg adp cfg
                            (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
                        have rMan :=
                          OGMR.runStepsCore clex (OGMR.lowerGraph clex manualFg) adp cfg
                            (OGMR.createRunCore (OGMR.lowerGraph clex manualFg) w0
                              initLocus sourceTag runId)
                            schedule;
                        rComp.world = rMan.world ∧ rComp.run = rMan.run) ∧
          ∀ (i1 i2 : OGMR.PatternInstance nM nC)
            (rest : List (OGMR.PatternInstance nM nC)) (wires : List OGMR.WireDesc)
            (fg1 : OGMR.FlowGraph nM nC (OGMR.compTotalNodes (i1 :: i2 :: rest))),
            OGMR.flattenComposition { instances := i1 :: i2 :: rest, wires := wires } =
                some fg1 →
              ∃ fg2,
                OGMR.flattenComposition
                      { instances := i2 :: i1 :: rest,
                        wires := OGMR.swapFirstTwoWires wires } =
                    some fg2 ∧
                  OGMR.FlowGraphIso fg1 (cast ⋯ fg2) fun v =>
                    cast ⋯ (OGMR.swapFirstTwoBlock v)
```

```lean
theorem OGMR.patternBuilderBuild_sound :
  ∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC),
    (∀ (p : OGMR.Pattern nM nC pb.nodes.length),
        OGMR.patternBuilderBuildPattern pb = Except.ok p →
          0 < pb.nodes.length ∧ OGMR.validateModularPattern pb.clex p = true) ∧
      ∀ (cg : OGMR.CoreGraph nM nC (2 * pb.nodes.length)),
        OGMR.patternBuilderBuildGraph pb = Except.ok cg →
          0 < pb.nodes.length ∧
            OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped pb.clex cg
```

</details>

### Extension and Sugar Lowering Soundness Contract

The **Extension Lowering Soundness Contract** applies to any authoring abstraction,
domain sugar, or interchange loader that uses `compileExtension clex lowerExt`.

1. **Validated lowering in both directions**. Compilation returns `some cg` if and only if
   `lowerExt ext` returns `some g`, `validateGraph clex g = true`, and `cg = lowerGraph clex g`.
2. **Inherited invariants**. Every successful compilation yields `CoreGraphValid` and
   `CoreGraphWellTyped`. Every execution schedule preserves `RunInv`, `ChannelIdInv`, and
   the global thermodynamic `LedgerLyapunov` bound.
3. **Observational Equivalence**. Any two extensions `ext₁, ext₂` lowering to the same `FlowGraph`
   (`lowerExt ext₁ = lowerExt ext₂`) compile to identically equal `CoreGraph`s and produce
   identically equal `(world, run)` trajectories.

*Primary Theorem: `OGMR.extension_lowering_soundness`*

<details>
<summary>Formal Lean 4 Proof (theorem <code>OGMR.extension_lowering_soundness</code>)</summary>

```lean
theorem OGMR.extension_lowering_soundness :
  ∀ {nM nC nV : Nat} {Ext : Type} (clex : OGMR.CompiledLexicon nM nC)
    (lowerExt : Ext → Option (OGMR.FlowGraph nM nC nV)) {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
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

---

## 4. Abstract Statuses, Callback Firewall, and Numeric Sanitization

This section presents the abstract status outcomes, per-Run non-reentrancy guards, scoped callback permissions, unrefusable `OUT(NONE)` firewall, and numeric sanitization rules specified by the audited tables and formal theorems below.

### 4.1 Language-Agnostic Status Outcomes

| Status | Normative Semantics | Formal Theorem / Gate Backing |
|---|---|---|
| `OK` | Operation succeeded. | `engine_status_checks_exact` |
| `INVALID_ARGUMENT` | Missing required input, empty name, out-of-domain or non-finite scalar, $B \le 0$, negative/non-finite $\Delta\tau$, cross-Context asset, or sentinel-zero ID. | `builders_status_matrix_sound`; `api_stepRun_cancelRun_guards_complete`; TCB (Gate 4 (Host Conformance Suite)) |
| `INVALID_STATE` | Expired callback token, terminal `Run` (`FINISHED`/`CANCELLED`), closed `Channel`, or disallowed action on `IN` / terminal `OUT(NONE)`. | `scoped_callback_firewall_exact`; `api_channelWake_rejects_closed_and_unhandled_concrete`; `api_stepRun_and_cancelRun_terminal_rejected` |
| `VALIDATION_FAILED` | Lexicon arbitrage cycle, sub-Markovian weight sum $> 1$, unreachable measure conversion, non-contractive zero-latency cycle, or zero auto-`IN` entries. | `lexiconBuilder_import_and_build_sound`; `patternBuilderBuild_sound`; `builders_status_matrix_sound` |
| `ALREADY_EXISTS` | Duplicate symbol name within a Lexicon namespace or conflicting distinct-ID name collision during atomic `Import`. | `lexiconBuilderImport_collision_iff`; `lexiconBuilder_import_and_build_sound` |
| `REENTRANT_CALL` | Runtime control call (`Step`, `Cancel`, or `Wake`) targeting a `Run` executing an Adapter callback, or same-thread allocator callback reentry into a mutable builder. | `api_perRun_nonReentrancy_guard`; `api_guardedDispatch_reentrancy_and_scope_lifetime`; TCB (Gate 4 (Host Conformance Suite)) |
| `NOT_FOUND` | Unknown non-zero Measure, Concept, Node, or Instance ID (or absent symbol in query extensions). | `builders_status_matrix_sound` |
| `OUT_OF_MEMORY` | Underlying memory allocator failed to satisfy an allocation request. | TCB (Gate 4 (Host Conformance Suite)) |

### 4.2 Scoped Callback Action Permission Matrix

| Abstract Action | `IN` Channel | `OUT(concept)` Channel | Terminal `OUT(NONE)` | Out of Scope | Formal Theorem / Gate Backing |
|---|---|---|---|---|---|
| `OpenScope.SetLocus` | Allowed | Allowed | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `api_guardedDispatch_reentrancy_and_scope_lifetime` |
| `OpenScope.Close` | Allowed (closes `BY_WORLD`) | Allowed (skips step → `REST`) | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `engine_out_openShouldClose_exact_trace_and_rest` |
| `StepScope.SetLocus` | Allowed | Allowed | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `api_guardedDispatch_reentrancy_and_scope_lifetime` |
| `StepScope.AddMatch` | `INVALID_STATE` | Allowed (finite gain $\ge 0$) | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; TCB (Gate 4 (Host Conformance Suite)) |
| `StepScope.Close` | Allowed (closes `BY_WORLD`) | Allowed (unseals $q_{\text{after}}$) | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `theorem1_conservation` |
| `LocusSink.Write` | N/A (`mergeLoci` only) | N/A (`mergeLoci` only) | N/A (`mergeLoci` only) | `INVALID_STATE` | `scoped_callback_firewall_exact`; `api_guardedDispatch_reentrancy_and_scope_lifetime` |

### 4.3 Numeric Sanitization and Diagnostic Event Firewall

| External Input Source | Out-of-Range / Invalid Input | Mandatory Core Action | Diagnostic Event | Formal Theorem / Gate Backing |
|---|---|---|---|---|
| `openChannel` effective bandwidth $B_{\text{eff}}$ | `NaN` or $< 0$ | Clamped to $0$ (auto-`IN` closes immediately with `BY_WORLD`) | `BANDWIDTH_CLAMPED` | `engine_diag_bandwidthClamped_on_outOpen`; `engine_openAutoInStep_exact_trace`; TCB (Gate 4 (Host Conformance Suite)) |
| `IN` `stepChannel` supplied amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite / $< 0 \to 0$; $> \text{budget} \to \text{budget}$ | `SUPPLIED_CLAMPED` | `engine_diag_suppliedClamped_on_inStep`; `engine_diag_suppliedClamped_on_inWake`; `engine_stepInChannel_supply_cap_clamped`; TCB (Gate 4 (Host Conformance Suite)) |
| `OUT(concept)` `stepChannel` consumed amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite / $< 0 \to 0$; $> \text{budget} \to \text{budget}$ | `CONSUMED_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`; `theorem1_adversarial_safety`; TCB (Gate 4 (Host Conformance Suite)) |
| Cumulative per-step `AddMatch` gains | $\sum g_k > 1$ within a step | Proportionally normalized to sum to $1$ preserving pairwise ratios | `MATCH_GAIN_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`; `engine_normalizeMatches_ratio_exact` |
| Synchronous cascade / wave activations | Reaches `maxActivationsPerStep` with unfinished wave work remaining | Remaining ready tokens and LIF nodes preserved intact for next step | `ACTIVATION_LIMIT_HIT` | `engine_diag_activationLimitHit_iff`; `engine_stage3_keepAlive_and_flush` |

### 4.4 Formal Non-Reentrancy and Firewall Theorems

#### Per-Run Non-Reentrancy Guard and Guarded Callback Dispatch

Non-reentrancy is enforced dynamically per `Run` via a callback call stack (`activeCallbackRuns`
managed by `withCallbackGuard` over structured `CallbackProg`):

1. **Arbitrary nesting depth (including `A → B → A`)**: for **any** Run `targetId` currently on the
   active callback stack (`targetId ∈ ctx.activeCallbackRuns`, whether at the top of the stack or
   underneath nested callbacks of other Runs), invoking `Step` (unconditionally for ALL `dTau`,
   taking precedence over `dTau < 0`), `Cancel`, or `Wake` targeting `targetId` returns
   `REENTRANT_CALL` without mutating state, and `ctxReleaseRun` on `targetId` is guarded as a
   no-op while it remains on the callback stack;
2. **Cross-Run independence**: any distinct Run `otherId ∉ ctx.activeCallbackRuns` is NOT blocked
   by `REENTRANT_CALL` and remains independently controllable;
3. **Exact stack restoration & monotonic scope preservation**: exiting `withCallbackGuard`
   unconditionally restores `activeCallbackRuns` and `activeScopeIds` while structurally preventing
   any rollback of `nextScopeId` across arbitrary nested callbacks.

*Primary Theorem: `OGMR.ApiContract.api_perRun_nonReentrancy_guard`*

**Verified Properties (Lean 4 Theorems)**

- **Arbitrary-Depth Nested Reentrancy (A -> B -> A) and Retained-Token Scope Expiration** (`OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime`): Guarded callback dispatch (`dispatchOpenFrame`, `dispatchStepFrame`, `dispatchMergeFrame` over
arbitrarily nested `CallbackProg`) under `ContextInv`:
1. Preserves `ContextInv`, restores `activeCallbackRuns` and `activeScopeIds` on exit, monotonically
   and strictly advances `nextScopeId` across arbitrary nested callback frames (structurally
   preventing outer-callback rollback of inner scope IDs), and expires the returned token
   (`active = false`);
2. Rejects **every retained outer OR nested inner token copy of ANY kind** (`OpenScopeToken`,
   `StepScopeToken`, or `LocusSinkToken` — covering arbitrary mixed callback nesting and remaining
   non-vacuous even when `Locus` is empty) for every retired `sid` with
   `ctx.nextScopeId ≤ sid < res.1.nextScopeId` via `AllRetiredScopeOpsRejected`:
   immediately after return (`res.1`), after **any** subsequent `withCallbackGuard` wrapper (`ctxG`),
   at entry of **any** subsequent entered callback frame `enterScopeFrame` (`ctxEnter2`), AND after
   arbitrary nested `execCallbackProg` execution (`ctxExec2`) with zero unproved future hypotheses;
3. Enforces arbitrary-depth nested cross-run reentrancy (`A → B → A`) blocking both `A` and `B`
   while leaving distinct `C` unblocked (actual stack installation on runtime callback entry is an
   explicitly audited Tier 2/3 host obligation).

<details>
<summary>Formal Lean 4 Proof (main theorem <code>OGMR.ApiContract.api_perRun_nonReentrancy_guard</code> + 1 attached property theorem)</summary>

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
              (∀ (ch : OGMR.ChannelHandle),
                  ch.slotId ≠ 0 →
                    ch.contextId = ctx.contextId →
                      ch.runId = targetId →
                        OGMR.ApiContract.ctxChannelWake ctx (some ch) =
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
                    Except.error OGMR.ApiStatus.reentrantCall ∧
                  ∀ (ch : OGMR.ChannelHandle),
                    ch.runId = otherId →
                      OGMR.ApiContract.ctxChannelWake ctx (some ch) ≠
                        Except.error OGMR.ApiStatus.reentrantCall) ∧
          (OGMR.ApiContract.withCallbackGuard ctx activeRunId body).activeCallbackRuns =
            ctx.activeCallbackRuns
```

```lean
theorem OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime :
  ∀ {W Locus : Type} [inst : DecidableEq Locus]
    (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    OGMR.ApiContract.ContextInv ctx →
      ∀ (runA runB : Nat) (role : OGMR.ApiContract.CallbackChannelRole),
        (∀ (onEnter : W → OGMR.ApiContract.OpenScopeToken Locus → W)
            (body : OGMR.ApiContract.CallbackProg W Locus) (effB : W → OGMR.Bandwidth Rat)
            (gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
            (p2 : OGMR.ApiContract.CallbackProg W Locus)
            (f2 : OGMR.ApiContract.ScopeFrames Locus),
            have resO :=
              OGMR.ApiContract.dispatchOpenFrame ctx runA role onEnter body effB;
            have ctxG := OGMR.ApiContract.withCallbackGuard resO.fst runB gBody;
            have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
            have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
            OGMR.ApiContract.ContextInv resO.fst ∧
              OGMR.ApiContract.ContextInv ctxG ∧
                resO.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                  resO.fst.activeScopeIds = ctx.activeScopeIds ∧
                    ctx.nextScopeId < resO.fst.nextScopeId ∧
                      resO.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                        resO.snd.snd.active = false ∧
                          OGMR.ApiContract.openScopeClose resO.snd.snd =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            (∀ (loc : Locus),
                                OGMR.ApiContract.openScopeSetLocus resO.snd.snd loc =
                                  Except.error OGMR.ApiStatus.invalidState) ∧
                              ∀ (sid : Nat),
                                ctx.nextScopeId ≤ sid →
                                  sid < resO.fst.nextScopeId →
                                    OGMR.ApiContract.AllRetiredScopeOpsRejected resO.fst
                                        sid ∧
                                      OGMR.ApiContract.AllRetiredScopeOpsRejected ctxG
                                          sid ∧
                                        OGMR.ApiContract.AllRetiredScopeOpsRejected
                                            ctxEnter2 sid ∧
                                          OGMR.ApiContract.AllRetiredScopeOpsRejected
                                            ctxExec2 sid) ∧
          (∀ (onEnter : W → OGMR.ApiContract.StepScopeToken Locus → W)
              (body : OGMR.ApiContract.CallbackProg W Locus) (amt : W → Rat)
              (gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
              (p2 : OGMR.ApiContract.CallbackProg W Locus)
              (f2 : OGMR.ApiContract.ScopeFrames Locus),
              have resS :=
                OGMR.ApiContract.dispatchStepFrame ctx runA role onEnter body amt;
              have ctxG := OGMR.ApiContract.withCallbackGuard resS.fst runB gBody;
              have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
              have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
              OGMR.ApiContract.ContextInv resS.fst ∧
                OGMR.ApiContract.ContextInv ctxG ∧
                  resS.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                    resS.fst.activeScopeIds = ctx.activeScopeIds ∧
                      ctx.nextScopeId < resS.fst.nextScopeId ∧
                        resS.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                          resS.snd.snd.active = false ∧
                            OGMR.ApiContract.stepScopeClose resS.snd.snd =
                                Except.error OGMR.ApiStatus.invalidState ∧
                              (∀ (loc : Locus),
                                  OGMR.ApiContract.stepScopeSetLocus resS.snd.snd loc =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    ∀ (g : Rat),
                                      OGMR.ApiContract.stepScopeAddMatch resS.snd.snd loc
                                          g =
                                        Except.error OGMR.ApiStatus.invalidState) ∧
                                ∀ (sid : Nat),
                                  ctx.nextScopeId ≤ sid →
                                    sid < resS.fst.nextScopeId →
                                      OGMR.ApiContract.AllRetiredScopeOpsRejected resS.fst
                                          sid ∧
                                        OGMR.ApiContract.AllRetiredScopeOpsRejected ctxG
                                            sid ∧
                                          OGMR.ApiContract.AllRetiredScopeOpsRejected
                                              ctxEnter2 sid ∧
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                              ctxExec2 sid) ∧
            (∀ (onEnter : W → OGMR.ApiContract.LocusSinkToken Locus → W)
                (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
                (p2 : OGMR.ApiContract.CallbackProg W Locus)
                (f2 : OGMR.ApiContract.ScopeFrames Locus),
                have resM := OGMR.ApiContract.dispatchMergeFrame ctx runA onEnter body;
                have ctxG := OGMR.ApiContract.withCallbackGuard resM.fst runB gBody;
                have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
                have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
                OGMR.ApiContract.ContextInv resM.fst ∧
                  OGMR.ApiContract.ContextInv ctxG ∧
                    resM.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                      resM.fst.activeScopeIds = ctx.activeScopeIds ∧
                        ctx.nextScopeId < resM.fst.nextScopeId ∧
                          resM.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                            resM.snd.snd.active = false ∧
                              (∀ (loc : Locus),
                                  OGMR.ApiContract.locusSinkWrite resM.snd.snd loc =
                                    Except.error OGMR.ApiStatus.invalidState) ∧
                                ∀ (sid : Nat),
                                  ctx.nextScopeId ≤ sid →
                                    sid < resM.fst.nextScopeId →
                                      OGMR.ApiContract.AllRetiredScopeOpsRejected resM.fst
                                          sid ∧
                                        OGMR.ApiContract.AllRetiredScopeOpsRejected ctxG
                                            sid ∧
                                          OGMR.ApiContract.AllRetiredScopeOpsRejected
                                              ctxEnter2 sid ∧
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                              ctxExec2 sid) ∧
              have ctxA :=
                { contextId := ctx.contextId, world := ctx.world,
                  nextRunId := ctx.nextRunId, runs := ctx.runs,
                  activeCallbackRuns := runA :: ctx.activeCallbackRuns,
                  nextScopeId := ctx.nextScopeId, activeScopeIds := ctx.activeScopeIds };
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
                  (∀ (ch : OGMR.ChannelHandle),
                      ch.slotId ≠ 0 →
                        ch.contextId = ctx.contextId →
                          ch.runId = runA →
                            OGMR.ApiContract.ctxChannelWake ctxAB (some ch) =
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

#### Scoped Callback Token Firewall and Channel-Role Permissions

Every cell of OGMR's Scoped Callback Action Matrix is enforced unconditionally by the
`OpenScope`, `StepScope`, and `LocusSink` token state machine:

1. **Expired / Out-of-Scope Tokens (`active = false`)**: ALL six scoped actions unconditionally
   return `INVALID_STATE` without mutating state;
2. **Terminal `OUT(NONE)` Dissipation Sinks**: ALL five channel-scoped actions (`OpenScope.SetLocus`,
   `OpenScope.Close`, `StepScope.SetLocus`, `StepScope.AddMatch`, `StepScope.Close`) unconditionally
   return `INVALID_STATE`;
3. **`IN` Supply Channels**: permit `SetLocus` and `Close` during both open and step frames, and
   unconditionally reject `StepScope.AddMatch` with `INVALID_STATE`;
4. **`OUT(concept)` Action Channels**: permit `SetLocus` and `Close` during open and step frames,
   and permit `StepScope.AddMatch` iff `0 ≤ gain` (rejecting negative gains with `INVALID_ARGUMENT`);
5. **`LocusSink.Write`**: succeeds iff invoked inside an active `mergeLoci` frame (`active = true`).

*Primary Theorem: `OGMR.ApiContract.scoped_callback_firewall_exact`*

**Verified Properties (Lean 4 Theorems)**

- **Cross-Context Callback Token Isolation** (`OGMR.ApiContract.api_cross_context_token_isolation`): With distinct context IDs, all six operations reject retained tokens from the other
context with INVALID_STATE. Even a live frame with the same local scope ID remains unchanged.

<details>
<summary>Formal Lean 4 Proof (main theorem <code>OGMR.ApiContract.scoped_callback_firewall_exact</code> + 1 attached property theorem)</summary>

```lean
theorem OGMR.ApiContract.scoped_callback_firewall_exact :
  ∀ {Locus : Type},
    (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
        (st : OGMR.ApiContract.StepScopeToken Locus)
        (lt : OGMR.ApiContract.LocusSinkToken Locus) (loc : Locus) (g : Rat),
        ot.active = false →
          st.active = false →
            lt.active = false →
              OGMR.ApiContract.openScopeSetLocus ot loc =
                  Except.error OGMR.ApiStatus.invalidState ∧
                OGMR.ApiContract.openScopeClose ot =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  OGMR.ApiContract.stepScopeSetLocus st loc =
                      Except.error OGMR.ApiStatus.invalidState ∧
                    OGMR.ApiContract.stepScopeAddMatch st loc g =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.stepScopeClose st =
                          Except.error OGMR.ApiStatus.invalidState ∧
                        OGMR.ApiContract.locusSinkWrite lt loc =
                          Except.error OGMR.ApiStatus.invalidState) ∧
      (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
          (st : OGMR.ApiContract.StepScopeToken Locus) (loc : Locus) (g : Rat),
          ot.role = OGMR.ApiContract.CallbackChannelRole.outNone →
            st.role = OGMR.ApiContract.CallbackChannelRole.outNone →
              OGMR.ApiContract.openScopeSetLocus ot loc =
                  Except.error OGMR.ApiStatus.invalidState ∧
                OGMR.ApiContract.openScopeClose ot =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  OGMR.ApiContract.stepScopeSetLocus st loc =
                      Except.error OGMR.ApiStatus.invalidState ∧
                    OGMR.ApiContract.stepScopeAddMatch st loc g =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.stepScopeClose st =
                        Except.error OGMR.ApiStatus.invalidState) ∧
        (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
            (st : OGMR.ApiContract.StepScopeToken Locus) (loc : Locus) (g : Rat),
            ot.active = true →
              ot.role = OGMR.ApiContract.CallbackChannelRole.inCh →
                st.active = true →
                  st.role = OGMR.ApiContract.CallbackChannelRole.inCh →
                    OGMR.ApiContract.openScopeSetLocus ot loc =
                        Except.ok
                          { contextId := ot.contextId, active := ot.active,
                            role := ot.role, scopeId := ot.scopeId, locus := some loc,
                            shouldClose := ot.shouldClose } ∧
                      OGMR.ApiContract.openScopeClose ot =
                          Except.ok
                            { contextId := ot.contextId, active := ot.active,
                              role := ot.role, scopeId := ot.scopeId, locus := ot.locus,
                              shouldClose := true } ∧
                        OGMR.ApiContract.stepScopeSetLocus st loc =
                            Except.ok
                              { contextId := st.contextId, active := st.active,
                                role := st.role, scopeId := st.scopeId, locus := some loc,
                                matchReports := st.matchReports,
                                shouldClose := st.shouldClose } ∧
                          OGMR.ApiContract.stepScopeAddMatch st loc g =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            OGMR.ApiContract.stepScopeClose st =
                              Except.ok
                                { contextId := st.contextId, active := st.active,
                                  role := st.role, scopeId := st.scopeId,
                                  locus := st.locus, matchReports := st.matchReports,
                                  shouldClose := true }) ∧
          (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
              (st : OGMR.ApiContract.StepScopeToken Locus) (loc : Locus) (g : Rat),
              ot.active = true →
                ot.role = OGMR.ApiContract.CallbackChannelRole.outConcept →
                  st.active = true →
                    st.role = OGMR.ApiContract.CallbackChannelRole.outConcept →
                      OGMR.ApiContract.openScopeSetLocus ot loc =
                          Except.ok
                            { contextId := ot.contextId, active := ot.active,
                              role := ot.role, scopeId := ot.scopeId, locus := some loc,
                              shouldClose := ot.shouldClose } ∧
                        OGMR.ApiContract.openScopeClose ot =
                            Except.ok
                              { contextId := ot.contextId, active := ot.active,
                                role := ot.role, scopeId := ot.scopeId, locus := ot.locus,
                                shouldClose := true } ∧
                          OGMR.ApiContract.stepScopeSetLocus st loc =
                              Except.ok
                                { contextId := st.contextId, active := st.active,
                                  role := st.role, scopeId := st.scopeId,
                                  locus := some loc, matchReports := st.matchReports,
                                  shouldClose := st.shouldClose } ∧
                            OGMR.ApiContract.stepScopeClose st =
                                Except.ok
                                  { contextId := st.contextId, active := st.active,
                                    role := st.role, scopeId := st.scopeId,
                                    locus := st.locus, matchReports := st.matchReports,
                                    shouldClose := true } ∧
                              (g < 0 →
                                  OGMR.ApiContract.stepScopeAddMatch st loc g =
                                    Except.error OGMR.ApiStatus.invalidArgument) ∧
                                (¬g < 0 →
                                  OGMR.ApiContract.stepScopeAddMatch st loc g =
                                    Except.ok
                                      { contextId := st.contextId, active := st.active,
                                        role := st.role, scopeId := st.scopeId,
                                        locus := st.locus,
                                        matchReports :=
                                          st.matchReports ++
                                            [{ hitLocus := loc, gain := g }],
                                        shouldClose := st.shouldClose })) ∧
            ∀ (lt : OGMR.ApiContract.LocusSinkToken Locus) (loc : Locus),
              lt.active = true →
                OGMR.ApiContract.locusSinkWrite lt loc =
                  Except.ok
                    { contextId := lt.contextId, active := lt.active,
                      scopeId := lt.scopeId, written := some loc }
```

```lean
theorem OGMR.ApiContract.api_cross_context_token_isolation :
  ∀ {W Locus : Type} (a b : OGMR.ApiContract.MultiRunContext W Locus),
    a.contextId ≠ b.contextId →
      ∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
        (st : OGMR.ApiContract.StepScopeToken Locus)
        (mt : OGMR.ApiContract.MergeScopeToken Locus),
        ot.contextId = a.contextId →
          st.contextId = a.contextId →
            mt.contextId = a.contextId →
              ∀ (loc : Locus) (gain : Rat) (fs : OGMR.ApiContract.ScopeFrames Locus),
                OGMR.ApiContract.ctxOpenScopeSetLocus b ot loc =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  OGMR.ApiContract.ctxOpenScopeClose b ot =
                      Except.error OGMR.ApiStatus.invalidState ∧
                    OGMR.ApiContract.ctxStepScopeSetLocus b st loc =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.ctxStepScopeAddMatch b st loc gain =
                          Except.error OGMR.ApiStatus.invalidState ∧
                        OGMR.ApiContract.ctxStepScopeClose b st =
                            Except.error OGMR.ApiStatus.invalidState ∧
                          OGMR.ApiContract.ctxLocusSinkWrite b mt loc =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            OGMR.ApiContract.execCallbackProg
                                  (OGMR.ApiContract.CallbackProg.callOpenSetLocus
                                    (fun x => ot) fun x => loc)
                                  b fs =
                                (b, fs) ∧
                              OGMR.ApiContract.execCallbackProg
                                    (OGMR.ApiContract.CallbackProg.callOpenClose fun x =>
                                      ot)
                                    b fs =
                                  (b, fs) ∧
                                OGMR.ApiContract.execCallbackProg
                                      (OGMR.ApiContract.CallbackProg.callStepSetLocus
                                        (fun x => st) fun x => loc)
                                      b fs =
                                    (b, fs) ∧
                                  OGMR.ApiContract.execCallbackProg
                                        (OGMR.ApiContract.CallbackProg.callStepAddMatch
                                          (fun x => st) (fun x => loc) fun x => gain)
                                        b fs =
                                      (b, fs) ∧
                                    OGMR.ApiContract.execCallbackProg
                                          (OGMR.ApiContract.CallbackProg.callStepClose
                                            fun x => st)
                                          b fs =
                                        (b, fs) ∧
                                      OGMR.ApiContract.execCallbackProg
                                          (OGMR.ApiContract.CallbackProg.callLocusWrite
                                            (fun x => mt) fun x => loc)
                                          b fs =
                                        (b, fs)
```

</details>

#### Arena-Safe Closed and Terminal-Sink Channel Rejection

**Arena Lifetime (Host-Binding ABI Obligation) & `Channel.Wake` Guard Precedence**:
In concrete raw-pointer bindings, every `Channel` is allocated inside its owning `Run`'s arena so
closed channels and terminal `OUT(NONE)` sinks remain memory-valid until `Run.Release` (callers must
NOT dereference a `Channel` handle after its owning `Run` has been released). In the formal handle
model `ctxChannelWake`, error precedence is checked in strict order:
1. Sentinel `none` or `ch.slotId = 0` returns `INVALID_ARGUMENT`;
2. A foreign `contextId` returns `INVALID_STATE`.
3. Otherwise, if `ch.runId ∈ ctx.activeCallbackRuns`, returns `REENTRANT_CALL` *before* inspecting
   whether the owning `Run` or target channel is live/active/wakeable;
4. Otherwise (`ch.slotId ≠ 0` and `ch.runId ∉ ctx.activeCallbackRuns`), an absent/released `Run` ID,
   a non-`ACTIVE` `Run`, a closed channel, or a terminal `OUT(NONE)` sink returns `INVALID_STATE`.

*Primary Theorem: `OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState`*

**Verified Properties (Lean 4 Theorems)**

- **Concrete ChannelIdInv-Backed Rejection of Closed and OUT(NONE) Channels** (`OGMR.ApiContract.api_channelWake_rejects_closed_and_unhandled_concrete`): For any live `RunEntry e` whose `runId` is not reentrant, calling `ctxChannelWake` on any
closed `IN` channel, any closed `OUT(concept)` channel, or any terminal `OUT(NONE)` channel (open
or closed) stored inside `e` unconditionally returns `INVALID_STATE` via `ChannelIdInv`.
- **Foreign Channel Rejection** (`OGMR.ApiContract.ctxChannelWake_rejects_foreign_context`): A foreign handle with a nonzero slot cannot wake a channel or reveal a local run.

<details>
<summary>Formal Lean 4 Proof (main theorem <code>OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState</code> + 2 attached property theorems)</summary>

```lean
theorem OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState :
  ∀ {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    OGMR.ApiContract.ctxChannelWake ctx none =
        Except.error OGMR.ApiStatus.invalidArgument ∧
      (∀ (ch : OGMR.ChannelHandle),
          ch.slotId = 0 →
            OGMR.ApiContract.ctxChannelWake ctx (some ch) =
              Except.error OGMR.ApiStatus.invalidArgument) ∧
        (∀ (ch : OGMR.ChannelHandle),
            ch.slotId ≠ 0 →
              ch.contextId = ctx.contextId →
                ch.runId ∈ ctx.activeCallbackRuns →
                  OGMR.ApiContract.ctxChannelWake ctx (some ch) =
                    Except.error OGMR.ApiStatus.reentrantCall) ∧
          (∀ (ch : OGMR.ChannelHandle),
              ch.slotId ≠ 0 →
                ¬ch.runId ∈ ctx.activeCallbackRuns →
                  OGMR.ApiContract.ctxFindLiveRun ctx ch.runId = none →
                    OGMR.ApiContract.ctxChannelWake ctx (some ch) =
                      Except.error OGMR.ApiStatus.invalidState) ∧
            ∀ (ch : OGMR.ChannelHandle) (e : OGMR.ApiContract.RunEntry W Locus),
              ch.slotId ≠ 0 →
                ¬ch.runId ∈ ctx.activeCallbackRuns →
                  OGMR.ApiContract.ctxFindLiveRun ctx ch.runId = some e →
                    e.state.status ≠ OGMR.RunStatus.active ∨
                        OGMR.isOpenWakeTarget e.state ch.slotId = false →
                      OGMR.ApiContract.ctxChannelWake ctx (some ch) =
                        Except.error OGMR.ApiStatus.invalidState
```

```lean
theorem OGMR.ApiContract.api_channelWake_rejects_closed_and_unhandled_concrete :
  ∀ {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus)
    (e : OGMR.ApiContract.RunEntry W Locus),
    OGMR.ApiContract.ctxFindLiveRun ctx e.runId = some e →
      ¬e.runId ∈ ctx.activeCallbackRuns →
        (∀ (c : OGMR.InChState e.nM e.nCV Locus),
            c ∈ e.state.inChannels →
              c.closed = true →
                c.channelId ≠ 0 →
                  OGMR.ApiContract.ctxChannelWake ctx
                      (some (OGMR.mkCh ctx.contextId e.runId c.channelId)) =
                    Except.error OGMR.ApiStatus.invalidState) ∧
          (∀ (c : OGMR.OutChState e.nM e.nC e.nCV Locus),
              c ∈ e.state.outChannels →
                c.closed = true →
                  c.channelId ≠ 0 →
                    OGMR.ApiContract.ctxChannelWake ctx
                        (some (OGMR.mkCh ctx.contextId e.runId c.channelId)) =
                      Except.error OGMR.ApiStatus.invalidState) ∧
            ∀ (u : OGMR.UnhandledChState e.nM Locus),
              u ∈ e.state.unhandledChs →
                u.channelId ≠ 0 →
                  OGMR.ApiContract.ctxChannelWake ctx
                      (some (OGMR.mkCh ctx.contextId e.runId u.channelId)) =
                    Except.error OGMR.ApiStatus.invalidState
```

```lean
theorem OGMR.ApiContract.ctxChannelWake_rejects_foreign_context :
  ∀ {W L : Type} (ctx : OGMR.ApiContract.MultiRunContext W L) (ch : OGMR.ChannelHandle),
    ch.contextId ≠ ctx.contextId →
      ch.slotId ≠ 0 →
        OGMR.ApiContract.ctxChannelWake ctx (some ch) =
            Except.error OGMR.ApiStatus.invalidState ∧
          OGMR.ApiContract.ctxChannelGetRun ctx (some ch) = none
```

</details>

---

## 5. Language Binding Projection Rules

The Lean-declared, theorem-backed projection rules for concrete host-language bindings are listed below:

1. **Faithful Core Projection**: Preserve zero-callback `Run.Create`/`Release`, first-class arena-owned `Channel` identity, per-Run non-reentrancy, and all 8 abstract status outcomes. (`api_createRun_and_releaseRun_zero_callbacks`; `api_perRun_nonReentrancy_guard`; `api_channelGetRun_exact`)
2. **Strict Graph Orthogonality**: Never expose `Pattern` instance IDs, node IDs, or internal graph topology inside Adapter callbacks. (`authoring_builder_and_composition_sound`; TCB (Gate 4 (Host Conformance Suite)))
3. **Prove Before Extending**: Any new authoring builder, domain sugar, or loader MUST first prove lowering soundness via `extension_lowering_soundness` in `formal/OGMR/Interface/` before exposing public APIs. (`extension_lowering_soundness`)

> **Reference Binding & Deferred Non-Core Profiles**: See [c-api.md](c-api.md) for the authoritative reference native binary ABI projection. JSON interchange helpers and read-only Lexicon/Graph inspection queries remain deferred non-core profiles to be formalized in Lean once the Core stabilizes.

---

## 6. Audited Host-Interface TCB Boundary Inventory

> **Strict Zero-TCB Invariant in Tiers 0 & 1**: Tiers 0 and 1 contain zero explicit TCB obligations. The kernel checks the formal propositions of `@[ogmr_prop]` theorems under their stated hypotheses. The audit verifies references, tier provenance and axiom dependencies. It does not prove that every sentence or table covers all runtime behavior. Only the language-agnostic host interface (Tier 2) and concrete binding ABI (Tier 3) introduce the explicitly audited host/ABI obligations listed below.

| Affected Object / API | Host / ABI Boundary Obligation | Verification Gate |
|---|---|---|
| `Context` | Host memory allocator & thread-safe immutable handle sharing | Gate 4 (Host Conformance Suite) |
| `Lexicon`, `Pattern` | Atomic refcount & lock-free concurrent read sharing | Gate 4 (Host Conformance Suite) |
| `Graph` | Internal reference retention across arbitrary release orders | Gate 4 (Host Conformance Suite) |
| `Run`, `REENTRANT_CALL` | Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit | Gate 4 (Host Conformance Suite) |
| `Channel` | Raw handle arena memory validity until `Run.Release` and $O(1)$ direct owning-Run lookup | Gate 4 (Host Conformance Suite) |
| `OpenScope / StepScope / LocusSink` | Stack-frame host pointer/reference lifetime enforcement for scoped callback tokens | Gate 4 (Host Conformance Suite) |
| `INVALID_ARGUMENT` | NULL pointer & IEEE-754 `NaN`/`±INFINITY` input rejection | Gate 4 (Host Conformance Suite) |
| `OUT_OF_MEMORY` | Host allocator `malloc`/`realloc` failure returns `OUT_OF_MEMORY` cleanly | Gate 4 (Host Conformance Suite) |
| `StepScope.AddMatch` | IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT` | Gate 4 (Host Conformance Suite) |
| `BANDWIDTH_CLAMPED` | IEEE-754 `NaN` bandwidth sanitized to `0` | Gate 4 (Host Conformance Suite) |
| `SUPPLIED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` supply sanitized to `0` | Gate 4 (Host Conformance Suite) |
| `CONSUMED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` consumption sanitized to `0` | Gate 4 (Host Conformance Suite) |
| `BindingProjection.graphOrthogonality` | Concrete host-binding callback payloads omit Pattern instance IDs, node IDs, and internal graph topology | Gate 4 (Host Conformance Suite) |

---

*Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v0.9.0`). (Foundational Axioms Used: `propext`, `Classical.choice`, `Quot.sound`.)*
