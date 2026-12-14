# OGMR Abstract Interface and Extension Specification (v0.9.0)

> Tier 2 (Language-Agnostic Interface) — Object Model, Authoring Abstractions, Callback Firewall, and Extension Rules

This document specifies the **language-agnostic** OGMR interface contract guiding C11, C++23, Rust, Python, and future convenience/extension APIs.

For the concrete C11 header contract and 64-bit binary ABI projection, see [c-api.md](c-api.md).

## Table of Contents

- [1. Core Minimal Interface, Authoring Extensions, and Non-Core Profiles](#1-core-minimal-interface-authoring-extensions-and-non-core-profiles)
- [2. Abstract Object Model, Ownership, and Multi-Run Isolation](#2-abstract-object-model-ownership-and-multi-run-isolation)
- [3. Authoring Abstractions and Extension Lowering Soundness](#3-authoring-abstractions-and-extension-lowering-soundness)
- [4. Abstract Statuses, Callback Firewall, and Numeric Sanitization](#4-abstract-statuses-callback-firewall-and-numeric-sanitization)
- [5. Language Binding Projection Rules](#5-language-binding-projection-rules)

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

| Abstract Object | Profile | Lifetime & Concurrency Semantics |
|---|---|---|
| `Context` | Core | Owns allocator policy, `maxActivationsPerStep` / `quantumEpsilon` guards, and Context-global Measure/Concept ID namespaces. |
| `Lexicon` | Core | Immutable arbitrage-free vocabulary with canonical 4-tuple all-pairs conversion routes; lock-free concurrent read sharing. |
| `Graph` | Core | Immutable compiled Core IR graph ($\ge 1$ auto-`IN` entry); lock-free concurrent read sharing; internally retained by active Runs. |
| `Run` | Core | Single-owner mutable execution instance; zero-callback `Create`/`Release`; strict per-Run non-reentrancy. |
| `Channel` | Core | First-class arena-owned boundary identity owned by its `Run` (valid until `Run` release; $O(1)$ owning-Run lookup; no independent refcount). |
| `OpenScope / StepScope / LocusSink` | Core | Stack-frame-scoped non-owning tokens valid strictly during their enclosing Adapter callback invocation. |
| `Pattern` | Authoring | Immutable reusable pure subgraph $G = (V, E)$ permitting zero auto-`IN` entries; lock-free concurrent reads. |
| `Lexicon / Pattern / Composition Builders` | Authoring | Single-owner mutable staging builders left intact across `Build` calls; never shared concurrently without synchronization. |

### 2.2 Formal Object Model and Multi-Run Isolation Contracts

#### First-Class Arena-Owned Channel Handles

First-class opaque boundary channel identity (`none` / null sentinel denotes absence, with no
independent reference count). Every boundary channel is allocated inside its owning `Run` arena and
remains memory-valid until `Run.Release`. `GetRun` resolves the owning Run in $O(1)$, and handles
belonging to distinct concurrent Runs never collide even when local slot indices match.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.ChannelHandle</code>)</summary>

```lean
structure OGMR.ChannelHandle where
  runId : Nat
  slotId : Nat
```

</details>

#### Multi-Run Context and Concurrent Isolation

A single `Context` may host arbitrarily many heterogeneous concurrent `Run` instances
(with distinct Lexicons, Graphs, Adapters, and configurations) sharing one mutable host World $W$.
Each `Run` owns an independent execution state, its own monotonic collision-free `Channel` arena,
and its own verified `RunInv`. Mutable operations on one `Run` never corrupt or inspect the
internal state of any other concurrent `Run`.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.ApiContract.MultiRunContext</code>)</summary>

```lean
structure OGMR.ApiContract.MultiRunContext (W : Type) (Locus : Type) where
  world : W
  nextRunId : Nat
  runs : List (OGMR.ApiContract.RunEntry W Locus)
  activeCallbackRuns : List Nat
```

</details>

#### Zero-Callback Run Creation and Release

`Run.Create` and `Run.Release` NEVER invoke any Adapter callback (including `openChannel`,
`stepChannel`, `closeChannel`, `mergeLoci`, or `onDiagnostic`) and never mutate host World $W$.
Creating a heterogeneous `Run` allocates a fresh collision-free `runId` while preserving
`ContextInv`; releasing any `Run` (including sentinel `0` no-op) preserves `ContextInv` and leaves
all other concurrent Runs untouched. Automatic `IN` channels open deterministically on the first
`Run.Step` call; callers wishing explicit `CANCELLED` close callbacks must call `Run.Cancel` prior
to `Run.Release`.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks</code>)</summary>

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

</details>

#### Cross-Run State Isolation and Terminal-State Guards

Stepping, cancelling, or waking any active `Run` inside a heterogeneous multi-run `Context`
preserves context-wide invariants (`ContextInv`) and every `Run`'s `RunInv`, leaves the state of
every distinct concurrent `Run` (`otherId ≠ targetRunId`) strictly untouched, keeps `world`
unchanged on `Wake`, transitions `Run.GetState` to `CANCELLED` on `Cancel`, and rejects
`Step`/`Cancel` on any terminal (`FINISHED` / `CANCELLED`) Run with `INVALID_STATE`.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv</code>)</summary>

```lean
theorem OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv :
  ∀ {W Locus : Type},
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

</details>

---

## 3. Authoring Abstractions and Extension Lowering Soundness

Every authoring abstraction and future convenience API obeys one golden admission rule: **it must lower losslessly into a validated surface `FlowGraph` with zero origin-ID leakage, automatically inheriting all Tier 0 and Tier 1 conservation and safety invariants**.

### Parameter Ranges and Clamping

Concept parameter domains are closed, non-empty intervals $[\text{lo}, \text{hi}] \subseteq [-\infty, +\infty]$
allowing single-sided or double-sided unbounded endpoints (`none` denotes $-\infty$ on `lo` and $+\infty$
on `hi`). Whenever a graph node supplies finite parameter values, Core clamps each parameter into its
concept's validated `ParamRange` during graph compilation.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.ParamRange</code>)</summary>

```lean
structure OGMR.ParamRange where
  lo : Option Rat
  hi : Option Rat
```

</details>

### Multi-Source Lexicon Authoring, Diamond Import, and Build Soundness

Cross-domain Lexicon authoring composes independent Lexicons from the same Context via
`lexiconBuilderImport` and compiles them via `lexiconBuilderBuild`:

1. **Cross-Context Isolation**: importing a Lexicon from a different Context fails cleanly with
   `INVALID_ARGUMENT`;
2. **Atomic Namespace Conflict Rejection**: distinct Context IDs colliding on the same UTF-8 name
   within the Measure or Concept namespace fail atomically (`ALREADY_EXISTS`);
3. **Diamond Idempotency**: re-importing the same source Lexicon is an exact identity;
4. **Canonical Build Soundness**: `lexiconBuilderBuild` maps sparse Context `OgmrMeasureId`s
   strictly ascending into dense `Fin nM` (preserving 4th-key canonicality) and guarantees
   `ValidEdge` + Theorem 2 global no-arbitrage valuation `IsValidValuation`;
5. **Import/Declaration-Order Invariance**: permuting measure, concept, or conversion declaration
   order yields identical compiled symbol indices and identically equal canonical `ConvRoute`
   conversion routing tables (rates, retentions, hop counts, and exact directed edge sequences).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.lexiconBuilder_import_and_build_sound</code>)</summary>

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

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.authoring_builder_and_composition_sound</code>)</summary>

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
                ∀ {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus)
                  (cfg : OGMR.RunConfig) (w0 : W) (initLocus : Locus)
                  (sourceTag runId : Nat)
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

</details>

### Extension and Sugar Lowering Soundness Contract

Any higher-level authoring abstraction, domain sugar, or interchange loader compiled via
`compileExtension clex lowerExt` satisfies the complete **Extension Lowering Soundness Contract**:

1. **Non-Vacuous Lowering Witness**: `compileExtension clex lowerExt ext = some cg` holds iff
   `lowerExt ext = some g` for a validated `FlowGraph` with `cg = lowerGraph clex g`;
2. **Inherited Core IR, Conservation & Lyapunov Invariants**: `cg` automatically satisfies
   `CoreGraphValid`, `CoreGraphWellTyped`, and across every World, Adapter, configuration, and
   execution schedule, `RunInv`, `ChannelIdInv`, and the global thermodynamic `LedgerLyapunov` bound;
3. **Observational Equivalence**: any two extensions `ext₁, ext₂` lowering to the same `FlowGraph`
   (`lowerExt ext₁ = lowerExt ext₂`) compile to identically equal `CoreGraph`s and produce
   identically equal `(world, run)` trajectories.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.extension_lowering_soundness</code>)</summary>

```lean
theorem OGMR.extension_lowering_soundness :
  ∀ {nM nC nV : Nat} {Ext : Type} (clex : OGMR.CompiledLexicon nM nC)
    (lowerExt : Ext → Option (OGMR.FlowGraph nM nC nV)) {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (w0 : W) (initLocus : Locus)
    (sourceTag runId : Nat) (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
    (∀ (ext : Ext) (cg : OGMR.CoreGraph nM nC (2 * nV)),
        OGMR.compileExtension clex lowerExt ext = some cg →
          (∃ g,
              lowerExt ext = some g ∧
                OGMR.validateGraph clex g = true ∧ cg = OGMR.lowerGraph clex g) ∧
            OGMR.CoreGraphValid cg ∧
              OGMR.CoreGraphWellTyped clex cg ∧
                have rFinal :=
                  OGMR.runStepsCore clex cg adp cfg
                    (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
                OGMR.RunInv cg rFinal.run ∧
                  OGMR.ChannelIdInv rFinal.run ∧
                    OGMR.LedgerLyapunov (OGMR.bf clex.lexicon.converts nM)
                      rFinal.run.ledger) ∧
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

Every language binding exposing Adapter callbacks MUST enforce these abstract status codes, per-Run non-reentrancy guards, scoped callback permissions, the unrefusable `OUT(NONE)` firewall, and numeric sanitization.

### 4.1 Language-Agnostic Status Outcomes

| Status | Normative Semantics |
|---|---|
| `OK` | Operation succeeded. |
| `INVALID_ARGUMENT` | Missing required input, empty name, out-of-domain or non-finite scalar, $B \le 0$, negative/non-finite $\Delta\tau$, cross-Context asset, or sentinel-zero ID. |
| `INVALID_STATE` | Expired callback token, terminal `Run` (`FINISHED`/`CANCELLED`), closed `Channel`, or disallowed action on `IN` / terminal `OUT(NONE)`. |
| `VALIDATION_FAILED` | Lexicon arbitrage cycle, sub-Markovian weight sum $> 1$, unreachable measure conversion, non-contractive zero-latency cycle, or zero auto-`IN` entries. |
| `ALREADY_EXISTS` | Duplicate symbol name within a Lexicon namespace or conflicting distinct-ID name collision during atomic `Import`. |
| `REENTRANT_CALL` | Runtime control call (`Step`, `Cancel`, or `Wake`) targeting a `Run` currently executing an Adapter callback. |
| `NOT_FOUND` | Unknown non-zero Measure, Concept, Node, or Instance ID (or absent symbol in query extensions). |
| `OUT_OF_MEMORY` | Underlying memory allocator failed to satisfy an allocation request. |

### 4.2 Scoped Callback Action Permission Matrix

| Abstract Action | `IN` Channel | `OUT(concept)` Channel | Terminal `OUT(NONE)` | Out of Scope |
|---|---|---|---|---|
| `OpenScope.SetLocus` | Allowed | Allowed | `INVALID_STATE` | `INVALID_STATE` |
| `OpenScope.Close` | Allowed (closes `BY_WORLD`) | Allowed (skips step → `REST`) | `INVALID_STATE` | `INVALID_STATE` |
| `StepScope.SetLocus` | Allowed | Allowed | `INVALID_STATE` | `INVALID_STATE` |
| `StepScope.AddMatch` | `INVALID_STATE` | Allowed (finite gain $\ge 0$) | `INVALID_STATE` | `INVALID_STATE` |
| `StepScope.Close` | Allowed (closes `BY_WORLD`) | Allowed (unseals $q_{\text{after}}$) | `INVALID_STATE` | `INVALID_STATE` |
| `LocusSink.Write` | N/A (`mergeLoci` only) | N/A (`mergeLoci` only) | N/A (`mergeLoci` only) | `INVALID_STATE` |

### 4.3 Numeric Sanitization and Diagnostic Event Firewall

| External Input Source | Out-of-Range / Invalid Input | Mandatory Core Action | Diagnostic Event |
|---|---|---|---|
| `openChannel` effective bandwidth $B_{\text{eff}}$ | `NaN` or $< 0$ | Clamped to $0$ (auto-`IN` closes immediately with `BY_WORLD`) | `BANDWIDTH_CLAMPED` |
| `IN` `stepChannel` supplied amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite / $< 0 \to 0$; $> \text{budget} \to \text{budget}$ | `SUPPLIED_CLAMPED` |
| `OUT(concept)` `stepChannel` consumed amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite / $< 0 \to 0$; $> \text{budget} \to \text{budget}$ | `CONSUMED_CLAMPED` |
| Cumulative per-step `AddMatch` gains | $\sum g_k > 1$ within a step | Proportionally normalized to sum to $1$ preserving pairwise ratios | `MATCH_GAIN_CLAMPED` |
| Synchronous cascade / wave activations | Reaches `maxActivationsPerStep` | Remaining ready tokens and LIF nodes preserved intact for next step | `ACTIVATION_LIMIT_HIT` |

### 4.4 Formal Non-Reentrancy and Firewall Theorems

#### Per-Run Non-Reentrancy Guard

Non-reentrancy is enforced dynamically per `Run` via a callback call stack (`activeCallbackRuns`
managed by `withCallbackGuard`):

1. **Arbitrary nesting depth (including `A → B → A`)**: for **any** Run `targetId` currently on the
   active callback stack (`targetId ∈ ctx.activeCallbackRuns`, whether at the top of the stack or
   underneath nested callbacks of other Runs), invoking `Step` (unconditionally for ALL `dTau`,
   taking precedence over `dTau < 0`), `Cancel`, or `Wake` targeting `targetId` returns
   `REENTRANT_CALL` without mutating state, and `ctxReleaseRun` on `targetId` is guarded as a
   no-op while it remains on the callback stack;
2. **Cross-Run independence**: any distinct Run `otherId ∉ ctx.activeCallbackRuns` is NOT blocked
   by `REENTRANT_CALL` and remains independently controllable;
3. **Exact stack restoration**: exiting `withCallbackGuard` unconditionally restores the enclosing
   `activeCallbackRuns` stack.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.ApiContract.api_perRun_nonReentrancy_guard</code>)</summary>

```lean
theorem OGMR.ApiContract.api_perRun_nonReentrancy_guard :
  ∀ {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus) (activeRunId : Nat)
    (body :
      OGMR.ApiContract.MultiRunContext W Locus →
        OGMR.ApiContract.MultiRunContext W Locus),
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
                    ch.runId = targetId →
                      OGMR.ApiContract.ctxChannelWake ctx (some ch) =
                        Except.error OGMR.ApiStatus.reentrantCall) ∧
                OGMR.ApiContract.ctxReleaseRun ctx targetId = ctx) ∧
      (∀ (otherRunId : Nat),
          have ctxNested :=
            { world := ctx.world, nextRunId := ctx.nextRunId, runs := ctx.runs,
              activeCallbackRuns := otherRunId :: activeRunId :: ctx.activeCallbackRuns };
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

</details>

#### Status Validation and Terminal-Run Rejection

Runtime entry points enforce strict status discrimination before mutating any state or invoking
any Adapter callback:

- Passing an invalid time increment ($\Delta\tau < 0$ or non-finite scalar) to `Step`,
  or passing a null / foreign handle to `Wake`, returns `INVALID_ARGUMENT`.
- Calling `Step`, `Cancel`, or `Wake` on a Run that has already reached
  `FINISHED` or `CANCELLED` returns `INVALID_STATE` with zero side effects.
- Calling `Wake` on an `ACTIVE` Run succeeds if and only if the target handle refers to
  an open `IN` or `OUT(concept)` channel; otherwise it returns `INVALID_STATE`.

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
          (vr.run.status ≠ OGMR.RunStatus.active →
              (∀ (dTau : Rat),
                  0 ≤ dTau →
                    OGMR.stepRunChecked clex cg adp cfg vr dTau =
                      Except.error OGMR.ApiStatus.invalidState) ∧
                OGMR.cancelRunChecked cg adp vr =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  ∀ (ch : OGMR.ChannelHandle),
                    ch.slotId ≠ 0 →
                      ch.runId = vr.run.runId →
                        OGMR.wakeChannelChecked vr (some ch) =
                          Except.error OGMR.ApiStatus.invalidState) ∧
            OGMR.wakeChannelChecked vr none =
                Except.error OGMR.ApiStatus.invalidArgument ∧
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

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.ApiContract.scoped_callback_firewall_exact</code>)</summary>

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
                          { active := ot.active, role := ot.role, locus := some loc,
                            shouldClose := ot.shouldClose } ∧
                      OGMR.ApiContract.openScopeClose ot =
                          Except.ok
                            { active := ot.active, role := ot.role, locus := ot.locus,
                              shouldClose := true } ∧
                        OGMR.ApiContract.stepScopeSetLocus st loc =
                            Except.ok
                              { active := st.active, role := st.role, locus := some loc,
                                matchReports := st.matchReports,
                                shouldClose := st.shouldClose } ∧
                          OGMR.ApiContract.stepScopeAddMatch st loc g =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            OGMR.ApiContract.stepScopeClose st =
                              Except.ok
                                { active := st.active, role := st.role, locus := st.locus,
                                  matchReports := st.matchReports,
                                  shouldClose := true }) ∧
          (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
              (st : OGMR.ApiContract.StepScopeToken Locus) (loc : Locus) (g : Rat),
              ot.active = true →
                ot.role = OGMR.ApiContract.CallbackChannelRole.outConcept →
                  st.active = true →
                    st.role = OGMR.ApiContract.CallbackChannelRole.outConcept →
                      OGMR.ApiContract.openScopeSetLocus ot loc =
                          Except.ok
                            { active := ot.active, role := ot.role, locus := some loc,
                              shouldClose := ot.shouldClose } ∧
                        OGMR.ApiContract.openScopeClose ot =
                            Except.ok
                              { active := ot.active, role := ot.role, locus := ot.locus,
                                shouldClose := true } ∧
                          OGMR.ApiContract.stepScopeSetLocus st loc =
                              Except.ok
                                { active := st.active, role := st.role, locus := some loc,
                                  matchReports := st.matchReports,
                                  shouldClose := st.shouldClose } ∧
                            OGMR.ApiContract.stepScopeClose st =
                                Except.ok
                                  { active := st.active, role := st.role,
                                    locus := st.locus, matchReports := st.matchReports,
                                    shouldClose := true } ∧
                              (g < 0 →
                                  OGMR.ApiContract.stepScopeAddMatch st loc g =
                                    Except.error OGMR.ApiStatus.invalidArgument) ∧
                                (¬g < 0 →
                                  OGMR.ApiContract.stepScopeAddMatch st loc g =
                                    Except.ok
                                      { active := st.active, role := st.role,
                                        locus := st.locus,
                                        matchReports :=
                                          st.matchReports ++
                                            [{ hitLocus := loc, gain := g }],
                                        shouldClose := st.shouldClose })) ∧
            ∀ (lt : OGMR.ApiContract.LocusSinkToken Locus) (loc : Locus),
              lt.active = true →
                OGMR.ApiContract.locusSinkWrite lt loc =
                  Except.ok { active := lt.active, written := some loc }
```

</details>

#### Arena-Safe Closed and Terminal-Sink Channel Rejection

**Arena Lifetime (Host-Binding ABI Obligation) & `Channel.Wake` Guard Precedence**:
In concrete raw-pointer bindings, every `Channel` is allocated inside its owning `Run`'s arena so
closed channels and terminal `OUT(NONE)` sinks remain memory-valid until `Run.Release` (callers must
NOT dereference a `Channel` handle after its owning `Run` has been released). In the formal handle
model `ctxChannelWake`, error precedence is checked in strict order:
1. Sentinel `none` or `ch.slotId = 0` returns `INVALID_ARGUMENT`;
2. Otherwise, if `ch.runId ∈ ctx.activeCallbackRuns`, returns `REENTRANT_CALL` *before* inspecting
   whether the owning `Run` or target channel is live/active/wakeable;
3. Otherwise (`ch.slotId ≠ 0` and `ch.runId ∉ ctx.activeCallbackRuns`), an absent/released `Run` ID,
   a non-`ACTIVE` `Run`, a closed channel, or a terminal `OUT(NONE)` sink returns `INVALID_STATE`.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState</code>)</summary>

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

</details>

#### Unrefusable Terminal Sink Callback Firewall

Terminal `OUT(NONE)` channels (`conceptId = none`) form an **unrefusable dissipation firewall**:
regardless of what raw bandwidth, amount, locus update, match reports, or close requests an Adapter
produces during `openChannel` or `stepChannel` on a terminal sink, the Core ignores them completely
and routes the full dissipated measure to `ledger.unhandled`. At the interface level, calling
`OpenScope.SetLocus`, `OpenScope.Close`, `StepScope.SetLocus`, `StepScope.AddMatch`,
`StepScope.Close`, or `Channel.Wake` on a terminal `OUT(NONE)` sink returns `INVALID_STATE`.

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

---

## 5. Language Binding Projection Rules

Every concrete host-language binding (C11, C++23, Rust, Python, etc.) MUST satisfy four projection rules:

1. **Faithful Core Projection**: Preserve zero-callback `Run.Create`/`Release`, first-class arena-owned `Channel` identity, per-Run non-reentrancy, and all 8 abstract status outcomes;
2. **Strict Graph Orthogonality**: Never expose `Pattern` instance IDs, node IDs, or internal graph topology inside Adapter callbacks;
3. **Prove Before Extending**: Any new authoring builder, domain sugar, or loader MUST first prove lowering soundness via `extension_lowering_soundness` in `formal/OGMR/Interface/` before exposing public APIs;
4. **Reference Binding**: See [c-api.md](c-api.md) for the authoritative C11 header & 64-bit binary ABI projection. JSON interchange helpers and read-only Lexicon/Graph inspection queries remain deferred non-core profiles to be formalized in Lean once the Core stabilizes.

---

*Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`). (Foundational Axioms Used: `propext`, `Classical.choice`, `Quot.sound`.)*
