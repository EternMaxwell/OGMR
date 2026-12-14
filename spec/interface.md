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

A single `Context` may host arbitrarily many concurrent `Run` instances sharing one mutable
host World $W$. Each `Run` owns an independent execution state, its own monotonic collision-free
`Channel` arena, and its own verified `RunInv`. Mutable operations on one `Run` never corrupt or
inspect the internal state of any other concurrent `Run`.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.ApiContract.MultiRunContext</code>)</summary>

```lean
structure OGMR.ApiContract.MultiRunContext {nM : Nat} {nC : Nat} {nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) (W : Type) (Locus : Type) where
  world : W
  nextRunId : Nat
  runs : List (OGMR.ApiContract.RunEntry cg Locus)
  inCallbackRunId : Option Nat
```

</details>

#### Zero-Callback Run Creation and Release

`Run.Create` and `Run.Release` NEVER invoke any Adapter callback (including `openChannel`,
`stepChannel`, `closeChannel`, `mergeLoci`, or `onDiagnostic`) and never dereference adapter context.
Automatic `IN` channels open deterministically on the first `Run.Step` call; callers wishing to
deliver explicit `CANCELLED` close callbacks prior to destruction must call `Run.Cancel` before
`Run.Release`. This eliminates constructor/destructor ordering bugs and use-after-free hazards.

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

Stepping or waking any active `Run` inside a multi-run `Context` preserves context-wide
invariants (`ContextInv`) and every `Run`'s `RunInv`, while leaving the state of every other
concurrent `Run` (`otherId ≠ targetRunId`) strictly untouched.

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

### Multi-Source Lexicon Import and Diamond Idempotency

Cross-domain Lexicon authoring composes independent Lexicons from the same Context by
importing them into a merged builder and adding bridge conversions:

- **Diamond Idempotency**: importing the same Lexicon (and therefore the same Context-unique
  Measure/Concept IDs) through multiple dependency branches is an exact idempotent merge;
- **Atomic Namespace Conflict Rejection**: distinct Context IDs colliding on the same UTF-8 name
  within the Measure namespace or within the Concept namespace fail atomically (`ALREADY_EXISTS`),
  leaving the builder unmodified;
- **Cross-Context Isolation**: importing a Lexicon from a different Context fails cleanly with
  `INVALID_ARGUMENT`.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.lexiconBuilderImport_diamond_idempotent</code>)</summary>

```lean
theorem OGMR.lexiconBuilderImport_diamond_idempotent :
  ∀ (dst base merged : OGMR.LexiconBuilderState),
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
            OGMR.lexiconBuilderImport merged base = Except.ok merged
```

</details>

### Modular Pattern and Composition Flattening Transparency

Reusable modular subgraphs (`Pattern`, permitting zero automatic `IN` entries) and
multi-instance `Composition`s are pure authoring-layer abstractions that flatten losslessly into
a single Core IR graph with zero runtime overhead and zero origin-ID leakage. Wrapping any
standalone Pattern in a single-instance wire-free Composition yields the identically equal Core IR
and identically equal `(world, run)` trajectories across every World, Adapter, configuration, and
execution schedule.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.composition_single_instance_runtime_equiv</code>)</summary>

```lean
theorem OGMR.composition_single_instance_runtime_equiv :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (p : OGMR.Pattern nM nC nV),
    OGMR.validateGraph clex p.toFlowGraph = true →
      ∀ {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
        (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
        (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
        have comp := { instances := [{ nV := nV, pattern := p }], wires := [] };
        ∀ (cg : OGMR.CoreGraph nM nC (2 * OGMR.compTotalNodes comp.instances)),
          OGMR.compileComposition clex comp = some cg →
            have rComp :=
              OGMR.runStepsCore clex cg adp cfg
                (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
            have rDir :=
              OGMR.runStepsCore clex (OGMR.lowerGraph clex p.toFlowGraph) adp cfg
                (OGMR.createRunCore (OGMR.lowerGraph clex p.toFlowGraph) w0 initLocus
                  sourceTag runId)
                schedule;
            rComp.world = rDir.world
```

</details>

### Extension and Sugar Lowering Soundness Contract

Any higher-level authoring abstraction, domain sugar, or future interchange loader that lowers an
external representation `ext` into a surface `FlowGraph` passing `validateGraph` automatically
inherits **all** Core IR structural invariants (`CoreGraphValid`, `CoreGraphWellTyped`) and all
runtime conservation and channel-slot invariants (`RunInv`, `ChannelIdInv`) across every World,
Adapter, configuration, and execution schedule — with zero origin-ID leakage and zero modifications
to the frozen mathematical core.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.extension_lowering_soundness</code>)</summary>

```lean
theorem OGMR.extension_lowering_soundness :
  ∀ {nM nC nV : Nat} {Ext : Type} (clex : OGMR.CompiledLexicon nM nC)
    (lowerExt : Ext → Option (OGMR.FlowGraph nM nC nV)) (ext : Ext)
    (g : OGMR.FlowGraph nM nC nV),
    lowerExt ext = some g →
      OGMR.validateGraph clex g = true →
        ∀ {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
          (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
          (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
          have cg := OGMR.lowerGraph clex g;
          have rFinal :=
            OGMR.runStepsCore clex cg adp cfg
              (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
          OGMR.CoreGraphValid cg ∧
            OGMR.CoreGraphWellTyped clex cg ∧
              OGMR.RunInv cg rFinal.run ∧ OGMR.ChannelIdInv rFinal.run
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

Non-reentrancy is enforced strictly per `Run`: invoking `Step`, `Cancel`, or `Wake` targeting
a `Run` that is currently executing an Adapter callback unconditionally returns `REENTRANT_CALL`
without mutating state. Concurrent calls targeting a **distinct** `Run` remain completely independent.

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

Because every `Channel` is allocated inside its owning `Run`'s arena, handles for closed
channels and terminal `OUT(NONE)` sinks remain memory-valid until `Run.Release`. Calling
`Channel.Wake` on a closed channel, a terminal `OUT(NONE)` sink, or a `Run` that is no longer
`ACTIVE` safely returns `INVALID_STATE` with zero use-after-free risk.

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
