import OGMR.Runtime.Adapter
import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems
import OGMR.Interface.Authoring
import OGMR.Spec.Attr

/-!
  # OGMR.Interface.ApiContract — Heterogeneous Multi-Execution `Context`, Reentrancy & Scoped Callback Tokens

  Formalizes the **Surface API & Multi-Execution Runtime Layer** of OGMR v1.0.0:
  1. **Heterogeneous Multi-Execution `MultiRunContext`**:
     Multiple live `Execution` instances (`runId = 1, 2, ...`, pairwise distinct via `ContextInv`),
     each binding its own independent `(nM, nC, nCV, CompiledLexicon, CoreGraph, Adapter, RunConfig,
     RunState)` and machine-checked `RunInv`. Each `Adapter` is stateless and immutable once bound
     at Execution creation; mutable host `World` state is passed per call into `Step` and `Cancel`.
  2. **Pure Value `ChannelId` (`Nat`, `0` = none)**:
     Boundary channels carry monotonic per-Execution value IDs (`1, 2, ...`; `0` denotes none) with
     no external channel handle or external wake control surface.
  3. **Dynamic Callback-Scoped Per-Execution Non-Reentrancy (`withCallbackGuard`)**:
     Entering a callback frame (`inChannelOpen`, `inChannelStep`, `inChannelClose`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`,
     `outChannelClose`, `classifyLocus`, `mergeLoci`, `diagnostic`, or `cancelResidual`) on Execution `A` pushes `A` onto
     `activeCallbackRuns` and restores the prior stack on exit; inside the frame, `Step` and
     `Cancel` targeting `A` return `.reentrantCall` (and `Release` on `A` is a no-op), while any
     distinct concurrent Execution `B ≠ A` remains unblocked and isolated.
  4. **Zero-Callback `Create / Release` Lifetime & `GetState`**:
     `ctxCreateRun` and `ctxReleaseRun` invoke no Adapter callbacks (`world` remains unchanged);
     `ctxRunGetState` returns `.finished` on sentinel `0` or released Executions and `e.state.status`
     on live Executions.
  5. **Scoped Callback Context State Machine (4 Scoped Handles, 11 Actions)**:
     Formalizes `OpenScopeToken` (`inChannelOpen` | `outChannelOpen`: `setBandwidth`, `setOutLocus`, `close`;
     never minted for `OUT(NONE)`), `InScopeToken` (`inChannelStep`: `supply`, `setOutLocus`, `close`),
     `OutScopeToken` (`outPulse` | `outStream` for `conceptId ≠ none`: `consume`, `addMatch`,
     `setOutLocus`, `close`, with `close` a pure no-op on `outPulse` and absent `none` for read-only
     `OUT(NONE)`), and `LocusSinkToken` (`mergeLoci`: `write`), proving every cell of the callback
     permission matrix, cross-Context rejection (`.invalidArgument`), and arbitrary-depth scope
     expiration (`.invalidState`).
-/

namespace OGMR.ApiContract

open OGMR

/-- One heterogeneous `Execution` slot managed inside a `MultiRunContext`, carrying its own compiled
    Lexicon, CoreGraph, stateless immutable Adapter, RunConfig, runtime state, and machine-checked
    `RunInv`. Mutable host World state `W` is passed per call on `Step` and `Cancel`. -/
structure RunEntry (W Locus : Type) where
  runId    : Nat
  nM       : Nat
  nC       : Nat
  nCV      : Nat
  clex     : CompiledLexicon nM nC
  cg       : CoreGraph nM nC nCV
  adp      : Adapter nM nC W Locus
  cfg      : RunConfig
  state    : RunState nM nC nCV Locus
  inv      : RunInv cg state
  released : Bool := false

/-- A `Context` hosts multiple concurrent `Execution` instances, each binding its own `Lexicon`,
`Graph`, stateless immutable `Adapter`, and step configuration. Callers pass live host world state
on every `Step` and `Cancel` call rather than storing it inside the `Adapter` or `Execution`. Each
`Execution` owns independent runtime state and a 1-based monotonic `ChannelId` sequence (`0` = none),
while the `Context` tracks the active callback stack and monotonic scope IDs across nested calls. -/
@[ogmr_def interfaceModel 10 iface_multirun "Multi-Execution Context and Concurrent Isolation"]
structure MultiRunContext (W Locus : Type) where
  contextId          : Nat := 0
  world              : W
  nextRunId          : Nat := 1
  runs               : List (RunEntry W Locus) := []
  activeCallbackRuns : List Nat := []
  nextScopeId        : Nat := 1
  activeScopeIds     : List Nat := []

/-- Context-level structural invariant: monotonic `nextRunId ≥ 1`, strictly distinct (`Nodup`) `runId`s,
    and monotonic `nextScopeId ≥ 1` bounding every currently live callback frame token ID. -/
def ContextInv {W Locus : Type} (ctx : MultiRunContext W Locus) : Prop :=
  1 ≤ ctx.nextRunId ∧
  (∀ e ∈ ctx.runs, 1 ≤ e.runId ∧ e.runId < ctx.nextRunId) ∧
  (ctx.runs.map RunEntry.runId).Nodup ∧
  1 ≤ ctx.nextScopeId ∧
  (∀ sid ∈ ctx.activeScopeIds, 1 ≤ sid ∧ sid < ctx.nextScopeId)

/-- Empty `MultiRunContext` initialized with host world `w0` and context identifier `ctxId`. -/
def ctxEmpty {W Locus : Type} (w0 : W) (ctxId : Nat := 0) : MultiRunContext W Locus :=
  { contextId := ctxId, world := w0, nextRunId := 1, runs := [], activeCallbackRuns := [], nextScopeId := 1, activeScopeIds := [] }

/-- `Execution.Create` formal mirror: allocates monotonic `runId`, binds heterogeneous
    `(clex, cg, adp, cfg)` with stateless immutable `adp`, and constructs initial `VerifiedRun`
    with ZERO Adapter callbacks (`world` untouched). -/
def ctxCreateRun {nM nC nCV : Nat} {W Locus : Type}
    (ctx : MultiRunContext W Locus)
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (initLocus : Locus) (sourceTag : Nat := 0) :
    MultiRunContext W Locus × Nat :=
  let rid := ctx.nextRunId
  let vr0 := createRunCore cg ctx.world initLocus sourceTag rid
  let entry : RunEntry W Locus :=
    { runId := rid
    , nM := nM
    , nC := nC
    , nCV := nCV
    , clex := clex
    , cg := cg
    , adp := adp
    , cfg := cfg
    , state := vr0.run
    , inv := vr0.inv
    , released := false }
  ({ ctx with nextRunId := rid + 1, runs := ctx.runs ++ [entry] }, rid)

/-- `Execution.Create` formal mirror over a unified `GraphAsset`:
    - When `asset.compiled = none` (0 automatic `IN` entries, reusable subgraph), rejects execution
      creation with `.validationFailed` without invoking any `Adapter` callbacks or mutating
      `MultiRunContext`;
    - When `asset.compiled = some cg`, delegates identically to `ctxCreateRun` with zero `Adapter`
      callbacks while preserving `ContextInv`. -/
def ctxCreateRunAsset {nM nC : Nat} {W Locus : Type}
    (ctx : MultiRunContext W Locus)
    (asset : GraphAsset nM nC)
    (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (initLocus : Locus) (sourceTag : Nat := 0) :
    Except ApiStatus (MultiRunContext W Locus × Nat) :=
  match asset.compiled with
  | none => .error .validationFailed
  | some cg => .ok (ctxCreateRun ctx asset.clex cg adp cfg initLocus sourceTag)

/-- Internal helper: locate a non-released `RunEntry` by `runId`. -/
def ctxFindLiveRun {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat) :
    Option (RunEntry W Locus) :=
  ctx.runs.find? (fun e => decide (e.runId = runId) && !e.released)

/-- `Execution.GetState` formal mirror: returns `.finished` on sentinel `0` or released/absent
    Executions, and exact `e.state.status` (`active` / `finished` / `cancelled`) on live Executions. -/
def ctxRunGetState {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat) : RunStatus :=
  if runId = 0 then .finished
  else match ctxFindLiveRun ctx runId with
    | none => .finished
    | some e => e.state.status

private def replaceRunEntry {W Locus : Type}
    (targetRunId : Nat) (upd : RunEntry W Locus → RunEntry W Locus) :
    List (RunEntry W Locus) → List (RunEntry W Locus)
  | [] => []
  | e :: es =>
    if e.runId = targetRunId then upd e :: es
    else e :: replaceRunEntry targetRunId upd es

private theorem replaceRunEntry_map_runId {W Locus : Type}
    (targetRunId : Nat) (upd : RunEntry W Locus → RunEntry W Locus)
    (hkeep : ∀ e, e.runId = targetRunId → (upd e).runId = e.runId) (es : List (RunEntry W Locus)) :
    (replaceRunEntry targetRunId upd es).map RunEntry.runId = es.map RunEntry.runId := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [replaceRunEntry]
    split
    · rename_i heq
      simp only [List.map_cons, hkeep e heq]
    · simp only [List.map_cons, ih]

private theorem replaceRunEntry_other_unchanged {W Locus : Type}
    (targetRunId : Nat) (upd : RunEntry W Locus → RunEntry W Locus)
    (hkeep : ∀ e, e.runId = targetRunId → (upd e).runId = e.runId)
    (es : List (RunEntry W Locus)) (otherId : Nat) (hne : otherId ≠ targetRunId) :
    (replaceRunEntry targetRunId upd es).find? (fun e => decide (e.runId = otherId) && !e.released) =
    es.find? (fun e => decide (e.runId = otherId) && !e.released) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [replaceRunEntry]
    split
    · rename_i heq
      have hne1 : e.runId ≠ otherId := fun h => hne (h.symm.trans heq)
      have hne2 : (upd e).runId ≠ otherId := by rw [hkeep e heq]; exact hne1
      simp only [List.find?_cons, decide_eq_false hne1, decide_eq_false hne2, Bool.false_and]
    · simp only [List.find?_cons]
      split
      · rfl
      · exact ih

private theorem replaceRunEntry_preserves_contextInv {W Locus : Type}
    (ctx : MultiRunContext W Locus) (w' : W) (targetRunId : Nat)
    (upd : RunEntry W Locus → RunEntry W Locus)
    (hkeep : ∀ e, e.runId = targetRunId → (upd e).runId = e.runId)
    (hinv : ContextInv ctx) :
    ContextInv { ctx with world := w', runs := replaceRunEntry targetRunId upd ctx.runs } := by
  have hmap := replaceRunEntry_map_runId targetRunId upd hkeep ctx.runs
  refine ⟨hinv.1, ?_, ?_, hinv.2.2.2.1, hinv.2.2.2.2⟩
  · intro e he
    have hmem : e.runId ∈ ctx.runs.map RunEntry.runId := by
      rw [← hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e0, he0, hid⟩
    rw [← hid]
    exact hinv.2.1 e0 he0
  · dsimp only; rw [hmap]; exact hinv.2.2.1

/-- Shared ordered guard for Execution-targeted control calls (`Execution.Step`, `Execution.Cancel`):
    1. Sentinel `runId = 0` → `.invalidArgument`
    2. `runId ∈ ctx.activeCallbackRuns` → `.reentrantCall` (checked BEFORE scalar/state checks)
    3. Optional extra argument validation (`extraInvalid = true`) → `.invalidArgument`
    4. Missing/released or non-`ACTIVE` Execution → `.invalidState`. -/
def checkRunControlGuard {W Locus : Type} (ctx : MultiRunContext W Locus)
    (runId : Nat) (extraInvalid : Bool := false) : Except ApiStatus (RunEntry W Locus) :=
  if runId = 0 then
    .error .invalidArgument
  else if runId ∈ ctx.activeCallbackRuns then
    .error .reentrantCall
  else if extraInvalid then
    .error .invalidArgument
  else
    match ctxFindLiveRun ctx runId with
    | none => .error .invalidState
    | some e =>
      if e.state.status ≠ .active then .error .invalidState
      else .ok e

/-- `Execution.Step` formal mirror inside heterogeneous `MultiRunContext`: passes per-call mutable
    `ctx.world` to the target Execution's immutable `(clex, cg, adp, cfg)` while enforcing strict
    per-Execution callback-stack non-reentrancy (prior to `dTau < 0`), argument validation, and
    terminal-state guards. -/
def ctxStepRun {W Locus : Type} [DecidableEq Locus]
    (ctx : MultiRunContext W Locus) (runId : Nat) (dTau : Rat) :
    Except ApiStatus (MultiRunContext W Locus) :=
  match checkRunControlGuard ctx runId (decide (dTau < 0)) with
  | .error st => .error st
  | .ok e =>
    let vr : VerifiedRun e.cg W Locus := { world := ctx.world, run := e.state, inv := e.inv }
    let vr' := stepRunCore e.clex e.cg e.adp e.cfg vr dTau
    .ok { ctx with world := vr'.world
                 , runs := replaceRunEntry runId
                     (fun _ => { e with state := vr'.run, inv := vr'.inv }) ctx.runs }

/-- `Execution.Cancel` formal mirror inside heterogeneous `MultiRunContext`: passes per-call mutable
    `ctx.world` to the target Execution's immutable `(cg, adp)` with strict per-Execution
    callback-stack non-reentrancy and terminal-state guards. -/
def ctxCancelRun {W Locus : Type}
    (ctx : MultiRunContext W Locus) (runId : Nat) :
    Except ApiStatus (MultiRunContext W Locus) :=
  match checkRunControlGuard ctx runId false with
  | .error st => .error st
  | .ok e =>
    let vr : VerifiedRun e.cg W Locus := { world := ctx.world, run := e.state, inv := e.inv }
    let vr' := cancelRunCore e.cg e.adp vr
    .ok { ctx with world := vr'.world
                 , runs := replaceRunEntry runId
                     (fun _ => { e with state := vr'.run, inv := vr'.inv }) ctx.runs }

/-- `Execution.Release` formal mirror: null-safe no-op if `runId = 0` or while
    `runId ∈ ctx.activeCallbackRuns` (preventing self-destruction inside an active callback stack);
    ZERO callbacks (`world` untouched). -/
def ctxReleaseRun {W Locus : Type}
    (ctx : MultiRunContext W Locus) (runId : Nat) : MultiRunContext W Locus :=
  if runId = 0 || runId ∈ ctx.activeCallbackRuns then ctx
  else { ctx with runs := replaceRunEntry runId (fun e => { e with released := true }) ctx.runs }

/-! ==========================================================================
    SECTION 1: MULTI-EXECUTION LIFETIME, GETSTATE, ISOLATION & CONTROL GUARDS
    ========================================================================== -/

theorem api_createRun_preserves_contextInv {nM nC nCV : Nat} {W Locus : Type}
    (ctx : MultiRunContext W Locus)
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (initLocus : Locus) (sourceTag : Nat)
    (hinv : ContextInv ctx) :
    ContextInv (ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).1 ∧
    (ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).2 = ctx.nextRunId := by
  unfold ctxCreateRun
  dsimp only
  refine ⟨⟨Nat.le_trans hinv.1 (Nat.le_succ _), ?_, ?_, hinv.2.2.2.1, hinv.2.2.2.2⟩, rfl⟩
  · intro e he
    rw [List.mem_append, List.mem_singleton] at he
    cases he with
    | inl h1 =>
      have hb := hinv.2.1 e h1
      exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩
    | inr h2 =>
      rw [h2]; exact ⟨hinv.1, Nat.lt_succ_self ctx.nextRunId⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hinv.2.2.1, List.nodup_cons.mpr ⟨(fun h => by cases h), List.Pairwise.nil⟩, ?_⟩
    intro a ha b hb heq
    simp only [List.mem_singleton] at hb
    subst hb heq
    rw [List.mem_map] at ha
    rcases ha with ⟨e0, he0, hid⟩
    have hlt := (hinv.2.1 e0 he0).2
    rw [hid] at hlt
    exact Nat.lt_irrefl _ hlt

theorem api_releaseRun_preserves_contextInv {W Locus : Type}
    (ctx : MultiRunContext W Locus) (runId : Nat) (hinv : ContextInv ctx) :
    ContextInv (ctxReleaseRun ctx runId) ∧
    (∀ otherId, otherId ≠ runId →
      ctxFindLiveRun (ctxReleaseRun ctx runId) otherId = ctxFindLiveRun ctx otherId) := by
  unfold ctxReleaseRun
  split
  · exact ⟨hinv, fun _ _ => rfl⟩
  · refine ⟨replaceRunEntry_preserves_contextInv ctx ctx.world runId
              (fun e => { e with released := true }) (fun _ _ => rfl) hinv, ?_⟩
    intro otherId hne
    exact replaceRunEntry_other_unchanged runId (fun e => { e with released := true })
      (fun _ _ => rfl) ctx.runs otherId hne

/-- `Execution.Create` and `Execution.Release` invoke zero `Adapter` callbacks (global or
specialized; see §3.3) and never modify host world state. Creation binds a validated stateless
`Adapter` (incomplete global callback sets or missing `IN` handlers fail `AdapterBuilder.Build`
with `VALIDATION_FAILED`) to a fresh execution ID; release (including sentinel `0` no-ops) leaves
all other concurrent Executions untouched. Automatic `IN` channels open on the first `Step`; hosts
that need `CANCELLED` close notifications or residual drains must call `Cancel` before `Release`. -/
@[ogmr_prop iface_multirun 10 "Zero-Callback Execution Creation and Release"]
theorem api_createRun_and_releaseRun_zero_callbacks {nM nC nCV : Nat} {W Locus : Type}
    (ctx : MultiRunContext W Locus)
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (initLocus : Locus) (sourceTag runId : Nat) (hinv : ContextInv ctx) :
    (ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).1.world = ctx.world ∧
    ContextInv (ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).1 ∧
    (ctxReleaseRun ctx runId).world = ctx.world ∧
    ContextInv (ctxReleaseRun ctx runId) := by
  refine ⟨rfl, (api_createRun_preserves_contextInv ctx clex cg adp cfg initLocus sourceTag hinv).1, ?_,
          (api_releaseRun_preserves_contextInv ctx runId hinv).1⟩
  unfold ctxReleaseRun
  split <;> rfl

/-- In the abstract multi-run model, `Execution.GetState` returns `FINISHED` for sentinel `0` or
any absent/released execution ID, and returns the current lifecycle state (`ACTIVE`, `FINISHED`,
or `CANCELLED`) for a live `Execution`. Concrete bindings must invalidate released handles rather
than dereferencing destroyed objects. -/
@[ogmr_prop iface_multirun 30 "Execution.GetState Semantics"]
theorem api_runGetState_exact {W Locus : Type} (ctx : MultiRunContext W Locus) :
    ctxRunGetState ctx 0 = .finished ∧
    (∀ rid, ctxFindLiveRun ctx rid = none → ctxRunGetState ctx rid = .finished) ∧
    (∀ rid e, rid ≠ 0 → ctxFindLiveRun ctx rid = some e → ctxRunGetState ctx rid = e.state.status) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro rid hnone
    unfold ctxRunGetState
    split
    · rfl
    · simp [hnone]
  · intro rid e hnz hsome
    unfold ctxRunGetState
    simp [hnz, hsome]

/-- `Execution.Create` requires an executable `Graph` with at least one automatic `IN` entry
(`entryCount >= 1`). Passing a reusable 0-entry `Graph` fails immediately with `VALIDATION_FAILED`
without invoking any `Adapter` callbacks or modifying `Context` state. For any `Graph` produced by
`GraphBuilder.Build`, zero-entry rejection holds if and only if `entryCount == 0`. -/
@[ogmr_prop iface_multirun 40 "Zero-Entry Graph Execution Guard"]
theorem api_createRun_rejects_zero_entry_graph {nM nC : Nat} {W Locus : Type}
    (ctx : MultiRunContext W Locus)
    (asset : GraphAsset nM nC)
    (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (initLocus : Locus) (sourceTag : Nat) (hinv : ContextInv ctx) :
    (asset.compiled = none →
      ctxCreateRunAsset ctx asset adp cfg initLocus sourceTag = .error .validationFailed) ∧
    (∀ cg : CoreGraph nM nC (2 * asset.nV), asset.compiled = some cg →
      let res := ctxCreateRun ctx asset.clex cg adp cfg initLocus sourceTag
      ctxCreateRunAsset ctx asset adp cfg initLocus sourceTag = .ok res ∧
      res.1.world = ctx.world ∧
      ContextInv res.1 ∧
      res.2 = ctx.nextRunId) ∧
    (∀ gb : GraphBuilderState nM nC, graphBuilderBuild gb = .ok asset →
      (asset.entryCount = 0 ↔
        ctxCreateRunAsset ctx asset adp cfg initLocus sourceTag = .error .validationFailed)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnone
    unfold ctxCreateRunAsset; simp [hnone]
  · intro cg hsome
    unfold ctxCreateRunAsset; rw [hsome]
    have hc := api_createRun_preserves_contextInv ctx asset.clex cg adp cfg initLocus sourceTag hinv
    exact ⟨rfl, rfl, hc.1, hc.2⟩
  · intro gb hbuild
    have hiff := ((graphBuilderBuild_sound gb).2 asset hbuild).2.2.2.2.2.2.1
    rw [← hiff]
    unfold ctxCreateRunAsset
    cases asset.compiled <;> simp

private theorem checkRunControlGuard_ok_find {W Locus : Type}
    (ctx : MultiRunContext W Locus) (runId : Nat) (dTauNeg : Bool) (e : RunEntry W Locus)
    (hok : checkRunControlGuard ctx runId dTauNeg = .ok e) :
    runId ≠ 0 ∧ ctxFindLiveRun ctx runId = some e ∧ e.state.status = .active := by
  unfold checkRunControlGuard at hok
  split at hok
  · cases hok
  · rename_i hnz
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · cases hfind : ctxFindLiveRun ctx runId with
        | none => simp [hfind] at hok
        | some e0 =>
          simp only [hfind] at hok
          split at hok
          · cases hok
          · rename_i hact_not
            injection hok with heq
            subst heq
            exact ⟨hnz, rfl, Classical.byContradiction hact_not⟩

theorem api_stepRun_isolates_other_runs {W Locus : Type} [DecidableEq Locus]
    (ctx ctx' : MultiRunContext W Locus) (runId : Nat) (dTau : Rat)
    (hinv : ContextInv ctx) (hok : ctxStepRun ctx runId dTau = .ok ctx') :
    ContextInv ctx' ∧
    ∀ otherId, otherId ≠ runId → ctxFindLiveRun ctx' otherId = ctxFindLiveRun ctx otherId := by
  unfold ctxStepRun at hok
  cases hgd : checkRunControlGuard ctx runId (decide (dTau < 0)) with
  | error s => rw [hgd] at hok; cases hok
  | ok e =>
    rw [hgd] at hok
    dsimp only at hok
    injection hok with hctx'
    subst hctx'
    have hfind := (checkRunControlGuard_ok_find ctx runId (decide (dTau < 0)) e hgd).2.1
    have he_id : e.runId = runId := by
      unfold ctxFindLiveRun at hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      exact hpred.1
    have hkeep : ∀ x : RunEntry W Locus, x.runId = runId →
        ({ e with state := (stepRunCore e.clex e.cg e.adp e.cfg { world := ctx.world, run := e.state, inv := e.inv } dTau).run
                , inv := (stepRunCore e.clex e.cg e.adp e.cfg { world := ctx.world, run := e.state, inv := e.inv } dTau).inv } : RunEntry W Locus).runId = x.runId :=
      fun _ hx => he_id.trans hx.symm
    refine ⟨replaceRunEntry_preserves_contextInv ctx _ runId _ hkeep hinv, ?_⟩
    intro otherId hne
    exact replaceRunEntry_other_unchanged runId _ hkeep ctx.runs otherId hne

theorem api_cancelRun_isolates_other_runs {W Locus : Type}
    (ctx ctx' : MultiRunContext W Locus) (runId : Nat)
    (hinv : ContextInv ctx) (hok : ctxCancelRun ctx runId = .ok ctx') :
    ContextInv ctx' ∧
    (∀ otherId, otherId ≠ runId → ctxFindLiveRun ctx' otherId = ctxFindLiveRun ctx otherId) ∧
    ctxRunGetState ctx' runId = .cancelled := by
  unfold ctxCancelRun at hok
  cases hgd : checkRunControlGuard ctx runId false with
  | error s => rw [hgd] at hok; cases hok
  | ok e =>
    rw [hgd] at hok
    dsimp only at hok
    injection hok with hctx'
    subst hctx'
    have hfind_act := checkRunControlGuard_ok_find ctx runId false e hgd
    have hnz := hfind_act.1
    have hfind := hfind_act.2.1
    have hact := hfind_act.2.2
    have he_id : e.runId = runId := by
      unfold ctxFindLiveRun at hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      exact hpred.1
    have he_not_rel : e.released = false := by
      unfold ctxFindLiveRun at hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
      exact hpred.2
    let vr' := cancelRunCore e.cg e.adp { world := ctx.world, run := e.state, inv := e.inv }
    let e' : RunEntry W Locus := { e with state := vr'.run, inv := vr'.inv }
    have hkeep : ∀ x : RunEntry W Locus, x.runId = runId → e'.runId = x.runId :=
      fun _ hx => he_id.trans hx.symm
    refine ⟨replaceRunEntry_preserves_contextInv ctx vr'.world runId (fun _ => e') hkeep hinv,
            fun otherId hne => replaceRunEntry_other_unchanged runId (fun _ => e') hkeep ctx.runs otherId hne, ?_⟩
    have hfind_gen : ∀ (es : List (RunEntry W Locus)),
        es.find? (fun x => decide (x.runId = runId) && !x.released) = some e →
        (replaceRunEntry runId (fun _ => e') es).find? (fun x => decide (x.runId = runId) && !x.released) = some e' := by
      intro es; induction es with
      | nil => intro hf; cases hf
      | cons x xs ih =>
        intro hf
        simp only [List.find?_cons] at hf
        simp only [replaceRunEntry]
        by_cases hxeq : x.runId = runId
        · simp only [hxeq, ↓reduceIte, List.find?_cons]
          have hpred' : (decide (e'.runId = runId) && !e'.released) = true := by
            simp [e', he_id, he_not_rel]
          simp [hpred']
        · simp only [hxeq, ↓reduceIte, List.find?_cons]
          simp [decide_eq_false hxeq] at hf ⊢
          exact ih hf
    have hfind' : ctxFindLiveRun { ctx with world := vr'.world, runs := replaceRunEntry runId (fun _ => e') ctx.runs } runId = some e' :=
      hfind_gen ctx.runs hfind
    unfold ctxRunGetState
    simp only [hnz, ↓reduceIte]
    rw [hfind']
    exact (engine_cancelRun_all_closed e.cg e.adp { world := ctx.world, run := e.state, inv := e.inv } hact).1

theorem api_stepRun_and_cancelRun_terminal_rejected {W Locus : Type} [DecidableEq Locus]
    (ctx : MultiRunContext W Locus) (runId : Nat) (dTau : Rat) (e : RunEntry W Locus)
    (hnz : runId ≠ 0) (hdt : ¬ dTau < 0) (hnre : runId ∉ ctx.activeCallbackRuns)
    (hfind : ctxFindLiveRun ctx runId = some e) (hterm : e.state.status ≠ .active) :
    ctxStepRun ctx runId dTau = .error .invalidState ∧
    ctxCancelRun ctx runId = .error .invalidState := by
  refine ⟨?_, ?_⟩
  · unfold ctxStepRun checkRunControlGuard
    simp [hnz, hdt, hnre, hfind, hterm]
  · unfold ctxCancelRun checkRunControlGuard
    simp [hnz, hnre, hfind, hterm]

/-- Stepping or cancelling an active `Execution` preserves all runtime conservation and structural
invariants across the `Context` while leaving every other concurrent `Execution` untouched, and
`Cancel` transitions `Execution.GetState` to `CANCELLED`. Calling `Step` or `Cancel` on a
terminal `Execution` (`FINISHED` or `CANCELLED`) returns `INVALID_STATE` (checked after
reentrancy and duration guards; see Control-Call Guard Precedence below). -/
@[ogmr_prop iface_multirun 20 "Cross-Execution State Isolation and Terminal-State Guards"]
theorem api_stepRun_preserves_all_runInv_and_contextInv {W Locus : Type} [DecidableEq Locus] :
    (∀ (ctx ctx' : MultiRunContext W Locus) (runId : Nat) (dTau : Rat),
      ContextInv ctx → ctxStepRun ctx runId dTau = .ok ctx' →
      ContextInv ctx' ∧
      ∀ otherId, otherId ≠ runId → ctxFindLiveRun ctx' otherId = ctxFindLiveRun ctx otherId) ∧
    (∀ (ctx ctx' : MultiRunContext W Locus) (runId : Nat),
      ContextInv ctx → ctxCancelRun ctx runId = .ok ctx' →
      ContextInv ctx' ∧
      (∀ otherId, otherId ≠ runId → ctxFindLiveRun ctx' otherId = ctxFindLiveRun ctx otherId) ∧
      ctxRunGetState ctx' runId = .cancelled) ∧
    (∀ (ctx : MultiRunContext W Locus) (runId : Nat) (dTau : Rat) (e : RunEntry W Locus),
      runId ≠ 0 → ¬ dTau < 0 → runId ∉ ctx.activeCallbackRuns →
      ctxFindLiveRun ctx runId = some e → e.state.status ≠ .active →
      ctxStepRun ctx runId dTau = .error .invalidState ∧
      ctxCancelRun ctx runId = .error .invalidState) :=
  ⟨api_stepRun_isolates_other_runs,
   api_cancelRun_isolates_other_runs,
   api_stepRun_and_cancelRun_terminal_rejected⟩

/-- Sentinel `0` returns `INVALID_ARGUMENT`. For non-zero execution IDs, `Step` and `Cancel`
evaluate guards in order: `REENTRANT_CALL` for active-callback reentry, `INVALID_ARGUMENT` for
a negative `Step` duration, and `INVALID_STATE` for an absent, released, or terminal `Execution`.
By contrast, unknown non-zero domain IDs in builder and inspection lookups return `NOT_FOUND`,
while out-of-range positional indices return `INVALID_ARGUMENT`. -/
@[ogmr_prop iface_multirun 50 "Control-Call Guard Precedence"]
theorem api_stepRun_cancelRun_guards_complete {W Locus : Type} [DecidableEq Locus]
    (ctx : MultiRunContext W Locus) :
    (∀ dTau : Rat, ctxStepRun ctx 0 dTau = .error .invalidArgument) ∧
    (ctxCancelRun ctx 0 = .error .invalidArgument) ∧
    (∀ (runId : Nat) (dTau : Rat), runId ≠ 0 → runId ∉ ctx.activeCallbackRuns → dTau < 0 →
      ctxStepRun ctx runId dTau = .error .invalidArgument) ∧
    (∀ (runId : Nat) (dTau : Rat), runId ≠ 0 → runId ∉ ctx.activeCallbackRuns → ¬ dTau < 0 →
      ctxFindLiveRun ctx runId = none →
      ctxStepRun ctx runId dTau = .error .invalidState ∧ ctxCancelRun ctx runId = .error .invalidState) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro dTau; rfl
  · intro runId dTau hnz hnre hneg
    unfold ctxStepRun checkRunControlGuard
    simp [hnz, hnre, hneg]
  · intro runId dTau hnz hnre hnn hnone
    refine ⟨?_, ?_⟩
    · unfold ctxStepRun checkRunControlGuard; simp [hnz, hnre, hnn, hnone]
    · unfold ctxCancelRun checkRunControlGuard; simp [hnz, hnre, hnone]

/-! ==========================================================================
    SECTION 2: SCOPED CALLBACK TOKEN STATE MACHINE (`interfaceFirewall 20`)
    ========================================================================== -/

/-- Callback origin of a stack-frame-scoped `OpenScopeToken` (`inChannelOpen` or `outChannelOpen`).
    Terminal `OUT(NONE)` dissipation never invokes `outChannelOpen` and never mints an `OpenScopeToken`. -/
inductive OpenScopeKind where
  | inChannelOpen
  | outChannelOpen
  deriving DecidableEq, Repr

/-- Callback origin of a stack-frame-scoped `OutScopeToken` (`outPulse` for `outChannelPulse`,
    `outStream` for `outChannelStream`). Minted only when `conceptId ≠ none`; read-only `OUT(NONE)`
    deliveries (`conceptId = none`) receive `none`. -/
inductive OutScopeKind where
  | outPulse
  | outStream
  deriving DecidableEq, Repr

/-- Stack-frame-scoped token passed to `inChannelOpen` and `outChannelOpen` (never minted for `OUT(NONE)`),
    tagged with `contextId` and a monotonic per-invocation `scopeId` so retained tokens cannot
    survive frame exit or alias later calls. Supports all three open actions (`setBandwidth`,
    `setOutLocus`, `close`). Effective bandwidth defaults to `.infinite`. -/
structure OpenScopeToken (Locus : Type) where
  contextId   : Nat := 0
  active      : Bool
  kind        : OpenScopeKind
  scopeId     : Nat := 0
  bandwidth   : Bandwidth Rat := .infinite
  outLocus    : Option Locus := none
  shouldClose : Bool := false
  deriving Repr

/-- Stack-frame-scoped token passed to `inChannelStep`, tagged with `contextId` and a monotonic
    per-invocation `scopeId` so retained tokens cannot survive frame exit or alias later calls.
    Supports all three `IN` step actions (`supply`, `setOutLocus`, `close`). -/
structure InScopeToken (Locus : Type) where
  contextId   : Nat := 0
  active      : Bool
  scopeId     : Nat := 0
  supply      : Rat := 0
  outLocus    : Option Locus := none
  shouldClose : Bool := false
  deriving Repr

/-- Stack-frame-scoped token passed to `outChannelPulse` and `outChannelStream` on `OUT(concept)` channels
    (`conceptId ≠ none`), tagged with `contextId` and a monotonic per-invocation `scopeId`.
    Read-only `OUT(NONE)` deliveries (`conceptId = none`) receive `none`. Supports all four
    output step actions (`consume`, `addMatch`, `setOutLocus`, `close`). -/
structure OutScopeToken (Locus : Type) where
  contextId    : Nat := 0
  active       : Bool
  kind         : OutScopeKind
  scopeId      : Nat := 0
  consumed     : Rat := 0
  outLocus     : Option Locus := none
  matchReports : List (MatchReport Locus) := []
  shouldClose  : Bool := false
  deriving Repr

/-- Stack-frame-scoped write sink passed to `mergeLoci`, tagged with `contextId` and a monotonic
    per-invocation `scopeId` so retained tokens cannot survive frame exit or alias later calls.
    Supports the single merge action (`write`). -/
structure LocusSinkToken (Locus : Type) where
  contextId : Nat := 0
  active    : Bool
  scopeId   : Nat := 0
  written   : Option Locus := none
  deriving DecidableEq, Repr

/-! ### 2.1 Local Scoped Token Operations (4 Handles, 11 Actions) -/

def openScopeSetBandwidth {Locus : Type} (tok : OpenScopeToken Locus) (bw : Bandwidth Rat) :
    Except ApiStatus (OpenScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with bandwidth := bw }

def openScopeSetOutLocus {Locus : Type} (tok : OpenScopeToken Locus) (loc : Locus) :
    Except ApiStatus (OpenScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with outLocus := some loc }

def openScopeClose {Locus : Type} (tok : OpenScopeToken Locus) :
    Except ApiStatus (OpenScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with shouldClose := true }

/-- Optional-token wrappers for `outChannelOpen`, where `OUT(NONE)` has no open token (`none`) and
    rejects all three open actions with `INVALID_ARGUMENT` (absent token), whereas an expired
    token (`some tok` with `active = false`) returns `INVALID_STATE`. -/
def openScopeSetBandwidthOpt {Locus : Type} (tokOpt : Option (OpenScopeToken Locus))
    (bw : Bandwidth Rat) : Except ApiStatus (OpenScopeToken Locus) :=
  match tokOpt with
  | none => .error .invalidArgument
  | some tok => openScopeSetBandwidth tok bw

def openScopeSetOutLocusOpt {Locus : Type} (tokOpt : Option (OpenScopeToken Locus))
    (loc : Locus) : Except ApiStatus (OpenScopeToken Locus) :=
  match tokOpt with
  | none => .error .invalidArgument
  | some tok => openScopeSetOutLocus tok loc

def openScopeCloseOpt {Locus : Type} (tokOpt : Option (OpenScopeToken Locus)) :
    Except ApiStatus (OpenScopeToken Locus) :=
  match tokOpt with
  | none => .error .invalidArgument
  | some tok => openScopeClose tok

def inScopeSupply {Locus : Type} (tok : InScopeToken Locus) (amount : Rat) :
    Except ApiStatus (InScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with supply := amount }

def inScopeSetOutLocus {Locus : Type} (tok : InScopeToken Locus) (loc : Locus) :
    Except ApiStatus (InScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with outLocus := some loc }

def inScopeClose {Locus : Type} (tok : InScopeToken Locus) :
    Except ApiStatus (InScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with shouldClose := true }

def outScopeConsume {Locus : Type} (tok : OutScopeToken Locus) (consumed : Rat) :
    Except ApiStatus (OutScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with consumed := consumed }

def outScopeAddMatch {Locus : Type} (tok : OutScopeToken Locus) (hitLocus : Locus) (gain : Rat) :
    Except ApiStatus (OutScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if gain < 0 then .error .invalidArgument
  else .ok { tok with matchReports := tok.matchReports ++ [{ hitLocus := hitLocus, gain := gain }] }

def outScopeSetOutLocus {Locus : Type} (tok : OutScopeToken Locus) (loc : Locus) :
    Except ApiStatus (OutScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with outLocus := some loc }

/-- On `outPulse`, `close` is a pure no-op returning `.ok` with token state unchanged (pulses
    always close with `DEPLETED`). On `outStream`, `close` sets `shouldClose = true` (`BY_WORLD`).
    Inactive tokens reject with `INVALID_STATE`. -/
def outScopeClose {Locus : Type} (tok : OutScopeToken Locus) :
    Except ApiStatus (OutScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else match tok.kind with
    | .outPulse  => .ok tok
    | .outStream => .ok { tok with shouldClose := true }

/-- Optional-token wrappers for `outChannelPulse` / `outChannelStream`, where read-only `OUT(NONE)`
    (`conceptId = none`) receives `none` and rejects all four output actions with `INVALID_ARGUMENT`
    (absent token), whereas an expired token (`some tok` with `active = false`) returns `INVALID_STATE`. -/
def outScopeConsumeOpt {Locus : Type} (tokOpt : Option (OutScopeToken Locus)) (consumed : Rat) :
    Except ApiStatus (OutScopeToken Locus) :=
  match tokOpt with
  | none => .error .invalidArgument
  | some tok => outScopeConsume tok consumed

def outScopeAddMatchOpt {Locus : Type} (tokOpt : Option (OutScopeToken Locus))
    (hitLocus : Locus) (gain : Rat) : Except ApiStatus (OutScopeToken Locus) :=
  match tokOpt with
  | none => .error .invalidArgument
  | some tok => outScopeAddMatch tok hitLocus gain

def outScopeSetOutLocusOpt {Locus : Type} (tokOpt : Option (OutScopeToken Locus)) (loc : Locus) :
    Except ApiStatus (OutScopeToken Locus) :=
  match tokOpt with
  | none => .error .invalidArgument
  | some tok => outScopeSetOutLocus tok loc

def outScopeCloseOpt {Locus : Type} (tokOpt : Option (OutScopeToken Locus)) :
    Except ApiStatus (OutScopeToken Locus) :=
  match tokOpt with
  | none => .error .invalidArgument
  | some tok => outScopeClose tok

def locusSinkWrite {Locus : Type} (tok : LocusSinkToken Locus) (loc : Locus) :
    Except ApiStatus (LocusSinkToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with written := some loc }

/-! ### 2.2 Unified Callback Frame Minting & Permission Matrix -/

/-- All eleven Adapter callback entry points, distinguishing `OUT(concept)` (`conceptId = some _`)
    from read-only `OUT(NONE)` (`conceptId = none`). -/
inductive AdapterCallbackFrame where
  | inChannelOpen
  | outChannelOpen (conceptId : Option Nat)
  | inChannelStep
  | outChannelPulse (conceptId : Option Nat)
  | outChannelStream (conceptId : Option Nat)
  | inChannelClose
  | outChannelClose
  | classifyLocus
  | mergeLoci
  | onDiagnostic
  | cancelResidual
  deriving DecidableEq, Repr

/-- The four non-owning stack-frame-scoped callback handles. -/
inductive ScopedHandle (Locus : Type) where
  | openScope (tok : OpenScopeToken Locus)
  | inScope   (tok : InScopeToken Locus)
  | outScope  (tok : OutScopeToken Locus)
  | locusSink (tok : LocusSinkToken Locus)
  deriving Repr

def ScopedHandle.contextId {Locus : Type} : ScopedHandle Locus → Nat
  | .openScope t => t.contextId
  | .inScope   t => t.contextId
  | .outScope  t => t.contextId
  | .locusSink t => t.contextId

def ScopedHandle.scopeId {Locus : Type} : ScopedHandle Locus → Nat
  | .openScope t => t.scopeId
  | .inScope   t => t.scopeId
  | .outScope  t => t.scopeId
  | .locusSink t => t.scopeId

def ScopedHandle.isActive {Locus : Type} : ScopedHandle Locus → Bool
  | .openScope t => t.active
  | .inScope   t => t.active
  | .outScope  t => t.active
  | .locusSink t => t.active

/-- All eleven scoped callback actions across the four scoped handles:
    - `OpenScope`: `openSetBandwidth`, `openSetOutLocus`, `openClose` (3)
    - `InScope`:   `inSupply`, `inSetOutLocus`, `inClose` (3)
    - `OutScope`:  `outConsume`, `outAddMatch`, `outSetOutLocus`, `outClose` (4)
    - `LocusSink`: `locusWrite` (1) -/
inductive ScopedActionCmd (Locus : Type) where
  | openSetBandwidth (bw : Bandwidth Rat)
  | openSetOutLocus  (loc : Locus)
  | openClose
  | inSupply         (amount : Rat)
  | inSetOutLocus    (loc : Locus)
  | inClose
  | outConsume       (consumed : Rat)
  | outAddMatch      (hitLocus : Locus) (gain : Rat)
  | outSetOutLocus   (loc : Locus)
  | outClose
  | locusWrite       (loc : Locus)
  deriving Repr

/-- Mint the stack-frame-scoped handle (if any) for an `AdapterCallbackFrame`.
    Read-only `OUT(NONE)` deliveries (`conceptId = none`) and read-only callbacks
    (`inChannelClose`, `outChannelClose`, `classifyLocus`, `diagnostic`, `cancelResidual`)
    receive `none`. -/
def mintFrameHandle {Locus : Type} (ctxId sid : Nat) :
    AdapterCallbackFrame → Option (ScopedHandle Locus)
  | .inChannelOpen              => some (.openScope { contextId := ctxId, active := true, kind := .inChannelOpen, scopeId := sid })
  | .outChannelOpen (some _)    => some (.openScope { contextId := ctxId, active := true, kind := .outChannelOpen, scopeId := sid })
  | .outChannelOpen none        => none
  | .inChannelStep              => some (.inScope { contextId := ctxId, active := true, scopeId := sid })
  | .outChannelPulse (some _)   => some (.outScope { contextId := ctxId, active := true, kind := .outPulse, scopeId := sid })
  | .outChannelStream (some _)  => some (.outScope { contextId := ctxId, active := true, kind := .outStream, scopeId := sid })
  | .outChannelPulse none       => none
  | .outChannelStream none      => none
  | .mergeLoci                  => some (.locusSink { contextId := ctxId, active := true, scopeId := sid })
  | .inChannelClose             => none
  | .outChannelClose            => none
  | .classifyLocus              => none
  | .onDiagnostic               => none
  | .cancelResidual             => none

/-- Apply any of the eleven scoped actions to an optional `ScopedHandle`. Returns
    `.error .invalidArgument` when no handle was supplied (`none`), and `.error .invalidState`
    when the supplied handle is inactive or does not match the action's role. -/
def applyScopedAction {Locus : Type} :
    Option (ScopedHandle Locus) → ScopedActionCmd Locus → Except ApiStatus (ScopedHandle Locus)
  | none,                  _                     => .error .invalidArgument
  | some (.openScope tok), .openSetBandwidth bw  => (openScopeSetBandwidth tok bw).map .openScope
  | some (.openScope tok), .openSetOutLocus loc  => (openScopeSetOutLocus tok loc).map .openScope
  | some (.openScope tok), .openClose            => (openScopeClose tok).map .openScope
  | some (.inScope tok),   .inSupply amt         => (inScopeSupply tok amt).map .inScope
  | some (.inScope tok),   .inSetOutLocus loc    => (inScopeSetOutLocus tok loc).map .inScope
  | some (.inScope tok),   .inClose              => (inScopeClose tok).map .inScope
  | some (.outScope tok),  .outConsume c         => (outScopeConsume tok c).map .outScope
  | some (.outScope tok),  .outAddMatch loc g    => (outScopeAddMatch tok loc g).map .outScope
  | some (.outScope tok),  .outSetOutLocus loc   => (outScopeSetOutLocus tok loc).map .outScope
  | some (.outScope tok),  .outClose             => (outScopeClose tok).map .outScope
  | some (.locusSink tok), .locusWrite loc       => (locusSinkWrite tok loc).map .locusSink
  | some _,                _                     => .error .invalidState

/-! ### 2.3 Context-Checked Scoped Operations (Cross-Context & Scope-Liveness Guards) -/

/-- Context-liveness-checked scoped operations enforcing:
    1. `!tok.active` → `.error .invalidState` (genuinely expired tokens return `INVALID_STATE`
       regardless of their former context),
    2. `tok.contextId ≠ ctx.contextId` → `.error .invalidArgument` (live foreign-owner rejection),
    3. `tok.scopeId ∉ ctx.activeScopeIds` → `.error .invalidState` (expired/escaped scope rejection,
       even for copies stashed in `world` with `active = true`),
    4. Otherwise delegates to the local token action. -/
def ctxOpenScopeSetBandwidth {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : OpenScopeToken Locus) (bw : Bandwidth Rat) : Except ApiStatus (OpenScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else openScopeSetBandwidth tok bw

def ctxOpenScopeSetOutLocus {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : OpenScopeToken Locus) (loc : Locus) : Except ApiStatus (OpenScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else openScopeSetOutLocus tok loc

def ctxOpenScopeClose {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : OpenScopeToken Locus) : Except ApiStatus (OpenScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else openScopeClose tok

def ctxInScopeSupply {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : InScopeToken Locus) (amount : Rat) : Except ApiStatus (InScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else inScopeSupply tok amount

def ctxInScopeSetOutLocus {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : InScopeToken Locus) (loc : Locus) : Except ApiStatus (InScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else inScopeSetOutLocus tok loc

def ctxInScopeClose {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : InScopeToken Locus) : Except ApiStatus (InScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else inScopeClose tok

def ctxOutScopeConsume {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : OutScopeToken Locus) (consumed : Rat) : Except ApiStatus (OutScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else outScopeConsume tok consumed

def ctxOutScopeAddMatch {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : OutScopeToken Locus) (hitLocus : Locus) (gain : Rat) :
    Except ApiStatus (OutScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else outScopeAddMatch tok hitLocus gain

def ctxOutScopeSetOutLocus {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : OutScopeToken Locus) (loc : Locus) : Except ApiStatus (OutScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else outScopeSetOutLocus tok loc

def ctxOutScopeClose {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : OutScopeToken Locus) : Except ApiStatus (OutScopeToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else outScopeClose tok

def ctxLocusSinkWrite {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : LocusSinkToken Locus) (loc : Locus) : Except ApiStatus (LocusSinkToken Locus) :=
  if !tok.active then .error .invalidState
  else if tok.contextId ≠ ctx.contextId then .error .invalidArgument
  else if tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else locusSinkWrite tok loc

/-- Context-checked unified dispatch across all four scoped handles and eleven actions:
    absent token (`none`) returns `INVALID_ARGUMENT`; expired token returns `INVALID_STATE`;
    live foreign-Context token returns `INVALID_ARGUMENT`. -/
def ctxApplyScopedAction {W Locus : Type} (ctx : MultiRunContext W Locus)
    (hOpt : Option (ScopedHandle Locus)) (cmd : ScopedActionCmd Locus) :
    Except ApiStatus (ScopedHandle Locus) :=
  match hOpt with
  | none => .error .invalidArgument
  | some h =>
    if !h.isActive then .error .invalidState
    else if h.contextId ≠ ctx.contextId then .error .invalidArgument
    else if h.scopeId ∉ ctx.activeScopeIds then .error .invalidState
    else applyScopedAction (some h) cmd

/-- The four scoped callback tokens (`OpenScope`, `InScope`, `OutScope`, and `LocusSink`) enforce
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
   requests `BY_WORLD` closure and unseals held measure. -/
@[ogmr_unit interfaceFirewall 20 iface_scoped_tokens "Scoped Callback Token Permissions"]
theorem scoped_callback_firewall_exact {Locus : Type} :
    -- (1) Inactive tokens (`active = false`) return `INVALID_STATE`; absent optional tokens (`none`) return `INVALID_ARGUMENT`
    (∀ (ot : OpenScopeToken Locus) (it : InScopeToken Locus)
       (ut : OutScopeToken Locus) (lt : LocusSinkToken Locus)
       (bw : Bandwidth Rat) (loc : Locus) (amt cons g : Rat) (cmd : ScopedActionCmd Locus),
      ot.active = false → it.active = false → ut.active = false → lt.active = false →
      openScopeSetBandwidth ot bw = .error .invalidState ∧
      openScopeSetOutLocus ot loc = .error .invalidState ∧
      openScopeClose ot = .error .invalidState ∧
      openScopeSetBandwidthOpt (none : Option (OpenScopeToken Locus)) bw = .error .invalidArgument ∧
      openScopeSetOutLocusOpt (none : Option (OpenScopeToken Locus)) loc = .error .invalidArgument ∧
      openScopeCloseOpt (none : Option (OpenScopeToken Locus)) = .error .invalidArgument ∧
      inScopeSupply it amt = .error .invalidState ∧
      inScopeSetOutLocus it loc = .error .invalidState ∧
      inScopeClose it = .error .invalidState ∧
      outScopeConsume ut cons = .error .invalidState ∧
      outScopeAddMatch ut loc g = .error .invalidState ∧
      outScopeSetOutLocus ut loc = .error .invalidState ∧
      outScopeClose ut = .error .invalidState ∧
      outScopeConsumeOpt (none : Option (OutScopeToken Locus)) cons = .error .invalidArgument ∧
      outScopeAddMatchOpt (none : Option (OutScopeToken Locus)) loc g = .error .invalidArgument ∧
      outScopeSetOutLocusOpt (none : Option (OutScopeToken Locus)) loc = .error .invalidArgument ∧
      outScopeCloseOpt (none : Option (OutScopeToken Locus)) = .error .invalidArgument ∧
      locusSinkWrite lt loc = .error .invalidState ∧
      applyScopedAction (none : Option (ScopedHandle Locus)) cmd = .error .invalidArgument) ∧
    -- (2) Read-only `OUT(NONE)` (`conceptId = none`) and read-only callbacks mint `none` and reject all 11 actions with `INVALID_ARGUMENT`
    (∀ (ctxId sid : Nat) (cmd : ScopedActionCmd Locus),
      mintFrameHandle (Locus := Locus) ctxId sid (.outChannelOpen none) = none ∧
      mintFrameHandle (Locus := Locus) ctxId sid (.outChannelPulse none) = none ∧
      mintFrameHandle (Locus := Locus) ctxId sid (.outChannelStream none) = none ∧
      mintFrameHandle (Locus := Locus) ctxId sid .inChannelClose = none ∧
      mintFrameHandle (Locus := Locus) ctxId sid .outChannelClose = none ∧
      mintFrameHandle (Locus := Locus) ctxId sid .classifyLocus = none ∧
      mintFrameHandle (Locus := Locus) ctxId sid .onDiagnostic = none ∧
      mintFrameHandle (Locus := Locus) ctxId sid .cancelResidual = none ∧
      applyScopedAction (mintFrameHandle (Locus := Locus) ctxId sid (.outChannelOpen none)) cmd = .error .invalidArgument ∧
      applyScopedAction (mintFrameHandle (Locus := Locus) ctxId sid (.outChannelPulse none)) cmd = .error .invalidArgument ∧
      applyScopedAction (mintFrameHandle (Locus := Locus) ctxId sid (.outChannelStream none)) cmd = .error .invalidArgument ∧
      applyScopedAction (mintFrameHandle (Locus := Locus) ctxId sid .inChannelClose) cmd = .error .invalidArgument ∧
      applyScopedAction (mintFrameHandle (Locus := Locus) ctxId sid .outChannelClose) cmd = .error .invalidArgument ∧
      applyScopedAction (mintFrameHandle (Locus := Locus) ctxId sid .classifyLocus) cmd = .error .invalidArgument ∧
      applyScopedAction (mintFrameHandle (Locus := Locus) ctxId sid .onDiagnostic) cmd = .error .invalidArgument ∧
      applyScopedAction (mintFrameHandle (Locus := Locus) ctxId sid .cancelResidual) cmd = .error .invalidArgument) ∧
    -- (3) Active `OpenScope` (`inChannelOpen` / `outChannelOpen (some c)`): permits 3 open actions, rejects all 8 others
    (∀ (ot : OpenScopeToken Locus) (ctxId sid c : Nat)
       (bw : Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
      ot.active = true →
      openScopeSetBandwidth ot bw = .ok { ot with bandwidth := bw } ∧
      openScopeSetOutLocus ot loc = .ok { ot with outLocus := some loc } ∧
      openScopeClose ot = .ok { ot with shouldClose := true } ∧
      (∀ fr ∈ ([AdapterCallbackFrame.inChannelOpen, AdapterCallbackFrame.outChannelOpen (some c)] : List AdapterCallbackFrame),
        let h := mintFrameHandle (Locus := Locus) ctxId sid fr
        let kind : OpenScopeKind := match fr with | .inChannelOpen => .inChannelOpen | _ => .outChannelOpen
        let base : OpenScopeToken Locus := { contextId := ctxId, active := true, kind := kind, scopeId := sid }
        applyScopedAction h (.openSetBandwidth bw) = .ok (.openScope { base with bandwidth := bw }) ∧
        applyScopedAction h (.openSetOutLocus loc) = .ok (.openScope { base with outLocus := some loc }) ∧
        applyScopedAction h .openClose = .ok (.openScope { base with shouldClose := true }) ∧
        applyScopedAction h (.inSupply amt) = .error .invalidState ∧
        applyScopedAction h (.inSetOutLocus loc) = .error .invalidState ∧
        applyScopedAction h .inClose = .error .invalidState ∧
        applyScopedAction h (.outConsume cons) = .error .invalidState ∧
        applyScopedAction h (.outAddMatch loc g) = .error .invalidState ∧
        applyScopedAction h (.outSetOutLocus loc) = .error .invalidState ∧
        applyScopedAction h .outClose = .error .invalidState ∧
        applyScopedAction h (.locusWrite loc) = .error .invalidState)) ∧
    -- (4) Active `InScope` (`inChannelStep`): permits 3 input actions, rejects all 8 others
    (∀ (it : InScopeToken Locus) (ctxId sid : Nat)
       (bw : Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
      it.active = true →
      let h := mintFrameHandle (Locus := Locus) ctxId sid .inChannelStep
      let base : InScopeToken Locus := { contextId := ctxId, active := true, scopeId := sid }
      inScopeSupply it amt = .ok { it with supply := amt } ∧
      inScopeSetOutLocus it loc = .ok { it with outLocus := some loc } ∧
      inScopeClose it = .ok { it with shouldClose := true } ∧
      applyScopedAction h (.inSupply amt) = .ok (.inScope { base with supply := amt }) ∧
      applyScopedAction h (.inSetOutLocus loc) = .ok (.inScope { base with outLocus := some loc }) ∧
      applyScopedAction h .inClose = .ok (.inScope { base with shouldClose := true }) ∧
      applyScopedAction h (.openSetBandwidth bw) = .error .invalidState ∧
      applyScopedAction h (.openSetOutLocus loc) = .error .invalidState ∧
      applyScopedAction h .openClose = .error .invalidState ∧
      applyScopedAction h (.outConsume cons) = .error .invalidState ∧
      applyScopedAction h (.outAddMatch loc g) = .error .invalidState ∧
      applyScopedAction h (.outSetOutLocus loc) = .error .invalidState ∧
      applyScopedAction h .outClose = .error .invalidState ∧
      applyScopedAction h (.locusWrite loc) = .error .invalidState) ∧
    -- (5) Active `OutScope` on `outChannelPulse` (`outPulse`, `conceptId = some c`):
    --     permits Consume / SetOutLocus / AddMatch (iff `0 ≤ g`), `Close` is a pure no-op returning `.ok`,
    --     and all 7 other actions return `INVALID_STATE`
    (∀ (ut : OutScopeToken Locus) (ctxId sid c : Nat)
       (bw : Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
      ut.active = true → ut.kind = .outPulse →
      let h := mintFrameHandle (Locus := Locus) ctxId sid (.outChannelPulse (some c))
      let base : OutScopeToken Locus := { contextId := ctxId, active := true, kind := .outPulse, scopeId := sid }
      outScopeConsume ut cons = .ok { ut with consumed := cons } ∧
      outScopeSetOutLocus ut loc = .ok { ut with outLocus := some loc } ∧
      outScopeClose ut = .ok ut ∧
      (g < 0 → outScopeAddMatch ut loc g = .error .invalidArgument) ∧
      (¬ g < 0 → outScopeAddMatch ut loc g = .ok { ut with matchReports := ut.matchReports ++ [{ hitLocus := loc, gain := g }] }) ∧
      applyScopedAction h (.outConsume cons) = .ok (.outScope { base with consumed := cons }) ∧
      applyScopedAction h (.outSetOutLocus loc) = .ok (.outScope { base with outLocus := some loc }) ∧
      applyScopedAction h .outClose = .ok (.outScope base) ∧
      (g < 0 → applyScopedAction h (.outAddMatch loc g) = .error .invalidArgument) ∧
      (¬ g < 0 → applyScopedAction h (.outAddMatch loc g) = .ok (.outScope { base with matchReports := [{ hitLocus := loc, gain := g }] })) ∧
      applyScopedAction h (.openSetBandwidth bw) = .error .invalidState ∧
      applyScopedAction h (.openSetOutLocus loc) = .error .invalidState ∧
      applyScopedAction h .openClose = .error .invalidState ∧
      applyScopedAction h (.inSupply amt) = .error .invalidState ∧
      applyScopedAction h (.inSetOutLocus loc) = .error .invalidState ∧
      applyScopedAction h .inClose = .error .invalidState ∧
      applyScopedAction h (.locusWrite loc) = .error .invalidState) ∧
    -- (6) Active `OutScope` on `outChannelStream` (`outStream`, `conceptId = some c`):
    --     permits Consume / SetOutLocus / AddMatch (iff `0 ≤ g`) / Close (`shouldClose = true`),
    --     and all 7 other actions return `INVALID_STATE`
    (∀ (ut : OutScopeToken Locus) (ctxId sid c : Nat)
       (bw : Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
      ut.active = true → ut.kind = .outStream →
      let h := mintFrameHandle (Locus := Locus) ctxId sid (.outChannelStream (some c))
      let base : OutScopeToken Locus := { contextId := ctxId, active := true, kind := .outStream, scopeId := sid }
      outScopeConsume ut cons = .ok { ut with consumed := cons } ∧
      outScopeSetOutLocus ut loc = .ok { ut with outLocus := some loc } ∧
      outScopeClose ut = .ok { ut with shouldClose := true } ∧
      (g < 0 → outScopeAddMatch ut loc g = .error .invalidArgument) ∧
      (¬ g < 0 → outScopeAddMatch ut loc g = .ok { ut with matchReports := ut.matchReports ++ [{ hitLocus := loc, gain := g }] }) ∧
      applyScopedAction h (.outConsume cons) = .ok (.outScope { base with consumed := cons }) ∧
      applyScopedAction h (.outSetOutLocus loc) = .ok (.outScope { base with outLocus := some loc }) ∧
      applyScopedAction h .outClose = .ok (.outScope { base with shouldClose := true }) ∧
      (g < 0 → applyScopedAction h (.outAddMatch loc g) = .error .invalidArgument) ∧
      (¬ g < 0 → applyScopedAction h (.outAddMatch loc g) = .ok (.outScope { base with matchReports := [{ hitLocus := loc, gain := g }] })) ∧
      applyScopedAction h (.openSetBandwidth bw) = .error .invalidState ∧
      applyScopedAction h (.openSetOutLocus loc) = .error .invalidState ∧
      applyScopedAction h .openClose = .error .invalidState ∧
      applyScopedAction h (.inSupply amt) = .error .invalidState ∧
      applyScopedAction h (.inSetOutLocus loc) = .error .invalidState ∧
      applyScopedAction h .inClose = .error .invalidState ∧
      applyScopedAction h (.locusWrite loc) = .error .invalidState) ∧
    -- (7) Active `LocusSink` (`mergeLoci`): permits `Write`, rejects all 10 other actions
    (∀ (lt : LocusSinkToken Locus) (ctxId sid : Nat)
       (bw : Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
      lt.active = true →
      let h := mintFrameHandle (Locus := Locus) ctxId sid .mergeLoci
      let base : LocusSinkToken Locus := { contextId := ctxId, active := true, scopeId := sid }
      locusSinkWrite lt loc = .ok { lt with written := some loc } ∧
      applyScopedAction h (.locusWrite loc) = .ok (.locusSink { base with written := some loc }) ∧
      applyScopedAction h (.openSetBandwidth bw) = .error .invalidState ∧
      applyScopedAction h (.openSetOutLocus loc) = .error .invalidState ∧
      applyScopedAction h .openClose = .error .invalidState ∧
      applyScopedAction h (.inSupply amt) = .error .invalidState ∧
      applyScopedAction h (.inSetOutLocus loc) = .error .invalidState ∧
      applyScopedAction h .inClose = .error .invalidState ∧
      applyScopedAction h (.outConsume cons) = .error .invalidState ∧
      applyScopedAction h (.outAddMatch loc g) = .error .invalidState ∧
      applyScopedAction h (.outSetOutLocus loc) = .error .invalidState ∧
      applyScopedAction h .outClose = .error .invalidState) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ot it ut lt bw loc amt cons g cmd hot hit hut hlt
    simp [openScopeSetBandwidth, openScopeSetOutLocus, openScopeClose,
          openScopeSetBandwidthOpt, openScopeSetOutLocusOpt, openScopeCloseOpt,
          inScopeSupply, inScopeSetOutLocus, inScopeClose,
          outScopeConsume, outScopeAddMatch, outScopeSetOutLocus, outScopeClose,
          outScopeConsumeOpt, outScopeAddMatchOpt, outScopeSetOutLocusOpt, outScopeCloseOpt,
          locusSinkWrite, applyScopedAction, hot, hit, hut, hlt]
  · intro ctxId sid cmd
    simp [mintFrameHandle, applyScopedAction]
  · intro ot ctxId sid c bw loc amt cons g hot
    refine ⟨by simp [openScopeSetBandwidth, hot],
            by simp [openScopeSetOutLocus, hot],
            by simp [openScopeClose, hot], ?_⟩
    intro fr hfr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfr
    rcases hfr with rfl | rfl <;>
      simp [mintFrameHandle, applyScopedAction, openScopeSetBandwidth, openScopeSetOutLocus, openScopeClose, Except.map]
  · intro it ctxId sid bw loc amt cons g hit
    simp [mintFrameHandle, applyScopedAction, inScopeSupply, inScopeSetOutLocus, inScopeClose, Except.map, hit]
  · intro ut ctxId sid c bw loc amt cons g hua huk
    refine ⟨by simp [outScopeConsume, hua],
            by simp [outScopeSetOutLocus, hua],
            by simp [outScopeClose, hua, huk],
            fun hneg => by simp [outScopeAddMatch, hua, hneg],
            fun hnn => by simp [outScopeAddMatch, hua, hnn],
            by simp [mintFrameHandle, applyScopedAction, outScopeConsume, Except.map],
            by simp [mintFrameHandle, applyScopedAction, outScopeSetOutLocus, Except.map],
            by simp [mintFrameHandle, applyScopedAction, outScopeClose, Except.map],
            fun hneg => by simp [mintFrameHandle, applyScopedAction, outScopeAddMatch, Except.map, hneg],
            fun hnn => by simp [mintFrameHandle, applyScopedAction, outScopeAddMatch, Except.map, hnn],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction]⟩
  · intro ut ctxId sid c bw loc amt cons g hua huk
    refine ⟨by simp [outScopeConsume, hua],
            by simp [outScopeSetOutLocus, hua],
            by simp [outScopeClose, hua, huk],
            fun hneg => by simp [outScopeAddMatch, hua, hneg],
            fun hnn => by simp [outScopeAddMatch, hua, hnn],
            by simp [mintFrameHandle, applyScopedAction, outScopeConsume, Except.map],
            by simp [mintFrameHandle, applyScopedAction, outScopeSetOutLocus, Except.map],
            by simp [mintFrameHandle, applyScopedAction, outScopeClose, Except.map],
            fun hneg => by simp [mintFrameHandle, applyScopedAction, outScopeAddMatch, Except.map, hneg],
            fun hnn => by simp [mintFrameHandle, applyScopedAction, outScopeAddMatch, Except.map, hnn],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction],
            by simp [mintFrameHandle, applyScopedAction]⟩
  · intro lt ctxId sid bw loc amt cons g hlt
    simp [mintFrameHandle, applyScopedAction, locusSinkWrite, Except.map, hlt]

/-! ==========================================================================
    SECTION 3: STRUCTURED GUARDED CALLBACK DISPATCH & NESTED SCOPE MONOTONICITY
    ========================================================================== -/

/-- Live stack-frame token records indexed by monotonic `scopeId` across all four scoped handle types. -/
structure ScopeFrames (Locus : Type) where
  openFrames      : List (Nat × OpenScopeToken Locus) := []
  inFrames        : List (Nat × InScopeToken Locus) := []
  outFrames       : List (Nat × OutScopeToken Locus) := []
  locusSinkFrames : List (Nat × LocusSinkToken Locus) := []

private def updateFrameById {α : Type} (sid : Nat) (f : α → Except ApiStatus α) :
    List (Nat × α) → List (Nat × α)
  | [] => []
  | (k, v) :: rest =>
    if k = sid then (k, (f v).toOption.getD v) :: rest
    else (k, v) :: updateFrameById sid f rest

/-- Structured, arbitrarily nestable host callback program over a `MultiRunContext`.
    Callbacks may mutate host `world` (including stashing copies of active tokens), invoke
    context-checked scoped token operations across all four scoped handles and eleven actions,
    and invoke arbitrarily nested `inChannelOpen`/`outChannelOpen`/`inChannelStep`/`outChannelPulse`/`outChannelStream`/`mergeLoci`
    callback frames, while structurally preventing any rollback of `MultiRunContext.nextScopeId`
    or forgery of `activeScopeIds`. -/
inductive CallbackProg (W Locus : Type) where
  | noop
  | updateWorld (f : W → W)
  | seq (p1 p2 : CallbackProg W Locus)
  -- OpenScope actions (3)
  | callOpenSetBandwidth (getTok : W → OpenScopeToken Locus) (getBw : W → Bandwidth Rat)
  | callOpenSetOutLocus  (getTok : W → OpenScopeToken Locus) (getLoc : W → Locus)
  | callOpenClose        (getTok : W → OpenScopeToken Locus)
  -- InScope actions (3)
  | callInSupply         (getTok : W → InScopeToken Locus) (getAmt : W → Rat)
  | callInSetOutLocus    (getTok : W → InScopeToken Locus) (getLoc : W → Locus)
  | callInClose          (getTok : W → InScopeToken Locus)
  -- OutScope actions (4)
  | callOutConsume       (getTok : W → OutScopeToken Locus) (getCons : W → Rat)
  | callOutAddMatch      (getTok : W → OutScopeToken Locus) (getLoc : W → Locus) (getGain : W → Rat)
  | callOutSetOutLocus   (getTok : W → OutScopeToken Locus) (getLoc : W → Locus)
  | callOutClose         (getTok : W → OutScopeToken Locus)
  -- LocusSink action (1)
  | callLocusWrite       (getTok : W → LocusSinkToken Locus) (getLoc : W → Locus)
  -- Nested callback frames
  | nestedOpenIn (runId : Nat)
      (onEnter : W → OpenScopeToken Locus → W) (body : CallbackProg W Locus)
      (onExit : W → OpenReply Locus → W)
  | nestedOpenOut (runId : Nat) (conceptId : Option Nat)
      (onEnter : W → Option (OpenScopeToken Locus) → W) (body : CallbackProg W Locus)
      (onExit : W → OpenReply Locus → W)
  | nestedInStep (runId : Nat)
      (onEnter : W → InScopeToken Locus → W) (body : CallbackProg W Locus)
      (onExit : W → InStepReply Locus → W)
  | nestedOutStep (runId : Nat) (kind : OutScopeKind) (conceptId : Option Nat)
      (onEnter : W → Option (OutScopeToken Locus) → W) (body : CallbackProg W Locus)
      (onExit : W → OutStepReply Locus → W)
  | nestedMerge (runId : Nat)
      (onEnter : W → LocusSinkToken Locus → W) (body : CallbackProg W Locus)
      (onExit : W → Option Locus → W)

/-- Canonical callback-frame entry state used by `execCallbackProg` and all five guarded dispatch
    frames (`dispatchOpenInFrame`, `dispatchOpenOutFrame`, `dispatchInStepFrame`,
    `dispatchOutStepFrame`, `dispatchMergeFrame`): pushes `runId` onto `activeCallbackRuns`,
    advances monotonic `nextScopeId`, and pushes the fresh `scopeId` onto `activeScopeIds`
    whenever `pushScope = true` (omitted on read-only `OUT(NONE)` deliveries). -/
def enterScopeFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (w' : W) (runId : Nat)
    (pushScope : Bool := true) : MultiRunContext W Locus :=
  { ctx with
    world              := w'
    activeCallbackRuns := runId :: ctx.activeCallbackRuns
    nextScopeId        := ctx.nextScopeId + 1
    activeScopeIds     := if pushScope then ctx.nextScopeId :: ctx.activeScopeIds else ctx.activeScopeIds }

private def restoreScopeFrame {W Locus : Type} (ctx ctxOut : MultiRunContext W Locus) (w' : W) :
    MultiRunContext W Locus :=
  { ctxOut with
    world              := w'
    activeCallbackRuns := ctx.activeCallbackRuns
    activeScopeIds     := ctx.activeScopeIds }

/-- Execute a `CallbackProg` while monotonically threading `nextScopeId` and scoping
    `activeCallbackRuns`, `activeScopeIds`, and live `ScopeFrames` across arbitrary nesting depth. -/
def execCallbackProg {W Locus : Type} :
    CallbackProg W Locus → MultiRunContext W Locus → ScopeFrames Locus →
    MultiRunContext W Locus × ScopeFrames Locus
  | .noop, ctx, frames => (ctx, frames)
  | .updateWorld f, ctx, frames => ({ ctx with world := f ctx.world }, frames)
  | .seq p1 p2, ctx, frames =>
    let (ctx1, frames1) := execCallbackProg p1 ctx frames
    execCallbackProg p2 ctx1 frames1
  | .callOpenSetBandwidth getTok getBw, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with openFrames := updateFrameById tok.scopeId (fun t => openScopeSetBandwidth t (getBw ctx.world)) frames.openFrames })
    else (ctx, frames)
  | .callOpenSetOutLocus getTok getLoc, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with openFrames := updateFrameById tok.scopeId (fun t => openScopeSetOutLocus t (getLoc ctx.world)) frames.openFrames })
    else (ctx, frames)
  | .callOpenClose getTok, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with openFrames := updateFrameById tok.scopeId openScopeClose frames.openFrames })
    else (ctx, frames)
  | .callInSupply getTok getAmt, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with inFrames := updateFrameById tok.scopeId (fun t => inScopeSupply t (getAmt ctx.world)) frames.inFrames })
    else (ctx, frames)
  | .callInSetOutLocus getTok getLoc, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with inFrames := updateFrameById tok.scopeId (fun t => inScopeSetOutLocus t (getLoc ctx.world)) frames.inFrames })
    else (ctx, frames)
  | .callInClose getTok, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with inFrames := updateFrameById tok.scopeId inScopeClose frames.inFrames })
    else (ctx, frames)
  | .callOutConsume getTok getCons, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with outFrames := updateFrameById tok.scopeId (fun t => outScopeConsume t (getCons ctx.world)) frames.outFrames })
    else (ctx, frames)
  | .callOutAddMatch getTok getLoc getGain, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with outFrames := updateFrameById tok.scopeId (fun t => outScopeAddMatch t (getLoc ctx.world) (getGain ctx.world)) frames.outFrames })
    else (ctx, frames)
  | .callOutSetOutLocus getTok getLoc, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with outFrames := updateFrameById tok.scopeId (fun t => outScopeSetOutLocus t (getLoc ctx.world)) frames.outFrames })
    else (ctx, frames)
  | .callOutClose getTok, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with outFrames := updateFrameById tok.scopeId outScopeClose frames.outFrames })
    else (ctx, frames)
  | .callLocusWrite getTok getLoc, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with locusSinkFrames := updateFrameById tok.scopeId (fun t => locusSinkWrite t (getLoc ctx.world)) frames.locusSinkFrames })
    else (ctx, frames)
  | .nestedOpenIn runId onEnter body onExit, ctx, frames =>
    let sid := ctx.nextScopeId
    let tokIn : OpenScopeToken Locus :=
      { contextId := ctx.contextId, active := true, kind := .inChannelOpen, scopeId := sid }
    let (ctxOut, framesOut) := execCallbackProg body (enterScopeFrame ctx (onEnter ctx.world tokIn) runId true)
      { frames with openFrames := (sid, tokIn) :: frames.openFrames }
    let tokOut := ((framesOut.openFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
    let reply : OpenReply Locus :=
      { bandwidth := tokOut.bandwidth, newOutLocus := tokOut.outLocus, shouldClose := tokOut.shouldClose }
    (restoreScopeFrame ctx ctxOut (onExit ctxOut.world reply),
     { framesOut with openFrames := framesOut.openFrames.filter (fun p => p.1 != sid) })
  | .nestedOpenOut runId conceptId onEnter body onExit, ctx, frames =>
    let sid := ctx.nextScopeId
    match conceptId with
    | none =>
      let (ctxOut, framesOut) := execCallbackProg body (enterScopeFrame ctx (onEnter ctx.world none) runId false) frames
      (restoreScopeFrame ctx ctxOut (onExit ctxOut.world {}), framesOut)
    | some _ =>
      let tokIn : OpenScopeToken Locus :=
        { contextId := ctx.contextId, active := true, kind := .outChannelOpen, scopeId := sid }
      let (ctxOut, framesOut) := execCallbackProg body (enterScopeFrame ctx (onEnter ctx.world (some tokIn)) runId true)
        { frames with openFrames := (sid, tokIn) :: frames.openFrames }
      let tokOut := ((framesOut.openFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
      let reply : OpenReply Locus :=
        { bandwidth := tokOut.bandwidth, newOutLocus := tokOut.outLocus, shouldClose := tokOut.shouldClose }
      (restoreScopeFrame ctx ctxOut (onExit ctxOut.world reply),
       { framesOut with openFrames := framesOut.openFrames.filter (fun p => p.1 != sid) })
  | .nestedInStep runId onEnter body onExit, ctx, frames =>
    let sid := ctx.nextScopeId
    let tokIn : InScopeToken Locus :=
      { contextId := ctx.contextId, active := true, scopeId := sid }
    let (ctxOut, framesOut) := execCallbackProg body (enterScopeFrame ctx (onEnter ctx.world tokIn) runId true)
      { frames with inFrames := (sid, tokIn) :: frames.inFrames }
    let tokOut := ((framesOut.inFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
    let reply : InStepReply Locus :=
      { supply := tokOut.supply, newOutLocus := tokOut.outLocus, shouldClose := tokOut.shouldClose }
    (restoreScopeFrame ctx ctxOut (onExit ctxOut.world reply),
     { framesOut with inFrames := framesOut.inFrames.filter (fun p => p.1 != sid) })
  | .nestedOutStep runId kind conceptId onEnter body onExit, ctx, frames =>
    let sid := ctx.nextScopeId
    match conceptId with
    | none =>
      let (ctxOut, framesOut) := execCallbackProg body (enterScopeFrame ctx (onEnter ctx.world none) runId false) frames
      (restoreScopeFrame ctx ctxOut (onExit ctxOut.world {}), framesOut)
    | some _ =>
      let tokIn : OutScopeToken Locus :=
        { contextId := ctx.contextId, active := true, kind := kind, scopeId := sid }
      let (ctxOut, framesOut) := execCallbackProg body (enterScopeFrame ctx (onEnter ctx.world (some tokIn)) runId true)
        { frames with outFrames := (sid, tokIn) :: frames.outFrames }
      let tokOut := ((framesOut.outFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
      let reply : OutStepReply Locus :=
        { consumed := tokOut.consumed, newOutLocus := tokOut.outLocus
        , matchList := tokOut.matchReports, shouldClose := tokOut.shouldClose }
      (restoreScopeFrame ctx ctxOut (onExit ctxOut.world reply),
       { framesOut with outFrames := framesOut.outFrames.filter (fun p => p.1 != sid) })
  | .nestedMerge runId onEnter body onExit, ctx, frames =>
    let sid := ctx.nextScopeId
    let tokIn : LocusSinkToken Locus :=
      { contextId := ctx.contextId, active := true, scopeId := sid }
    let (ctxOut, framesOut) := execCallbackProg body (enterScopeFrame ctx (onEnter ctx.world tokIn) runId true)
      { frames with locusSinkFrames := (sid, tokIn) :: frames.locusSinkFrames }
    let tokOut := ((framesOut.locusSinkFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
    (restoreScopeFrame ctx ctxOut (onExit ctxOut.world tokOut.written),
     { framesOut with locusSinkFrames := framesOut.locusSinkFrames.filter (fun p => p.1 != sid) })

/-- Across distinct `Context` instances, passing a live callback token belonging to another
`Context` returns `INVALID_ARGUMENT` on all eleven scoped operations (`OpenScope`, `InScope`,
`OutScope`, and `LocusSink`), even if the target `Context` has a live callback frame with the same
numeric scope ID. Expired tokens always return `INVALID_STATE` regardless of which `Context`
originally issued them. -/
@[ogmr_prop iface_scoped_tokens 60 "Cross-Context Callback Token Isolation"]
theorem api_cross_context_token_isolation {W Locus : Type}
    (a b : MultiRunContext W Locus) (h : a.contextId ≠ b.contextId)
    (ot : OpenScopeToken Locus) (it : InScopeToken Locus)
    (ut : OutScopeToken Locus) (lt : LocusSinkToken Locus)
    (sh : ScopedHandle Locus) (cmd : ScopedActionCmd Locus)
    (ho : ot.contextId = a.contextId) (hi : it.contextId = a.contextId)
    (hu : ut.contextId = a.contextId) (hl : lt.contextId = a.contextId)
    (hsh : sh.contextId = a.contextId)
    (hoa : ot.active = true) (hia : it.active = true)
    (hua : ut.active = true) (hla : lt.active = true)
    (hsha : sh.isActive = true)
    (bw : Bandwidth Rat) (loc : Locus) (amt cons gain : Rat) (fs : ScopeFrames Locus) :
    ctxOpenScopeSetBandwidth b ot bw = .error .invalidArgument ∧
    ctxOpenScopeSetOutLocus b ot loc = .error .invalidArgument ∧
    ctxOpenScopeClose b ot = .error .invalidArgument ∧
    ctxInScopeSupply b it amt = .error .invalidArgument ∧
    ctxInScopeSetOutLocus b it loc = .error .invalidArgument ∧
    ctxInScopeClose b it = .error .invalidArgument ∧
    ctxOutScopeConsume b ut cons = .error .invalidArgument ∧
    ctxOutScopeAddMatch b ut loc gain = .error .invalidArgument ∧
    ctxOutScopeSetOutLocus b ut loc = .error .invalidArgument ∧
    ctxOutScopeClose b ut = .error .invalidArgument ∧
    ctxLocusSinkWrite b lt loc = .error .invalidArgument ∧
    ctxApplyScopedAction b (some sh) cmd = .error .invalidArgument ∧
    execCallbackProg (.callOpenSetBandwidth (fun _ => ot) (fun _ => bw)) b fs = (b, fs) ∧
    execCallbackProg (.callOpenSetOutLocus (fun _ => ot) (fun _ => loc)) b fs = (b, fs) ∧
    execCallbackProg (.callOpenClose (fun _ => ot)) b fs = (b, fs) ∧
    execCallbackProg (.callInSupply (fun _ => it) (fun _ => amt)) b fs = (b, fs) ∧
    execCallbackProg (.callInSetOutLocus (fun _ => it) (fun _ => loc)) b fs = (b, fs) ∧
    execCallbackProg (.callInClose (fun _ => it)) b fs = (b, fs) ∧
    execCallbackProg (.callOutConsume (fun _ => ut) (fun _ => cons)) b fs = (b, fs) ∧
    execCallbackProg (.callOutAddMatch (fun _ => ut) (fun _ => loc) (fun _ => gain)) b fs = (b, fs) ∧
    execCallbackProg (.callOutSetOutLocus (fun _ => ut) (fun _ => loc)) b fs = (b, fs) ∧
    execCallbackProg (.callOutClose (fun _ => ut)) b fs = (b, fs) ∧
    execCallbackProg (.callLocusWrite (fun _ => lt) (fun _ => loc)) b fs = (b, fs) ∧
    (∀ (ot0 : OpenScopeToken Locus) (it0 : InScopeToken Locus)
       (ut0 : OutScopeToken Locus) (lt0 : LocusSinkToken Locus)
       (sh0 : ScopedHandle Locus),
      ot0.active = false → it0.active = false → ut0.active = false →
      lt0.active = false → sh0.isActive = false →
      ctxOpenScopeSetBandwidth b ot0 bw = .error .invalidState ∧
      ctxOpenScopeSetOutLocus b ot0 loc = .error .invalidState ∧
      ctxOpenScopeClose b ot0 = .error .invalidState ∧
      ctxInScopeSupply b it0 amt = .error .invalidState ∧
      ctxInScopeSetOutLocus b it0 loc = .error .invalidState ∧
      ctxInScopeClose b it0 = .error .invalidState ∧
      ctxOutScopeConsume b ut0 cons = .error .invalidState ∧
      ctxOutScopeAddMatch b ut0 loc gain = .error .invalidState ∧
      ctxOutScopeSetOutLocus b ut0 loc = .error .invalidState ∧
      ctxOutScopeClose b ut0 = .error .invalidState ∧
      ctxLocusSinkWrite b lt0 loc = .error .invalidState ∧
      ctxApplyScopedAction b (some sh0) cmd = .error .invalidState) := by
  refine ⟨by simp [ctxOpenScopeSetBandwidth, hoa, ho, h],
          by simp [ctxOpenScopeSetOutLocus, hoa, ho, h],
          by simp [ctxOpenScopeClose, hoa, ho, h],
          by simp [ctxInScopeSupply, hia, hi, h],
          by simp [ctxInScopeSetOutLocus, hia, hi, h],
          by simp [ctxInScopeClose, hia, hi, h],
          by simp [ctxOutScopeConsume, hua, hu, h],
          by simp [ctxOutScopeAddMatch, hua, hu, h],
          by simp [ctxOutScopeSetOutLocus, hua, hu, h],
          by simp [ctxOutScopeClose, hua, hu, h],
          by simp [ctxLocusSinkWrite, hla, hl, h],
          by simp [ctxApplyScopedAction, hsha, hsh, h],
          by simp [execCallbackProg, ho, h],
          by simp [execCallbackProg, ho, h],
          by simp [execCallbackProg, ho, h],
          by simp [execCallbackProg, hi, h],
          by simp [execCallbackProg, hi, h],
          by simp [execCallbackProg, hi, h],
          by simp [execCallbackProg, hu, h],
          by simp [execCallbackProg, hu, h],
          by simp [execCallbackProg, hu, h],
          by simp [execCallbackProg, hu, h],
          by simp [execCallbackProg, hl, h],
          ?_⟩
  intro ot0 it0 ut0 lt0 sh0 h0o h0i h0u h0l h0s
  simp [ctxOpenScopeSetBandwidth, ctxOpenScopeSetOutLocus, ctxOpenScopeClose,
        ctxInScopeSupply, ctxInScopeSetOutLocus, ctxInScopeClose,
        ctxOutScopeConsume, ctxOutScopeAddMatch, ctxOutScopeSetOutLocus, ctxOutScopeClose,
        ctxLocusSinkWrite, ctxApplyScopedAction, h0o, h0i, h0u, h0l, h0s]

private theorem contextInv_pushFrame {W Locus : Type} (ctx : MultiRunContext W Locus)
    (hinv : ContextInv ctx) (w' : W) (runId : Nat) (pushScope : Bool) :
    ContextInv (enterScopeFrame ctx w' runId pushScope) := by
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, Nat.le_trans hinv.2.2.2.1 (Nat.le_succ _), ?_⟩
  intro s hs
  cases pushScope with
  | false =>
    simp only [enterScopeFrame, Bool.false_eq_true, ↓reduceIte] at hs
    have hb := hinv.2.2.2.2 s hs
    exact ⟨hb.1, Nat.lt_trans hb.2 (Nat.lt_succ_self _)⟩
  | true =>
    simp only [enterScopeFrame, ↓reduceIte, List.mem_cons] at hs
    cases hs with
    | inl heq => subst heq; exact ⟨hinv.2.2.2.1, Nat.lt_succ_self _⟩
    | inr hrest =>
      have hb := hinv.2.2.2.2 s hrest
      exact ⟨hb.1, Nat.lt_trans hb.2 (Nat.lt_succ_self _)⟩

private theorem contextInv_restoreFrame {W Locus : Type}
    (ctx ctxOut : MultiRunContext W Locus) (w' : W)
    (hinv : ContextInv ctx) (hinvOut : ContextInv ctxOut)
    (hle : ctx.nextScopeId + 1 ≤ ctxOut.nextScopeId) :
    ContextInv { ctxOut with
      world := w'
      activeCallbackRuns := ctx.activeCallbackRuns
      activeScopeIds := ctx.activeScopeIds } := by
  refine ⟨hinvOut.1, hinvOut.2.1, hinvOut.2.2.1, hinvOut.2.2.2.1, ?_⟩
  intro s hs
  have hb := hinv.2.2.2.2 s hs
  exact ⟨hb.1, Nat.lt_of_lt_of_le (Nat.lt_trans hb.2 (Nat.lt_succ_self _)) hle⟩

theorem execCallbackProg_preserves_inv_and_monotone {W Locus : Type}
    (prog : CallbackProg W Locus) :
    ∀ (ctx : MultiRunContext W Locus) (frames : ScopeFrames Locus),
      ContextInv ctx →
      let res := execCallbackProg prog ctx frames
      ContextInv res.1 ∧
      ctx.nextScopeId ≤ res.1.nextScopeId ∧
      res.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      res.1.activeScopeIds = ctx.activeScopeIds ∧
      res.1.runs = ctx.runs ∧
      res.1.nextRunId = ctx.nextRunId ∧
      res.1.contextId = ctx.contextId := by
  induction prog with
  | noop =>
    intro ctx frames hinv
    exact ⟨hinv, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl⟩
  | updateWorld f =>
    intro ctx frames hinv
    exact ⟨⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩,
           Nat.le_refl _, rfl, rfl, rfl, rfl, rfl⟩
  | seq p1 p2 ih1 ih2 =>
    intro ctx frames hinv
    dsimp only [execCallbackProg]
    have h1 := ih1 ctx frames hinv
    have h2 := ih2 (execCallbackProg p1 ctx frames).1 (execCallbackProg p1 ctx frames).2 h1.1
    exact ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1,
           h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
           h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
           h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩
  | callOpenSetBandwidth _ _ | callOpenSetOutLocus _ _ | callOpenClose _
  | callInSupply _ _ | callInSetOutLocus _ _ | callInClose _
  | callOutConsume _ _ | callOutAddMatch _ _ _ | callOutSetOutLocus _ _ | callOutClose _
  | callLocusWrite _ _ =>
    intro ctx frames hinv; dsimp only [execCallbackProg]
    split <;> exact ⟨hinv, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl⟩
  | nestedOpenIn runId onEnter body _ ih =>
    intro ctx frames hinv; dsimp only [execCallbackProg, restoreScopeFrame]
    let tokIn : OpenScopeToken Locus :=
      { contextId := ctx.contextId, active := true, kind := .inChannelOpen, scopeId := ctx.nextScopeId }
    have hBody := ih (enterScopeFrame ctx (onEnter ctx.world tokIn) runId true)
      { frames with openFrames := (ctx.nextScopeId, tokIn) :: frames.openFrames }
      (contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runId true)
    exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
           Nat.le_trans (Nat.le_succ _) hBody.2.1,
           rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2.1, hBody.2.2.2.2.2.2⟩
  | nestedOpenOut runId conceptId onEnter body _ ih =>
    intro ctx frames hinv; dsimp only [execCallbackProg, restoreScopeFrame]
    cases conceptId with
    | none =>
      have hBody := ih (enterScopeFrame ctx (onEnter ctx.world none) runId false) frames
        (contextInv_pushFrame ctx hinv (onEnter ctx.world none) runId false)
      exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
             Nat.le_trans (Nat.le_succ _) hBody.2.1,
             rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2.1, hBody.2.2.2.2.2.2⟩
    | some _ =>
      let tokIn : OpenScopeToken Locus :=
        { contextId := ctx.contextId, active := true, kind := .outChannelOpen, scopeId := ctx.nextScopeId }
      have hBody := ih (enterScopeFrame ctx (onEnter ctx.world (some tokIn)) runId true)
        { frames with openFrames := (ctx.nextScopeId, tokIn) :: frames.openFrames }
        (contextInv_pushFrame ctx hinv (onEnter ctx.world (some tokIn)) runId true)
      exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
             Nat.le_trans (Nat.le_succ _) hBody.2.1,
             rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2.1, hBody.2.2.2.2.2.2⟩
  | nestedInStep runId onEnter body _ ih =>
    intro ctx frames hinv; dsimp only [execCallbackProg, restoreScopeFrame]
    let tokIn : InScopeToken Locus :=
      { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
    have hBody := ih (enterScopeFrame ctx (onEnter ctx.world tokIn) runId true)
      { frames with inFrames := (ctx.nextScopeId, tokIn) :: frames.inFrames }
      (contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runId true)
    exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
           Nat.le_trans (Nat.le_succ _) hBody.2.1,
           rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2.1, hBody.2.2.2.2.2.2⟩
  | nestedOutStep runId kind conceptId onEnter body _ ih =>
    intro ctx frames hinv; dsimp only [execCallbackProg, restoreScopeFrame]
    cases conceptId with
    | none =>
      have hBody := ih (enterScopeFrame ctx (onEnter ctx.world none) runId false) frames
        (contextInv_pushFrame ctx hinv (onEnter ctx.world none) runId false)
      exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
             Nat.le_trans (Nat.le_succ _) hBody.2.1,
             rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2.1, hBody.2.2.2.2.2.2⟩
    | some _ =>
      let tokIn : OutScopeToken Locus :=
        { contextId := ctx.contextId, active := true, kind := kind, scopeId := ctx.nextScopeId }
      have hBody := ih (enterScopeFrame ctx (onEnter ctx.world (some tokIn)) runId true)
        { frames with outFrames := (ctx.nextScopeId, tokIn) :: frames.outFrames }
        (contextInv_pushFrame ctx hinv (onEnter ctx.world (some tokIn)) runId true)
      exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
             Nat.le_trans (Nat.le_succ _) hBody.2.1,
             rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2.1, hBody.2.2.2.2.2.2⟩
  | nestedMerge runId onEnter body _ ih =>
    intro ctx frames hinv; dsimp only [execCallbackProg, restoreScopeFrame]
    let tokIn : LocusSinkToken Locus :=
      { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
    have hBody := ih (enterScopeFrame ctx (onEnter ctx.world tokIn) runId true)
      { frames with locusSinkFrames := (ctx.nextScopeId, tokIn) :: frames.locusSinkFrames }
      (contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runId true)
    exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
           Nat.le_trans (Nat.le_succ _) hBody.2.1,
           rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2.1, hBody.2.2.2.2.2.2⟩

/-- Dynamic callback-scoped execution wrapper modeling Core's per-Execution reentrancy call stack
    for read-only callbacks (`inChannelClose`, `outChannelClose`, `classifyLocus`, `diagnostic`,
    `cancelResidual`): pushes `activeRunId` onto
    `activeCallbackRuns`, executes an arbitrarily nested structured `CallbackProg`, and restores
    `activeCallbackRuns` and `activeScopeIds` on exit while preserving every inner `nextScopeId`
    advancement. -/
def withCallbackGuard {W Locus : Type} (ctx : MultiRunContext W Locus) (activeRunId : Nat)
    (body : CallbackProg W Locus) : MultiRunContext W Locus :=
  let ctxEntered := { ctx with activeCallbackRuns := activeRunId :: ctx.activeCallbackRuns }
  let (ctxInside, _) := execCallbackProg body ctxEntered {}
  { ctxInside with
    activeCallbackRuns := ctx.activeCallbackRuns
    activeScopeIds     := ctx.activeScopeIds }

private theorem contextInv_restoreGuard {W Locus : Type}
    (ctx ctxOut : MultiRunContext W Locus)
    (hinv : ContextInv ctx) (hinvOut : ContextInv ctxOut)
    (hle : ctx.nextScopeId ≤ ctxOut.nextScopeId) :
    ContextInv { ctxOut with
      activeCallbackRuns := ctx.activeCallbackRuns
      activeScopeIds := ctx.activeScopeIds } := by
  refine ⟨hinvOut.1, hinvOut.2.1, hinvOut.2.2.1, hinvOut.2.2.2.1, ?_⟩
  intro s hs
  have hb := hinv.2.2.2.2 s hs
  exact ⟨hb.1, Nat.lt_of_lt_of_le hb.2 hle⟩

theorem withCallbackGuard_preserves_inv_and_monotone {W Locus : Type}
    (ctx : MultiRunContext W Locus) (hinv : ContextInv ctx)
    (activeRunId : Nat) (body : CallbackProg W Locus) :
    let res := withCallbackGuard ctx activeRunId body
    ContextInv res ∧
    ctx.nextScopeId ≤ res.nextScopeId ∧
    res.activeCallbackRuns = ctx.activeCallbackRuns ∧
    res.activeScopeIds = ctx.activeScopeIds ∧
    res.contextId = ctx.contextId := by
  dsimp only [withCallbackGuard]
  let ctxEntered : MultiRunContext W Locus :=
    { ctx with activeCallbackRuns := activeRunId :: ctx.activeCallbackRuns }
  have hEnter : ContextInv ctxEntered := ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
  have hBody := execCallbackProg_preserves_inv_and_monotone body ctxEntered {} hEnter
  exact ⟨contextInv_restoreGuard ctx _ hinv hBody.1 hBody.2.1, hBody.2.1, rfl, rfl, hBody.2.2.2.2.2.2⟩

/-- Per-`Execution` non-reentrancy is enforced through the `Context`'s active callback stack:

1. At any nesting depth (including indirect cycles such as `A → B → A`), calling `Step` (for any
   $\Delta\tau$, checked before negative-duration validation) or `Cancel` on an `Execution` already
   on the active callback stack returns `REENTRANT_CALL` without mutating state. Calling `Release`
   on that `Execution` is a no-op.
2. Other Executions not on the active callback stack remain unblocked and can be stepped or
   cancelled freely.
3. Exiting a callback frame restores the previous active callback stack and live scope set while
   advancing scope IDs monotonically. -/
@[ogmr_unit interfaceFirewall 10 iface_reentrancy "Per-Execution Non-Reentrancy Guard"]
theorem api_perRun_nonReentrancy_guard {W Locus : Type} [DecidableEq Locus] (ctx : MultiRunContext W Locus)
    (activeRunId : Nat) (body : CallbackProg W Locus) :
    (∀ targetId : Nat, targetId ∈ ctx.activeCallbackRuns →
      (targetId ≠ 0 → ∀ dTau : Rat, ctxStepRun ctx targetId dTau = .error .reentrantCall) ∧
      (targetId ≠ 0 → ctxCancelRun ctx targetId = .error .reentrantCall) ∧
      ctxReleaseRun ctx targetId = ctx) ∧
    (∀ otherRunId : Nat,
      let ctxNested := { ctx with activeCallbackRuns := otherRunId :: activeRunId :: ctx.activeCallbackRuns }
      activeRunId ∈ ctxNested.activeCallbackRuns ∧ otherRunId ∈ ctxNested.activeCallbackRuns) ∧
    (∀ otherId : Nat, otherId ∉ ctx.activeCallbackRuns →
      (∀ dTau : Rat, ctxStepRun ctx otherId dTau ≠ .error .reentrantCall) ∧
      ctxCancelRun ctx otherId ≠ .error .reentrantCall) ∧
    (withCallbackGuard ctx activeRunId body).activeCallbackRuns = ctx.activeCallbackRuns := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro targetId hmem
    refine ⟨?_, ?_, ?_⟩
    · intro hnz dTau
      unfold ctxStepRun checkRunControlGuard
      simp [hnz, hmem]
    · intro hnz
      unfold ctxCancelRun checkRunControlGuard
      simp [hnz, hmem]
    · unfold ctxReleaseRun
      simp [hmem]
  · intro otherRunId
    exact ⟨List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩
  · intro otherId hnot
    refine ⟨?_, ?_⟩
    · intro dTau
      unfold ctxStepRun checkRunControlGuard; dsimp only
      by_cases h1 : otherId = 0
      · simp only [h1, ↓reduceIte]; intro h; cases h
      · simp only [h1, ↓reduceIte, hnot]
        by_cases h2 : dTau < 0
        · simp only [decide_eq_true h2, ↓reduceIte]; intro h; cases h
        · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
          cases ctxFindLiveRun ctx otherId with
          | none => intro h; cases h
          | some e => cases hst : e.state.status <;> simp [hst]
    · unfold ctxCancelRun checkRunControlGuard; dsimp only
      by_cases h1 : otherId = 0
      · simp only [h1, ↓reduceIte]; intro h; cases h
      · simp only [h1, ↓reduceIte, hnot, Bool.false_eq_true]
        cases ctxFindLiveRun ctx otherId with
        | none => intro h; cases h
        | some e => cases hst : e.state.status <;> simp [hst]

private def dispatchFrameCore {W Locus Tok Rep : Type}
    (ctx : MultiRunContext W Locus) (runId : Nat) (pushScope : Bool) (tokIn : Tok)
    (onEnter : W → Tok → W) (mkFrames : Nat → Tok → ScopeFrames Locus)
    (extract : Nat → ScopeFrames Locus → Tok → W → Rep × Tok)
    (body : CallbackProg W Locus) :
    MultiRunContext W Locus × Rep × Tok :=
  let sid := ctx.nextScopeId
  let (ctxOut, framesOut) := execCallbackProg body (enterScopeFrame ctx (onEnter ctx.world tokIn) runId pushScope)
    (mkFrames sid tokIn)
  let (rep, tokExp) := extract sid framesOut tokIn ctxOut.world
  (restoreScopeFrame ctx ctxOut ctxOut.world, rep, tokExp)

/-- Guarded execution frame for an `inChannelOpen` callback: pushes `runId` onto `activeCallbackRuns`,
    allocates a fresh monotonic `scopeId` onto `activeScopeIds`, passes an active `OpenScopeToken`
    (`.inChannelOpen`), runs an arbitrarily nested `CallbackProg`, restores both stacks, and returns the
    extracted `OpenReply` together with the expired post-return `OpenScopeToken`. -/
def dispatchOpenInFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (onEnter : W → OpenScopeToken Locus → W)
    (body : CallbackProg W Locus) :
    MultiRunContext W Locus × OpenReply Locus × OpenScopeToken Locus :=
  dispatchFrameCore ctx runId true
    { contextId := ctx.contextId, active := true, kind := .inChannelOpen, scopeId := ctx.nextScopeId }
    onEnter (fun sid t => { openFrames := [(sid, t)] })
    (fun sid framesOut t _ =>
      let tokOut := ((framesOut.openFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
      ({ bandwidth := tokOut.bandwidth, newOutLocus := tokOut.outLocus, shouldClose := tokOut.shouldClose },
       { tokOut with active := false }))
    body

/-- Guarded execution frame for an `outChannelOpen` callback: mints an active `OpenScopeToken` (`.outChannelOpen`)
    only when `conceptId ≠ none`, and `none` for read-only `OUT(NONE)` (`conceptId = none`, which
    never receives a writable open token). Returns the extracted `OpenReply` and the expired
    post-return optional `OpenScopeToken`. -/
def dispatchOpenOutFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (conceptId : Option Nat)
    (onEnter : W → Option (OpenScopeToken Locus) → W)
    (body : CallbackProg W Locus) :
    MultiRunContext W Locus × OpenReply Locus × Option (OpenScopeToken Locus) :=
  let pushScope := conceptId.isSome
  let tokIn : Option (OpenScopeToken Locus) :=
    if pushScope then
      some { contextId := ctx.contextId, active := true, kind := .outChannelOpen, scopeId := ctx.nextScopeId }
    else none
  dispatchFrameCore ctx runId pushScope tokIn onEnter
    (fun sid tOpt => match tOpt with
      | some t => { openFrames := [(sid, t)] }
      | none => {})
    (fun sid framesOut tOpt _ => match tOpt with
      | none => ({}, none)
      | some t =>
        let tokOut := ((framesOut.openFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
        ({ bandwidth := tokOut.bandwidth, newOutLocus := tokOut.outLocus, shouldClose := tokOut.shouldClose },
         some { tokOut with active := false }))
    body

/-- Guarded execution frame for a `inChannelStep` callback: pushes `runId` onto `activeCallbackRuns`,
    allocates a fresh monotonic `scopeId` onto `activeScopeIds`, passes an active `InScopeToken`,
    runs an arbitrarily nested `CallbackProg`, restores both stacks, and returns the extracted
    `InStepReply` together with the expired post-return `InScopeToken`. -/
def dispatchInStepFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (onEnter : W → InScopeToken Locus → W)
    (body : CallbackProg W Locus) :
    MultiRunContext W Locus × InStepReply Locus × InScopeToken Locus :=
  dispatchFrameCore ctx runId true
    { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
    onEnter (fun sid t => { inFrames := [(sid, t)] })
    (fun sid framesOut t _ =>
      let tokOut := ((framesOut.inFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
      ({ supply := tokOut.supply, newOutLocus := tokOut.outLocus, shouldClose := tokOut.shouldClose },
       { tokOut with active := false }))
    body

/-- Guarded execution frame for a `outChannelPulse` or `outChannelStream` callback: mints an active
    `OutScopeToken` (`kind`) only when `conceptId ≠ none`, and `none` for read-only `OUT(NONE)`
    (`conceptId = none`). Returns the extracted `OutStepReply` and the expired post-return optional
    `OutScopeToken`. -/
def dispatchOutStepFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (kind : OutScopeKind) (conceptId : Option Nat)
    (onEnter : W → Option (OutScopeToken Locus) → W)
    (body : CallbackProg W Locus) :
    MultiRunContext W Locus × OutStepReply Locus × Option (OutScopeToken Locus) :=
  let pushScope := conceptId.isSome
  let tokIn : Option (OutScopeToken Locus) :=
    if pushScope then
      some { contextId := ctx.contextId, active := true, kind := kind, scopeId := ctx.nextScopeId }
    else none
  dispatchFrameCore ctx runId pushScope tokIn onEnter
    (fun sid tOpt => match tOpt with
      | some t => { outFrames := [(sid, t)] }
      | none => {})
    (fun sid framesOut tOpt _ => match tOpt with
      | none => ({}, none)
      | some t =>
        let tokOut := ((framesOut.outFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
        ({ consumed := tokOut.consumed, newOutLocus := tokOut.outLocus
         , matchList := tokOut.matchReports, shouldClose := tokOut.shouldClose },
         some { tokOut with active := false }))
    body

/-- Guarded execution frame for a `mergeLoci` callback: pushes `runId` onto `activeCallbackRuns`,
    allocates a fresh monotonic `scopeId` onto `activeScopeIds`, passes an active `LocusSinkToken`,
    runs an arbitrarily nested `CallbackProg`, restores both stacks, and returns the written locus
    option together with the expired post-return `LocusSinkToken`. -/
def dispatchMergeFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (onEnter : W → LocusSinkToken Locus → W)
    (body : CallbackProg W Locus) :
    MultiRunContext W Locus × Option Locus × LocusSinkToken Locus :=
  dispatchFrameCore ctx runId true
    { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
    onEnter (fun sid t => { locusSinkFrames := [(sid, t)] })
    (fun sid framesOut t _ =>
      let tokOut := ((framesOut.locusSinkFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
      (tokOut.written, { tokOut with active := false }))
    body

private theorem updateFrameById_preserves_pred {α : Type} (sid target : Nat)
    (P : α → Prop) (f : α → Except ApiStatus α)
    (hf : ∀ v, P v → P ((f v).toOption.getD v)) :
    ∀ (fs : List (Nat × α)),
      (∀ p ∈ fs, p.1 = sid → P p.2) →
      ∀ p ∈ updateFrameById target f fs, p.1 = sid → P p.2 := by
  intro fs
  induction fs with
  | nil => intro _ _ hp; cases hp
  | cons hd tl ih =>
    intro hinv p hp hEq
    simp only [updateFrameById] at hp
    split at hp
    · cases hp with
      | head => exact hf hd.2 (hinv hd (List.Mem.head _) hEq)
      | tail _ hmem => exact hinv p (List.Mem.tail _ hmem) hEq
    · cases hp with
      | head => exact hinv hd (List.Mem.head _) hEq
      | tail _ hmem => exact ih (fun q hq => hinv q (List.Mem.tail _ hq)) p hmem hEq

private theorem execCallbackProg_preserves_pulse_unclosed {W Locus : Type} (sid : Nat)
    (prog : CallbackProg W Locus) :
    ∀ (ctx : MultiRunContext W Locus) (frames : ScopeFrames Locus),
      ContextInv ctx →
      sid < ctx.nextScopeId →
      (∀ p ∈ frames.outFrames, p.1 = sid → p.2.kind = .outPulse ∧ p.2.shouldClose = false) →
      ∀ p ∈ (execCallbackProg prog ctx frames).2.outFrames,
        p.1 = sid → p.2.kind = .outPulse ∧ p.2.shouldClose = false := by
  induction prog with
  | noop => intro ctx frames _ _ hfr; exact hfr
  | updateWorld _ => intro ctx frames _ _ hfr; exact hfr
  | seq p1 p2 ih1 ih2 =>
    intro ctx frames hinv hlt hfr
    dsimp only [execCallbackProg]
    have h1 := execCallbackProg_preserves_inv_and_monotone p1 ctx frames hinv
    exact ih2 (execCallbackProg p1 ctx frames).1 (execCallbackProg p1 ctx frames).2
      h1.1 (Nat.lt_of_lt_of_le hlt h1.2.1) (ih1 ctx frames hinv hlt hfr)
  | callOpenSetBandwidth _ _ | callOpenSetOutLocus _ _ | callOpenClose _
  | callInSupply _ _ | callInSetOutLocus _ _ | callInClose _
  | callLocusWrite _ _ =>
    intro ctx frames _ _ hfr; dsimp only [execCallbackProg]
    split <;> exact hfr
  | callOutConsume getTok getCons =>
    intro ctx frames _ _ hfr; dsimp only [execCallbackProg]
    split
    · apply updateFrameById_preserves_pred sid (getTok ctx.world).scopeId
        (fun v => v.kind = .outPulse ∧ v.shouldClose = false)
        (fun t => outScopeConsume t (getCons ctx.world)) _ frames.outFrames hfr
      intro v hv; unfold outScopeConsume; split <;> exact hv
    · exact hfr
  | callOutAddMatch getTok getLoc getGain =>
    intro ctx frames _ _ hfr; dsimp only [execCallbackProg]
    split
    · apply updateFrameById_preserves_pred sid (getTok ctx.world).scopeId
        (fun v => v.kind = .outPulse ∧ v.shouldClose = false)
        (fun t => outScopeAddMatch t (getLoc ctx.world) (getGain ctx.world)) _ frames.outFrames hfr
      intro v hv; unfold outScopeAddMatch
      split
      · exact hv
      · split <;> exact hv
    · exact hfr
  | callOutSetOutLocus getTok getLoc =>
    intro ctx frames _ _ hfr; dsimp only [execCallbackProg]
    split
    · apply updateFrameById_preserves_pred sid (getTok ctx.world).scopeId
        (fun v => v.kind = .outPulse ∧ v.shouldClose = false)
        (fun t => outScopeSetOutLocus t (getLoc ctx.world)) _ frames.outFrames hfr
      intro v hv; unfold outScopeSetOutLocus; split <;> exact hv
    · exact hfr
  | callOutClose getTok =>
    intro ctx frames _ _ hfr; dsimp only [execCallbackProg]
    split
    · apply updateFrameById_preserves_pred sid (getTok ctx.world).scopeId
        (fun v => v.kind = .outPulse ∧ v.shouldClose = false)
        outScopeClose _ frames.outFrames hfr
      intro v hv; unfold outScopeClose
      split
      · exact hv
      · simp [hv.1]; exact hv
    · exact hfr
  | nestedOpenIn runId onEnter body _ ih =>
    intro ctx frames hinv hlt hfr; dsimp only [execCallbackProg]
    let tokIn : OpenScopeToken Locus :=
      { contextId := ctx.contextId, active := true, kind := .inChannelOpen, scopeId := ctx.nextScopeId }
    exact ih (enterScopeFrame ctx (onEnter ctx.world tokIn) runId true)
      { frames with openFrames := (ctx.nextScopeId, tokIn) :: frames.openFrames }
      (contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runId true)
      (Nat.lt_succ_of_lt hlt) hfr
  | nestedOpenOut runId conceptId onEnter body _ ih =>
    intro ctx frames hinv hlt hfr; dsimp only [execCallbackProg]
    cases conceptId with
    | none =>
      exact ih (enterScopeFrame ctx (onEnter ctx.world none) runId false) frames
        (contextInv_pushFrame ctx hinv (onEnter ctx.world none) runId false)
        (Nat.lt_succ_of_lt hlt) hfr
    | some _ =>
      let tokIn : OpenScopeToken Locus :=
        { contextId := ctx.contextId, active := true, kind := .outChannelOpen, scopeId := ctx.nextScopeId }
      exact ih (enterScopeFrame ctx (onEnter ctx.world (some tokIn)) runId true)
        { frames with openFrames := (ctx.nextScopeId, tokIn) :: frames.openFrames }
        (contextInv_pushFrame ctx hinv (onEnter ctx.world (some tokIn)) runId true)
        (Nat.lt_succ_of_lt hlt) hfr
  | nestedInStep runId onEnter body _ ih =>
    intro ctx frames hinv hlt hfr; dsimp only [execCallbackProg]
    let tokIn : InScopeToken Locus :=
      { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
    exact ih (enterScopeFrame ctx (onEnter ctx.world tokIn) runId true)
      { frames with inFrames := (ctx.nextScopeId, tokIn) :: frames.inFrames }
      (contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runId true)
      (Nat.lt_succ_of_lt hlt) hfr
  | nestedOutStep runId kind conceptId onEnter body _ ih =>
    intro ctx frames hinv hlt hfr; dsimp only [execCallbackProg]
    cases conceptId with
    | none =>
      exact ih (enterScopeFrame ctx (onEnter ctx.world none) runId false) frames
        (contextInv_pushFrame ctx hinv (onEnter ctx.world none) runId false)
        (Nat.lt_succ_of_lt hlt) hfr
    | some _ =>
      let tokIn : OutScopeToken Locus :=
        { contextId := ctx.contextId, active := true, kind := kind, scopeId := ctx.nextScopeId }
      have hPush : ∀ p ∈ (ctx.nextScopeId, tokIn) :: frames.outFrames,
          p.1 = sid → p.2.kind = .outPulse ∧ p.2.shouldClose = false := by
        intro p hp hEq
        cases hp with
        | head => exact absurd hEq (Nat.ne_of_gt hlt)
        | tail _ hmem => exact hfr p hmem hEq
      have hSub := ih (enterScopeFrame ctx (onEnter ctx.world (some tokIn)) runId true)
        { frames with outFrames := (ctx.nextScopeId, tokIn) :: frames.outFrames }
        (contextInv_pushFrame ctx hinv (onEnter ctx.world (some tokIn)) runId true)
        (Nat.lt_succ_of_lt hlt) hPush
      intro p hp hEq
      exact hSub p (List.mem_filter.mp hp).1 hEq
  | nestedMerge runId onEnter body _ ih =>
    intro ctx frames hinv hlt hfr; dsimp only [execCallbackProg]
    let tokIn : LocusSinkToken Locus :=
      { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
    exact ih (enterScopeFrame ctx (onEnter ctx.world tokIn) runId true)
      { frames with locusSinkFrames := (ctx.nextScopeId, tokIn) :: frames.locusSinkFrames }
      (contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runId true)
      (Nat.lt_succ_of_lt hlt) hfr

/-- Across any arbitrarily nested callback body, `dispatchOutStepFrame` for `outChannelPulse`
    (`kind = .outPulse`) never sets `shouldClose = true`, because pulses always close with
    `DEPLETED` and `OutScope.Close` is a pure no-op on `outPulse`. -/
theorem dispatchOutStepFrame_pulse_never_sets_shouldClose {W Locus : Type}
    (ctx : MultiRunContext W Locus) (hinv : ContextInv ctx)
    (runId : Nat) (conceptId : Option Nat)
    (onEnter : W → Option (OutScopeToken Locus) → W) (body : CallbackProg W Locus) :
    (dispatchOutStepFrame ctx runId .outPulse conceptId onEnter body).2.1.shouldClose = false := by
  cases conceptId with
  | none => rfl
  | some c =>
    simp only [dispatchOutStepFrame, dispatchFrameCore, Option.isSome, ↓reduceIte]
    let tokIn : OutScopeToken Locus :=
      { contextId := ctx.contextId, active := true, kind := .outPulse, scopeId := ctx.nextScopeId }
    have hfr := execCallbackProg_preserves_pulse_unclosed ctx.nextScopeId body
      (enterScopeFrame ctx (onEnter ctx.world (some tokIn)) runId true)
      { outFrames := [(ctx.nextScopeId, tokIn)] }
      (contextInv_pushFrame ctx hinv (onEnter ctx.world (some tokIn)) runId true)
      (Nat.lt_succ_self ctx.nextScopeId)
      (fun p hp _ => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩)
    cases hfind : (execCallbackProg body (enterScopeFrame ctx (onEnter ctx.world (some tokIn)) runId true)
        { outFrames := [(ctx.nextScopeId, tokIn)] }).2.outFrames.find? (fun p => p.1 == ctx.nextScopeId) with
    | none => simp
    | some p =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [beq_iff_eq] at hpred
      simpa [tokIn, hfind] using (hfr p hmem hpred).2

/-- Explicit summary of `outChannelPulse` `close` no-op behavior vs `outChannelStream` `close` (`BY_WORLD`),
    at token, context-checked, and guarded-frame levels. -/
theorem api_outChannelPulse_close_noop {W Locus : Type}
    (ctx : MultiRunContext W Locus) (hinv : ContextInv ctx) :
    (∀ tok : OutScopeToken Locus, tok.active = true → tok.kind = .outPulse →
      outScopeClose tok = .ok tok ∧
      (tok.contextId = ctx.contextId → tok.scopeId ∈ ctx.activeScopeIds →
        ctxOutScopeClose ctx tok = .ok tok)) ∧
    (∀ tok : OutScopeToken Locus, tok.active = true → tok.kind = .outStream →
      outScopeClose tok = .ok { tok with shouldClose := true } ∧
      (tok.contextId = ctx.contextId → tok.scopeId ∈ ctx.activeScopeIds →
        ctxOutScopeClose ctx tok = .ok { tok with shouldClose := true })) ∧
    (∀ (runId : Nat) (conceptId : Option Nat) onEnter body,
      (dispatchOutStepFrame ctx runId .outPulse conceptId onEnter body).2.1.shouldClose = false) := by
  refine ⟨?_, ?_, fun runId conceptId onEnter body =>
    dispatchOutStepFrame_pulse_never_sets_shouldClose ctx hinv runId conceptId onEnter body⟩
  · intro tok hact hk
    refine ⟨by simp [outScopeClose, hact, hk], fun hctx hsid => ?_⟩
    simp [ctxOutScopeClose, outScopeClose, hctx, hsid, hact, hk]
  · intro tok hact hk
    refine ⟨by simp [outScopeClose, hact, hk], fun hctx hsid => ?_⟩
    simp [ctxOutScopeClose, outScopeClose, hctx, hsid, hact, hk]

/-- Explicit summary proving read-only `OUT(NONE)` (`conceptId = none`) never mints a writable
    `OpenScopeToken` or `OutScopeToken` (`none`) and rejects all scoped actions with
    `INVALID_ARGUMENT` (absent token). -/
theorem api_outNone_has_no_writable_token {W Locus : Type}
    (ctx : MultiRunContext W Locus) (runId : Nat) :
    (∀ (ctxId sid : Nat) (cmd : ScopedActionCmd Locus),
      mintFrameHandle (Locus := Locus) ctxId sid (.outChannelOpen none) = none ∧
      mintFrameHandle (Locus := Locus) ctxId sid (.outChannelPulse none) = none ∧
      mintFrameHandle (Locus := Locus) ctxId sid (.outChannelStream none) = none ∧
      ctxApplyScopedAction ctx (mintFrameHandle (Locus := Locus) ctxId sid (.outChannelOpen none)) cmd = .error .invalidArgument ∧
      ctxApplyScopedAction ctx (mintFrameHandle (Locus := Locus) ctxId sid (.outChannelPulse none)) cmd = .error .invalidArgument ∧
      ctxApplyScopedAction ctx (mintFrameHandle (Locus := Locus) ctxId sid (.outChannelStream none)) cmd = .error .invalidArgument) ∧
    (∀ onEnter body,
      let resO := dispatchOpenOutFrame ctx runId none onEnter body
      resO.2.1.bandwidth = .infinite ∧ resO.2.1.newOutLocus = none ∧
      resO.2.1.shouldClose = false ∧ resO.2.2 = none) ∧
    (∀ (kind : OutScopeKind) onEnter body,
      let resS := dispatchOutStepFrame ctx runId kind none onEnter body
      resS.2.1.consumed = 0 ∧ resS.2.1.newOutLocus = none ∧
      resS.2.1.matchList = [] ∧ resS.2.1.shouldClose = false ∧ resS.2.2 = none) := by
  refine ⟨fun ctxId sid cmd => by simp [mintFrameHandle, ctxApplyScopedAction],
          fun onEnter body => by simp [dispatchOpenOutFrame, dispatchFrameCore],
          fun kind onEnter body => by simp [dispatchOutStepFrame, dispatchFrameCore]⟩

private theorem enterScopeFrame_preserves_excluded {W Locus : Type}
    (ctx : MultiRunContext W Locus) (w' : W) (runId lo hi : Nat) (pushScope : Bool)
    (hinv : ContextInv ctx) (hhi : hi ≤ ctx.nextScopeId)
    (hex : ∀ s ∈ ctx.activeScopeIds, s < lo ∨ hi ≤ s) :
    ContextInv (enterScopeFrame ctx w' runId pushScope) ∧
    hi ≤ (enterScopeFrame ctx w' runId pushScope).nextScopeId ∧
    (∀ s ∈ (enterScopeFrame ctx w' runId pushScope).activeScopeIds, s < lo ∨ hi ≤ s) := by
  refine ⟨contextInv_pushFrame ctx hinv w' runId pushScope,
          Nat.le_trans hhi (Nat.le_succ _), ?_⟩
  intro s hs
  cases pushScope with
  | false =>
    simp only [enterScopeFrame, Bool.false_eq_true, ↓reduceIte] at hs
    exact hex s hs
  | true =>
    simp only [enterScopeFrame, ↓reduceIte, List.mem_cons] at hs
    rcases hs with rfl | hmem
    · exact Or.inr hhi
    · exact hex s hmem

private theorem withCallbackGuard_preserves_excluded {W Locus : Type}
    (ctx : MultiRunContext W Locus) (runId lo hi : Nat)
    (body : CallbackProg W Locus)
    (hinv : ContextInv ctx) (hhi : hi ≤ ctx.nextScopeId)
    (hex : ∀ s ∈ ctx.activeScopeIds, s < lo ∨ hi ≤ s) :
    ContextInv (withCallbackGuard ctx runId body) ∧
    hi ≤ (withCallbackGuard ctx runId body).nextScopeId ∧
    (∀ s ∈ (withCallbackGuard ctx runId body).activeScopeIds, s < lo ∨ hi ≤ s) := by
  have hg := withCallbackGuard_preserves_inv_and_monotone ctx hinv runId body
  exact ⟨hg.1, Nat.le_trans hhi hg.2.1, hex⟩

/-- Universal rejection of all eleven same-context scoped token operations (across all four scoped
    handle types — `OpenScopeToken`, `InScopeToken`, `OutScopeToken`, `LocusSinkToken` — supporting
    arbitrary mixed callback nesting and remaining non-vacuous even when `Locus` is uninhabited)
    for any retired scope identifier `sid`. -/
def AllRetiredScopeOpsRejected {W Locus : Type} (c : MultiRunContext W Locus) (sid : Nat) : Prop :=
  sid ∉ c.activeScopeIds ∧
  (∀ tok : OpenScopeToken Locus, tok.contextId = c.contextId → tok.scopeId = sid →
    (∀ bw : Bandwidth Rat, ctxOpenScopeSetBandwidth c tok bw = .error .invalidState) ∧
    ctxOpenScopeClose c tok = .error .invalidState ∧
    (∀ loc : Locus, ctxOpenScopeSetOutLocus c tok loc = .error .invalidState)) ∧
  (∀ tok : InScopeToken Locus, tok.contextId = c.contextId → tok.scopeId = sid →
    (∀ amt : Rat, ctxInScopeSupply c tok amt = .error .invalidState) ∧
    ctxInScopeClose c tok = .error .invalidState ∧
    (∀ loc : Locus, ctxInScopeSetOutLocus c tok loc = .error .invalidState)) ∧
  (∀ tok : OutScopeToken Locus, tok.contextId = c.contextId → tok.scopeId = sid →
    (∀ cons : Rat, ctxOutScopeConsume c tok cons = .error .invalidState) ∧
    ctxOutScopeClose c tok = .error .invalidState ∧
    (∀ loc : Locus, ctxOutScopeSetOutLocus c tok loc = .error .invalidState ∧
      ∀ g : Rat, ctxOutScopeAddMatch c tok loc g = .error .invalidState)) ∧
  (∀ tok : LocusSinkToken Locus, tok.contextId = c.contextId → tok.scopeId = sid →
    ∀ loc : Locus, ctxLocusSinkWrite c tok loc = .error .invalidState) ∧
  (∀ (sh : ScopedHandle Locus) (cmd : ScopedActionCmd Locus),
    sh.contextId = c.contextId → sh.scopeId = sid →
    ctxApplyScopedAction c (some sh) cmd = .error .invalidState)

private theorem allRetiredScopeOpsRejected_of_not_mem {W Locus : Type}
    (c : MultiRunContext W Locus) (sid : Nat) (h : sid ∉ c.activeScopeIds) :
    AllRetiredScopeOpsRejected c sid := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro tok hctx hsid; subst hsid
    cases hact : tok.active <;>
      exact ⟨fun bw => by simp [ctxOpenScopeSetBandwidth, hact, hctx, h],
             by simp [ctxOpenScopeClose, hact, hctx, h],
             fun loc => by simp [ctxOpenScopeSetOutLocus, hact, hctx, h]⟩
  · intro tok hctx hsid; subst hsid
    cases hact : tok.active <;>
      exact ⟨fun amt => by simp [ctxInScopeSupply, hact, hctx, h],
             by simp [ctxInScopeClose, hact, hctx, h],
             fun loc => by simp [ctxInScopeSetOutLocus, hact, hctx, h]⟩
  · intro tok hctx hsid; subst hsid
    cases hact : tok.active <;>
      exact ⟨fun cons => by simp [ctxOutScopeConsume, hact, hctx, h],
             by simp [ctxOutScopeClose, hact, hctx, h],
             fun loc => ⟨by simp [ctxOutScopeSetOutLocus, hact, hctx, h],
                         fun g => by simp [ctxOutScopeAddMatch, hact, hctx, h]⟩⟩
  · intro tok hctx hsid loc; subst hsid
    cases hact : tok.active <;> simp [ctxLocusSinkWrite, hact, hctx, h]
  · intro sh cmd hctx hsid; subst hsid
    cases hact : sh.isActive <;> simp [ctxApplyScopedAction, hact, hctx, h]

private theorem dispatchFrameCore_scope_lifetime {W Locus Tok Rep : Type}
    (ctx : MultiRunContext W Locus) (hinv : ContextInv ctx)
    (runA runB : Nat) (pushScope : Bool) (tokIn : Tok) (onEnter : W → Tok → W)
    (mkFrames : Nat → Tok → ScopeFrames Locus)
    (extract : Nat → ScopeFrames Locus → Tok → W → Rep × Tok)
    (body : CallbackProg W Locus)
    (gBody : CallbackProg W Locus) (w2 : W) (p2 : CallbackProg W Locus) (f2 : ScopeFrames Locus) :
    let res := dispatchFrameCore ctx runA pushScope tokIn onEnter mkFrames extract body
    let ctxG := withCallbackGuard res.1 runB gBody
    let ctxEnter2 := enterScopeFrame ctxG w2 runB true
    let ctxExec2 := (execCallbackProg p2 ctxEnter2 f2).1
    ContextInv res.1 ∧
    ContextInv ctxG ∧
    res.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
    res.1.activeScopeIds = ctx.activeScopeIds ∧
    res.1.contextId = ctx.contextId ∧
    ctx.nextScopeId < res.1.nextScopeId ∧
    res.1.nextScopeId ≤ ctxG.nextScopeId ∧
    (∀ sid : Nat, ctx.nextScopeId ≤ sid → sid < res.1.nextScopeId →
      AllRetiredScopeOpsRejected res.1 sid ∧
      AllRetiredScopeOpsRejected ctxG sid ∧
      AllRetiredScopeOpsRejected ctxEnter2 sid ∧
      AllRetiredScopeOpsRejected ctxExec2 sid) := by
  dsimp only [dispatchFrameCore, restoreScopeFrame]
  let ctxIn := enterScopeFrame ctx (onEnter ctx.world tokIn) runA pushScope
  let resExec := execCallbackProg body ctxIn (mkFrames ctx.nextScopeId tokIn)
  have hBody := execCallbackProg_preserves_inv_and_monotone body ctxIn (mkFrames ctx.nextScopeId tokIn)
    (contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runA pushScope)
  have hRestInv := contextInv_restoreFrame ctx resExec.1 resExec.1.world hinv hBody.1 hBody.2.1
  have hLt : ctx.nextScopeId < resExec.1.nextScopeId := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hBody.2.1
  let ctxRest := restoreScopeFrame ctx resExec.1 resExec.1.world
  have hexBase : ∀ s ∈ ctx.activeScopeIds, s < ctx.nextScopeId ∨ ctxRest.nextScopeId ≤ s :=
    fun s hs => Or.inl (hinv.2.2.2.2 s hs).2
  have hG := withCallbackGuard_preserves_excluded ctxRest runB ctx.nextScopeId ctxRest.nextScopeId gBody hRestInv (Nat.le_refl _) hexBase
  have hE2 := enterScopeFrame_preserves_excluded (withCallbackGuard ctxRest runB gBody) w2 runB ctx.nextScopeId ctxRest.nextScopeId true hG.1 hG.2.1 hG.2.2
  have hP2 := execCallbackProg_preserves_inv_and_monotone p2 (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB true) f2 hE2.1
  refine ⟨hRestInv, hG.1, rfl, rfl, hBody.2.2.2.2.2.2, hLt, hG.2.1, ?_⟩
  intro sid hge hlt
  have h1 : sid ∉ ctx.activeScopeIds := fun hmem => Nat.not_lt.mpr hge (hinv.2.2.2.2 sid hmem).2
  have h3 : sid ∉ (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB true).activeScopeIds := fun hmem =>
    (hE2.2.2 sid hmem).elim (Nat.not_lt.mpr hge) (Nat.not_lt.mpr · hlt)
  have h4 : sid ∉ (execCallbackProg p2 (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB true) f2).1.activeScopeIds := by
    rw [hP2.2.2.2.1]; exact h3
  exact ⟨allRetiredScopeOpsRejected_of_not_mem _ sid h1,
         allRetiredScopeOpsRejected_of_not_mem _ sid h1,
         allRetiredScopeOpsRejected_of_not_mem _ sid h3,
         allRetiredScopeOpsRejected_of_not_mem _ sid h4⟩

/-- Guarded dispatch across the six token-minting callbacks (`inChannelOpen`, `outChannelOpen`,
`inChannelStep`, `outChannelPulse`, `outChannelStream`, `mergeLoci`) enforces three
frame-lifetime rules:

1. Each frame's scoped token expires immediately on callback exit; read-only `OUT(NONE)`
   deliveries mint no writable token, and `OutScope.Close` inside `outChannelPulse` leaves
   closing state unchanged.
2. Any saved token used after its callback frame returns `INVALID_STATE` on all eleven
   same-context scoped actions, both immediately after return and inside any later callback
   frame.
3. Implementations must push and pop the active callback stack on every callback entry and exit
   so the nested reentrancy guard holds across arbitrary callback depth. -/
@[ogmr_prop iface_reentrancy 10 "Nested Reentrancy and Scope Expiration"]
theorem api_guardedDispatch_reentrancy_and_scope_lifetime {W Locus : Type} [DecidableEq Locus]
    (ctx : MultiRunContext W Locus) (hinv : ContextInv ctx)
    (runA runB : Nat) (outKind : OutScopeKind) (conceptId : Option Nat) :
    -- (1) `inChannelOpen` guarded frame
    (∀ onEnter body
        (gBody : CallbackProg W Locus)
        (w2 : W) (p2 : CallbackProg W Locus) (f2 : ScopeFrames Locus),
      let resOI := dispatchOpenInFrame ctx runA onEnter body
      let ctxG := withCallbackGuard resOI.1 runB gBody
      let ctxEnter2 := enterScopeFrame ctxG w2 runB true
      let ctxExec2 := (execCallbackProg p2 ctxEnter2 f2).1
      ContextInv resOI.1 ∧
      ContextInv ctxG ∧
      resOI.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resOI.1.activeScopeIds = ctx.activeScopeIds ∧
      resOI.1.contextId = ctx.contextId ∧
      ctx.nextScopeId < resOI.1.nextScopeId ∧
      resOI.1.nextScopeId ≤ ctxG.nextScopeId ∧
      resOI.2.2.active = false ∧
      (∀ bw : Bandwidth Rat, openScopeSetBandwidth resOI.2.2 bw = .error .invalidState) ∧
      openScopeClose resOI.2.2 = .error .invalidState ∧
      (∀ loc : Locus, openScopeSetOutLocus resOI.2.2 loc = .error .invalidState) ∧
      (∀ sid : Nat, ctx.nextScopeId ≤ sid → sid < resOI.1.nextScopeId →
        AllRetiredScopeOpsRejected resOI.1 sid ∧
        AllRetiredScopeOpsRejected ctxG sid ∧
        AllRetiredScopeOpsRejected ctxEnter2 sid ∧
        AllRetiredScopeOpsRejected ctxExec2 sid)) ∧
    -- (2) `outChannelOpen` guarded frame (`conceptId = none` for `OUT(NONE)` mints `none`)
    (∀ onEnter body
        (gBody : CallbackProg W Locus)
        (w2 : W) (p2 : CallbackProg W Locus) (f2 : ScopeFrames Locus),
      let resOO := dispatchOpenOutFrame ctx runA conceptId onEnter body
      let ctxG := withCallbackGuard resOO.1 runB gBody
      let ctxEnter2 := enterScopeFrame ctxG w2 runB true
      let ctxExec2 := (execCallbackProg p2 ctxEnter2 f2).1
      ContextInv resOO.1 ∧
      ContextInv ctxG ∧
      resOO.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resOO.1.activeScopeIds = ctx.activeScopeIds ∧
      resOO.1.contextId = ctx.contextId ∧
      ctx.nextScopeId < resOO.1.nextScopeId ∧
      resOO.1.nextScopeId ≤ ctxG.nextScopeId ∧
      (conceptId = none →
        resOO.2.1.bandwidth = .infinite ∧ resOO.2.1.newOutLocus = none ∧
        resOO.2.1.shouldClose = false ∧ resOO.2.2 = none) ∧
      (∀ tok : OpenScopeToken Locus, resOO.2.2 = some tok → tok.active = false) ∧
      (let expectedErr := if conceptId.isNone then ApiStatus.invalidArgument else ApiStatus.invalidState
       (∀ bw : Bandwidth Rat, openScopeSetBandwidthOpt resOO.2.2 bw = .error expectedErr) ∧
       openScopeCloseOpt resOO.2.2 = .error expectedErr ∧
       (∀ loc : Locus, openScopeSetOutLocusOpt resOO.2.2 loc = .error expectedErr)) ∧
      (∀ sid : Nat, ctx.nextScopeId ≤ sid → sid < resOO.1.nextScopeId →
        AllRetiredScopeOpsRejected resOO.1 sid ∧
        AllRetiredScopeOpsRejected ctxG sid ∧
        AllRetiredScopeOpsRejected ctxEnter2 sid ∧
        AllRetiredScopeOpsRejected ctxExec2 sid)) ∧
    -- (3) `inChannelStep` guarded frame
    (∀ onEnter body
        (gBody : CallbackProg W Locus)
        (w2 : W) (p2 : CallbackProg W Locus) (f2 : ScopeFrames Locus),
      let resIS := dispatchInStepFrame ctx runA onEnter body
      let ctxG := withCallbackGuard resIS.1 runB gBody
      let ctxEnter2 := enterScopeFrame ctxG w2 runB true
      let ctxExec2 := (execCallbackProg p2 ctxEnter2 f2).1
      ContextInv resIS.1 ∧
      ContextInv ctxG ∧
      resIS.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resIS.1.activeScopeIds = ctx.activeScopeIds ∧
      resIS.1.contextId = ctx.contextId ∧
      ctx.nextScopeId < resIS.1.nextScopeId ∧
      resIS.1.nextScopeId ≤ ctxG.nextScopeId ∧
      resIS.2.2.active = false ∧
      (∀ amt : Rat, inScopeSupply resIS.2.2 amt = .error .invalidState) ∧
      inScopeClose resIS.2.2 = .error .invalidState ∧
      (∀ loc : Locus, inScopeSetOutLocus resIS.2.2 loc = .error .invalidState) ∧
      (∀ sid : Nat, ctx.nextScopeId ≤ sid → sid < resIS.1.nextScopeId →
        AllRetiredScopeOpsRejected resIS.1 sid ∧
        AllRetiredScopeOpsRejected ctxG sid ∧
        AllRetiredScopeOpsRejected ctxEnter2 sid ∧
        AllRetiredScopeOpsRejected ctxExec2 sid)) ∧
    -- (4) `outChannelPulse` / `outChannelStream` guarded frame (`conceptId = none` mints `none`; `outPulse` never sets `shouldClose`)
    (∀ onEnter body
        (gBody : CallbackProg W Locus)
        (w2 : W) (p2 : CallbackProg W Locus) (f2 : ScopeFrames Locus),
      let resOS := dispatchOutStepFrame ctx runA outKind conceptId onEnter body
      let ctxG := withCallbackGuard resOS.1 runB gBody
      let ctxEnter2 := enterScopeFrame ctxG w2 runB true
      let ctxExec2 := (execCallbackProg p2 ctxEnter2 f2).1
      ContextInv resOS.1 ∧
      ContextInv ctxG ∧
      resOS.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resOS.1.activeScopeIds = ctx.activeScopeIds ∧
      resOS.1.contextId = ctx.contextId ∧
      ctx.nextScopeId < resOS.1.nextScopeId ∧
      resOS.1.nextScopeId ≤ ctxG.nextScopeId ∧
      (conceptId = none →
        resOS.2.1.consumed = 0 ∧ resOS.2.1.newOutLocus = none ∧
        resOS.2.1.matchList = [] ∧ resOS.2.1.shouldClose = false ∧ resOS.2.2 = none) ∧
      (outKind = .outPulse → resOS.2.1.shouldClose = false) ∧
      (∀ tok : OutScopeToken Locus, resOS.2.2 = some tok → tok.active = false) ∧
      (let expectedErr := if conceptId.isNone then ApiStatus.invalidArgument else ApiStatus.invalidState
       (∀ cons : Rat, outScopeConsumeOpt resOS.2.2 cons = .error expectedErr) ∧
       outScopeCloseOpt resOS.2.2 = .error expectedErr ∧
       (∀ loc : Locus, outScopeSetOutLocusOpt resOS.2.2 loc = .error expectedErr ∧
         ∀ g : Rat, outScopeAddMatchOpt resOS.2.2 loc g = .error expectedErr)) ∧
      (∀ sid : Nat, ctx.nextScopeId ≤ sid → sid < resOS.1.nextScopeId →
        AllRetiredScopeOpsRejected resOS.1 sid ∧
        AllRetiredScopeOpsRejected ctxG sid ∧
        AllRetiredScopeOpsRejected ctxEnter2 sid ∧
        AllRetiredScopeOpsRejected ctxExec2 sid)) ∧
    -- (5) `mergeLoci` guarded frame
    (∀ onEnter body
        (gBody : CallbackProg W Locus)
        (w2 : W) (p2 : CallbackProg W Locus) (f2 : ScopeFrames Locus),
      let resM := dispatchMergeFrame ctx runA onEnter body
      let ctxG := withCallbackGuard resM.1 runB gBody
      let ctxEnter2 := enterScopeFrame ctxG w2 runB true
      let ctxExec2 := (execCallbackProg p2 ctxEnter2 f2).1
      ContextInv resM.1 ∧
      ContextInv ctxG ∧
      resM.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resM.1.activeScopeIds = ctx.activeScopeIds ∧
      resM.1.contextId = ctx.contextId ∧
      ctx.nextScopeId < resM.1.nextScopeId ∧
      resM.1.nextScopeId ≤ ctxG.nextScopeId ∧
      resM.2.2.active = false ∧
      (∀ loc : Locus, locusSinkWrite resM.2.2 loc = .error .invalidState) ∧
      (∀ sid : Nat, ctx.nextScopeId ≤ sid → sid < resM.1.nextScopeId →
        AllRetiredScopeOpsRejected resM.1 sid ∧
        AllRetiredScopeOpsRejected ctxG sid ∧
        AllRetiredScopeOpsRejected ctxEnter2 sid ∧
        AllRetiredScopeOpsRejected ctxExec2 sid)) ∧
    -- (6) Nested A -> B -> A callback stack blocks both A and B while leaving distinct C unblocked
    (let ctxA := { ctx with activeCallbackRuns := runA :: ctx.activeCallbackRuns }
     let ctxAB := { ctxA with activeCallbackRuns := runB :: ctxA.activeCallbackRuns }
     (runA ≠ 0 → ∀ dTau : Rat, ctxStepRun ctxAB runA dTau = .error .reentrantCall) ∧
     (runA ≠ 0 → ctxCancelRun ctxAB runA = .error .reentrantCall) ∧
     ctxReleaseRun ctxAB runA = ctxAB ∧
     (runB ≠ 0 → ∀ dTau : Rat, ctxStepRun ctxAB runB dTau = .error .reentrantCall) ∧
     (∀ runC : Nat, runC ≠ runA → runC ≠ runB → runC ∉ ctx.activeCallbackRuns →
       (∀ dTau : Rat, ctxStepRun ctxAB runC dTau ≠ .error .reentrantCall) ∧
       ctxCancelRun ctxAB runC ≠ .error .reentrantCall)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro onEnter body gBody w2 p2 f2
    have h := dispatchFrameCore_scope_lifetime (Rep := OpenReply Locus) ctx hinv runA runB true
      { contextId := ctx.contextId, active := true, kind := .inChannelOpen, scopeId := ctx.nextScopeId }
      onEnter (fun sid t => { openFrames := [(sid, t)] })
      (fun sid framesOut t _ =>
        let tokOut := ((framesOut.openFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
        ({ bandwidth := tokOut.bandwidth, newOutLocus := tokOut.outLocus, shouldClose := tokOut.shouldClose },
         { tokOut with active := false }))
      body gBody w2 p2 f2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, rfl,
           fun bw => by simp [dispatchOpenInFrame, dispatchFrameCore, openScopeSetBandwidth],
           by simp [dispatchOpenInFrame, dispatchFrameCore, openScopeClose],
           fun loc => by simp [dispatchOpenInFrame, dispatchFrameCore, openScopeSetOutLocus],
           h.2.2.2.2.2.2.2⟩
  · intro onEnter body gBody w2 p2 f2
    let pushScope := conceptId.isSome
    let tokIn : Option (OpenScopeToken Locus) :=
      if pushScope then
        some { contextId := ctx.contextId, active := true, kind := .outChannelOpen, scopeId := ctx.nextScopeId }
      else none
    have h := dispatchFrameCore_scope_lifetime (Rep := OpenReply Locus) ctx hinv runA runB pushScope tokIn onEnter
      (fun sid tOpt => match tOpt with
        | some t => { openFrames := [(sid, t)] }
        | none => {})
      (fun sid framesOut tOpt _ => match tOpt with
        | none => ({}, none)
        | some t =>
          let tokOut := ((framesOut.openFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
          ({ bandwidth := tokOut.bandwidth, newOutLocus := tokOut.outLocus, shouldClose := tokOut.shouldClose },
           some { tokOut with active := false }))
      body gBody w2 p2 f2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
            ?_, ?_, ?_, h.2.2.2.2.2.2.2⟩
    · intro hNone; subst hNone
      simp [dispatchOpenOutFrame, dispatchFrameCore]
    · intro tok hEq
      cases conceptId <;> simp [dispatchOpenOutFrame, dispatchFrameCore] at hEq
      subst hEq; rfl
    · refine ⟨fun bw => by cases conceptId <;> simp [dispatchOpenOutFrame, dispatchFrameCore, openScopeSetBandwidthOpt, openScopeSetBandwidth],
              by cases conceptId <;> simp [dispatchOpenOutFrame, dispatchFrameCore, openScopeCloseOpt, openScopeClose],
              fun loc => by cases conceptId <;> simp [dispatchOpenOutFrame, dispatchFrameCore, openScopeSetOutLocusOpt, openScopeSetOutLocus]⟩
  · intro onEnter body gBody w2 p2 f2
    have h := dispatchFrameCore_scope_lifetime (Rep := InStepReply Locus) ctx hinv runA runB true
      { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
      onEnter (fun sid t => { inFrames := [(sid, t)] })
      (fun sid framesOut t _ =>
        let tokOut := ((framesOut.inFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
        ({ supply := tokOut.supply, newOutLocus := tokOut.outLocus, shouldClose := tokOut.shouldClose },
         { tokOut with active := false }))
      body gBody w2 p2 f2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, rfl,
           fun amt => by simp [dispatchInStepFrame, dispatchFrameCore, inScopeSupply],
           by simp [dispatchInStepFrame, dispatchFrameCore, inScopeClose],
           fun loc => by simp [dispatchInStepFrame, dispatchFrameCore, inScopeSetOutLocus],
           h.2.2.2.2.2.2.2⟩
  · intro onEnter body gBody w2 p2 f2
    let pushScope := conceptId.isSome
    let tokIn : Option (OutScopeToken Locus) :=
      if pushScope then
        some { contextId := ctx.contextId, active := true, kind := outKind, scopeId := ctx.nextScopeId }
      else none
    have h := dispatchFrameCore_scope_lifetime (Rep := OutStepReply Locus) ctx hinv runA runB pushScope tokIn onEnter
      (fun sid tOpt => match tOpt with
        | some t => { outFrames := [(sid, t)] }
        | none => {})
      (fun sid framesOut tOpt _ => match tOpt with
        | none => ({}, none)
        | some t =>
          let tokOut := ((framesOut.outFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
          ({ consumed := tokOut.consumed, newOutLocus := tokOut.outLocus
           , matchList := tokOut.matchReports, shouldClose := tokOut.shouldClose },
           some { tokOut with active := false }))
      body gBody w2 p2 f2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
            ?_, ?_, ?_, ?_, h.2.2.2.2.2.2.2⟩
    · intro hNone; subst hNone
      simp [dispatchOutStepFrame, dispatchFrameCore]
    · intro hPulse; subst hPulse
      exact dispatchOutStepFrame_pulse_never_sets_shouldClose ctx hinv runA conceptId onEnter body
    · intro tok hEq
      cases conceptId <;> simp [dispatchOutStepFrame, dispatchFrameCore] at hEq
      subst hEq; rfl
    · refine ⟨fun cons => by cases conceptId <;> simp [dispatchOutStepFrame, dispatchFrameCore, outScopeConsumeOpt, outScopeConsume],
              by cases conceptId <;> simp [dispatchOutStepFrame, dispatchFrameCore, outScopeCloseOpt, outScopeClose],
              fun loc => ⟨by cases conceptId <;> simp [dispatchOutStepFrame, dispatchFrameCore, outScopeSetOutLocusOpt, outScopeSetOutLocus],
                          fun g => by cases conceptId <;> simp [dispatchOutStepFrame, dispatchFrameCore, outScopeAddMatchOpt, outScopeAddMatch]⟩⟩
  · intro onEnter body gBody w2 p2 f2
    have h := dispatchFrameCore_scope_lifetime ctx hinv runA runB true
      { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
      onEnter (fun sid t => { locusSinkFrames := [(sid, t)] })
      (fun sid framesOut t _ =>
        let tokOut := ((framesOut.locusSinkFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD t
        (tokOut.written, { tokOut with active := false }))
      body gBody w2 p2 f2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, rfl,
           fun loc => by simp [dispatchMergeFrame, dispatchFrameCore, locusSinkWrite],
           h.2.2.2.2.2.2.2⟩
  · dsimp only
    let ctxA := { ctx with activeCallbackRuns := runA :: ctx.activeCallbackRuns }
    let ctxAB := { ctxA with activeCallbackRuns := runB :: ctxA.activeCallbackRuns }
    have hA_mem : runA ∈ ctxAB.activeCallbackRuns := List.Mem.tail _ (List.Mem.head _)
    have hB_mem : runB ∈ ctxAB.activeCallbackRuns := List.Mem.head _
    have hGuard := api_perRun_nonReentrancy_guard ctxAB runA .noop
    refine ⟨(hGuard.1 runA hA_mem).1, (hGuard.1 runA hA_mem).2.1,
            (hGuard.1 runA hA_mem).2.2,
            (hGuard.1 runB hB_mem).1, ?_⟩
    intro runC hCA hCB hCnot
    have hCnotAB : runC ∉ ctxAB.activeCallbackRuns := by
      intro hm
      simp only [ctxAB, ctxA, List.mem_cons] at hm
      rcases hm with rfl | rfl | hrest
      · exact hCB rfl
      · exact hCA rfl
      · exact hCnot hrest
    exact ⟨(hGuard.2.2.1 runC hCnotAB).1, (hGuard.2.2.1 runC hCnotAB).2⟩

def r6Contexts : Bool :=
  let start : OutScopeToken Unit := { active := false, kind := .outStream }
  let a := dispatchOutStepFrame (ctxEmpty start 11) 1 .outStream (some 7)
    (fun w tOpt => tOpt.getD w) .noop
  let attempt := fun (ctx : MultiRunContext (OutScopeToken Unit) Unit) =>
    dispatchOutStepFrame ctx 1 .outStream (some 7) (fun w _ => w) (.callOutClose id)
  let b := attempt (ctxEmpty a.1.world 22)
  let later := attempt a.1
  let pulseRes := dispatchOutStepFrame (ctxEmpty start 11) 1 .outPulse (some 7)
    (fun w tOpt => tOpt.getD w) (.callOutClose id)
  let streamRes := dispatchOutStepFrame (ctxEmpty start 11) 1 .outStream (some 7)
    (fun w tOpt => tOpt.getD w) (.callOutClose id)
  let noneRes := dispatchOutStepFrame (ctxEmpty (Locus := Unit) start 11) 1 .outStream none
    (fun w _ => w) .noop
  let aExpInactive := match a.2.2 with | some t => !t.active | none => false
  let bScopeEq := match b.2.2 with | some t => a.1.world.scopeId == t.scopeId && t.contextId == 22 | none => false
  a.1.world.active && aExpInactive && bScopeEq &&
    a.1.world.contextId == 11 && !later.2.1.shouldClose && !b.2.1.shouldClose &&
    !pulseRes.2.1.shouldClose && streamRes.2.1.shouldClose && noneRes.2.2.isNone

theorem r6_retained_context_token : r6Contexts = true := by decide +kernel

end OGMR.ApiContract
