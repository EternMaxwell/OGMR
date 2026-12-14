import OGMR.Runtime.Adapter
import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems
import OGMR.Spec.Attr

/-!
  # OGMR.Interface.ApiContract — Heterogeneous Multi-Run `Context`, Reentrancy & Scoped Token Firewall

  Formalizes the **Surface API & Multi-Run Runtime Layer** of OGMR:
  1. **Heterogeneous Multi-Run `MultiRunContext`**:
     Multiple live `Run` instances (`runId = 1, 2, ...`, strictly distinct via `ContextInv`), each
     owning its own independent `(nM, nC, nCV, CompiledLexicon, CoreGraph, Adapter, RunConfig, RunState)`
     and machine-checked `RunInv`, all sharing ONE mutable host World `W`.
  2. **First-Class Arena-Owned `Channel` (`ChannelHandle`)**:
     - `ctxChannelGetRun`: `O(1)` owning-Run lookup (`none → none`);
     - `ctxChannelWake`: routes automatically to `ch.getRun` with zero `(run, id)` tuple;
     - Closed channels, terminal `OUT(NONE)` sinks, and terminal/released Runs return `.invalidState`
       cleanly (zero use-after-free).
  3. **Dynamic Callback-Scoped Per-Run Non-Reentrancy (`withCallbackGuard`)**:
     Entering a callback frame on `runA` sets `inCallbackRunId := some runA` and restores the prior
     guard on exit; inside the frame, `Step`, `Cancel`, and `Wake` targeting `runA` ALL return
     `.reentrantCall`, while distinct concurrent `runB ≠ runA` remains completely unblocked and isolated.
  4. **Zero-Callback `Create / Release` Lifetime Firewall & `GetState`**:
     `ctxCreateRun` and `ctxReleaseRun` NEVER invoke Adapter callbacks (`world` identically unchanged);
     `ctxRunGetState` returns `.finished` on sentinel `0` or released Runs and exact `e.state.status`
     on live Runs.
  5. **Scoped Callback Token Firewall State Machine**:
     Formalizes `OpenScopeToken`, `StepScopeToken`, and `LocusSinkToken` across active vs expired
     scopes and all three channel roles (`IN`, `OUT(concept)`, `OUT(NONE)`), proving every cell of
     the abstract permission matrix.
-/

namespace OGMR.ApiContract

open OGMR

/-- One heterogeneous `Run` slot managed inside a `MultiRunContext`, carrying its own compiled
    Lexicon, CoreGraph, Adapter, RunConfig, execution state, and machine-checked `RunInv`. -/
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

/-- A single `Context` hosts arbitrarily many heterogeneous concurrent `Run` instances
(with distinct Lexicons, Graphs, Adapters, and configurations) sharing one mutable host World $W$.
Each `Run` carries an independent execution state, its own monotonic collision-free `Channel` arena,
and its own verified `RunInv`, alongside an active callback call stack `activeCallbackRuns`. -/
@[ogmr_def interfaceModel 10 iface_multirun "Multi-Run Context and Concurrent Isolation"]
structure MultiRunContext (W Locus : Type) where
  world              : W
  nextRunId          : Nat := 1
  runs               : List (RunEntry W Locus) := []
  activeCallbackRuns : List Nat := []

/-- Context-level structural invariant: monotonic `nextRunId ≥ 1` and strictly distinct (`Nodup`) `runId`s. -/
def ContextInv {W Locus : Type} (ctx : MultiRunContext W Locus) : Prop :=
  1 ≤ ctx.nextRunId ∧
  (∀ e ∈ ctx.runs, 1 ≤ e.runId ∧ e.runId < ctx.nextRunId) ∧
  (ctx.runs.map RunEntry.runId).Nodup

def ctxEmpty {W Locus : Type} (w0 : W) : MultiRunContext W Locus :=
  { world := w0, nextRunId := 1, runs := [], activeCallbackRuns := [] }

theorem ctxEmpty_inv {W Locus : Type} (w0 : W) :
    ContextInv (ctxEmpty (Locus := Locus) w0) :=
  ⟨Nat.le_refl 1, (fun _ h => by cases h), List.Pairwise.nil⟩

/-- `Run.Create` formal mirror: allocates monotonic `runId`, binds heterogeneous `(clex, cg, adp, cfg)`,
    and constructs initial `VerifiedRun` with ZERO Adapter callbacks (`world` untouched). -/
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

/-- `Channel.GetRun` formal mirror (`none → none`, valid handle → owning `runId` in `O(1)`). -/
def ctxChannelGetRun (chOpt : Option ChannelHandle) : Option Nat :=
  chOpt.map ChannelHandle.getRun

/-- Internal helper: locate a non-released `RunEntry` by `runId`. -/
def ctxFindLiveRun {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat) :
    Option (RunEntry W Locus) :=
  ctx.runs.find? (fun e => decide (e.runId = runId) && !e.released)

/-- `Run.GetState` formal mirror: returns `.finished` on sentinel `0` or released/absent Runs,
    and exact `e.state.status` (`active` / `finished` / `cancelled`) on live Runs. -/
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
  refine ⟨hinv.1, ?_, ?_⟩
  · intro e he
    have hmem : e.runId ∈ ctx.runs.map RunEntry.runId := by
      rw [← hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e0, he0, hid⟩
    rw [← hid]
    exact hinv.2.1 e0 he0
  · dsimp only; rw [hmap]; exact hinv.2.2

/-- Dynamic callback-scoped execution wrapper modeling Core's per-Run reentrancy call stack:
    pushes `activeRunId` onto `activeCallbackRuns` for the duration of `body` (catching nested
    cross-run cycles such as `A → B → A` at arbitrary depth) and unconditionally restores the
    enclosing `activeCallbackRuns` stack on exit. -/
def withCallbackGuard {W Locus : Type} (ctx : MultiRunContext W Locus) (activeRunId : Nat)
    (body : MultiRunContext W Locus → MultiRunContext W Locus) : MultiRunContext W Locus :=
  let ctxEntered := { ctx with activeCallbackRuns := activeRunId :: ctx.activeCallbackRuns }
  let ctxInside := body ctxEntered
  { ctxInside with activeCallbackRuns := ctx.activeCallbackRuns }

/-- Shared ordered guard for Run-targeted control calls (`Run.Step`, `Run.Cancel`):
    1. Sentinel `runId = 0` → `.invalidArgument`
    2. `runId ∈ ctx.activeCallbackRuns` → `.reentrantCall` (checked BEFORE scalar/state checks)
    3. Optional extra argument validation (`extraInvalid = true`) → `.invalidArgument`
    4. Missing/released or non-`ACTIVE` Run → `.invalidState`. -/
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

/-- `Channel.Wake` formal mirror (First-Class `Channel`):
    - `none` or `ch.slotId = 0` → `.error .invalidArgument`
    - Reentrant call on owning Run (`ch.runId ∈ ctx.activeCallbackRuns`) → `.error .reentrantCall`
    - Closed channel, terminal `OUT(NONE)` sink, or non-`ACTIVE` / released Run → `.error .invalidState`
    - Active wakeable `IN` / `OUT(concept)` channel → wakes only its owning Run, leaving all other Runs & `world` untouched. -/
def ctxChannelWake {W Locus : Type}
    (ctx : MultiRunContext W Locus) (chOpt : Option ChannelHandle) :
    Except ApiStatus (MultiRunContext W Locus) :=
  match chOpt with
  | none => .error .invalidArgument
  | some ch =>
    if ch.slotId = 0 then
      .error .invalidArgument
    else if ch.runId ∈ ctx.activeCallbackRuns then
      .error .reentrantCall
    else
      match ctxFindLiveRun ctx ch.runId with
      | none => .error .invalidState
      | some e =>
        if e.state.status ≠ .active || !isOpenWakeTarget e.state ch.slotId then
          .error .invalidState
        else
          let vr : VerifiedRun e.cg W Locus := { world := ctx.world, run := e.state, inv := e.inv }
          let vr' := wakeChannelCore vr ch
          let e' : RunEntry W Locus := { e with state := vr'.run, inv := vr'.inv }
          .ok { ctx with runs := replaceRunEntry ch.runId (fun _ => e') ctx.runs }

/-- `Run.Step` formal mirror inside heterogeneous `MultiRunContext`: enforces strict per-Run
    callback-stack non-reentrancy (prior to `dTau < 0`), argument validation, and terminal-state guards. -/
def ctxStepRun {W Locus : Type}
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

/-- `Run.Cancel` formal mirror inside heterogeneous `MultiRunContext`: dispatches to the target Run's
    own `(cg, adp)` with strict per-Run callback-stack non-reentrancy and terminal-state guards. -/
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

/-- `Run.Release` formal mirror: null-safe no-op if `runId = 0` or while `runId ∈ ctx.activeCallbackRuns`
    (preventing self-destruction inside an active callback stack); ZERO callbacks (`world` untouched!). -/
def ctxReleaseRun {W Locus : Type}
    (ctx : MultiRunContext W Locus) (runId : Nat) : MultiRunContext W Locus :=
  if runId = 0 || runId ∈ ctx.activeCallbackRuns then ctx
  else { ctx with runs := replaceRunEntry runId (fun e => { e with released := true }) ctx.runs }

/-! ==========================================================================
    SECTION 1: MULTI-RUN LIFETIME, GETSTATE, ISOLATION & REENTRANCY THEOREMS
    ========================================================================== -/

theorem api_multiRun_channelHandles_disjoint (r1 r2 slot1 slot2 : Nat) (hne : r1 ≠ r2) :
    mkCh r1 slot1 ≠ mkCh r2 slot2 :=
  channelHandle_disjoint_across_runs (mkCh r1 slot1) (mkCh r2 slot2) hne

/-- `Channel.GetRun` returns `none` for sentinel `none` and projects any valid channel handle's
owning `runId` directly from the handle without scanning the Context (concrete host bindings enforce
constant-time $O(1)$ lookup and arena validity as an audited TCB obligation). -/
@[ogmr_prop iface_multirun 40 "Direct Owning-Run Projection via Channel.GetRun"]
theorem api_channelGetRun_exact (ch : ChannelHandle) :
    ctxChannelGetRun none = none ∧ ctxChannelGetRun (some ch) = some ch.runId :=
  ⟨rfl, rfl⟩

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
  refine ⟨⟨Nat.le_trans hinv.1 (Nat.le_succ _), ?_, ?_⟩, rfl⟩
  · intro e he
    rw [List.mem_append, List.mem_singleton] at he
    cases he with
    | inl h1 =>
      have hb := hinv.2.1 e h1
      exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩
    | inr h2 =>
      rw [h2]; exact ⟨hinv.1, Nat.lt_succ_self ctx.nextRunId⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hinv.2.2, List.nodup_cons.mpr ⟨(fun h => by cases h), List.Pairwise.nil⟩, ?_⟩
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

/-- `Run.Create` and `Run.Release` NEVER invoke any Adapter callback (including `openChannel`,
`stepChannel`, `closeChannel`, `mergeLoci`, or `onDiagnostic`) and never mutate host World $W$.
Creating a heterogeneous `Run` allocates a fresh collision-free `runId` while preserving
`ContextInv`; releasing any `Run` (including sentinel `0` no-op) preserves `ContextInv` and leaves
all other concurrent Runs untouched. Automatic `IN` channels open deterministically on the first
`Run.Step` call; callers wishing explicit `CANCELLED` close callbacks must call `Run.Cancel` prior
to `Run.Release`. -/
@[ogmr_prop iface_multirun 10 "Zero-Callback Run Creation and Release"]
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

/-- `Run.GetState` returns `FINISHED` for sentinel `0` or any absent/released `Run` ID, and
returns the exact live lifecycle status (`ACTIVE`, `FINISHED`, or `CANCELLED`) for every live `Run`. -/
@[ogmr_prop iface_multirun 30 "Exact Run.GetState Semantics Across Sentinel, Released, and Live Runs"]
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

theorem api_channelWake_isolates_other_runs {W Locus : Type}
    (ctx ctx' : MultiRunContext W Locus) (ch : ChannelHandle)
    (hinv : ContextInv ctx) (hok : ctxChannelWake ctx (some ch) = .ok ctx') :
    ContextInv ctx' ∧
    ctx'.world = ctx.world ∧
    ∀ otherId, otherId ≠ ch.runId → ctxFindLiveRun ctx' otherId = ctxFindLiveRun ctx otherId := by
  unfold ctxChannelWake at hok
  dsimp only at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hfind : ctxFindLiveRun ctx ch.runId with
      | none => simp [hfind] at hok
      | some e =>
        simp only [hfind] at hok
        split at hok
        · cases hok
        · injection hok with hctx'
          subst hctx'
          have he_id : e.runId = ch.runId := by
            unfold ctxFindLiveRun at hfind
            have hpred := List.find?_some hfind
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
            exact hpred.1
          have hkeep : ∀ x : RunEntry W Locus, x.runId = ch.runId →
              ({ e with state := (wakeChannelCore { world := ctx.world, run := e.state, inv := e.inv } ch).run
                      , inv := (wakeChannelCore { world := ctx.world, run := e.state, inv := e.inv } ch).inv } : RunEntry W Locus).runId = x.runId :=
            fun _ hx => he_id.trans hx.symm
          refine ⟨replaceRunEntry_preserves_contextInv ctx ctx.world ch.runId _ hkeep hinv, rfl, ?_⟩
          intro otherId hne
          exact replaceRunEntry_other_unchanged ch.runId _ hkeep ctx.runs otherId hne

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

theorem api_stepRun_isolates_other_runs {W Locus : Type}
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

theorem api_stepRun_and_cancelRun_terminal_rejected {W Locus : Type}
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

/-- Stepping, cancelling, or waking any active `Run` inside a heterogeneous multi-run `Context`
preserves context-wide invariants (`ContextInv`) and every `Run`'s `RunInv`, leaves the state of
every distinct concurrent `Run` (`otherId ≠ targetRunId`) strictly untouched, keeps `world`
unchanged on `Wake`, transitions `Run.GetState` to `CANCELLED` on `Cancel`, and rejects
`Step`/`Cancel` on any terminal (`FINISHED` / `CANCELLED`) Run with `INVALID_STATE`. -/
@[ogmr_prop iface_multirun 20 "Cross-Run State Isolation and Terminal-State Guards"]
theorem api_stepRun_preserves_all_runInv_and_contextInv {W Locus : Type} :
    (∀ (ctx ctx' : MultiRunContext W Locus) (runId : Nat) (dTau : Rat),
      ContextInv ctx → ctxStepRun ctx runId dTau = .ok ctx' →
      ContextInv ctx' ∧
      ∀ otherId, otherId ≠ runId → ctxFindLiveRun ctx' otherId = ctxFindLiveRun ctx otherId) ∧
    (∀ (ctx ctx' : MultiRunContext W Locus) (runId : Nat),
      ContextInv ctx → ctxCancelRun ctx runId = .ok ctx' →
      ContextInv ctx' ∧
      (∀ otherId, otherId ≠ runId → ctxFindLiveRun ctx' otherId = ctxFindLiveRun ctx otherId) ∧
      ctxRunGetState ctx' runId = .cancelled) ∧
    (∀ (ctx ctx' : MultiRunContext W Locus) (ch : ChannelHandle),
      ContextInv ctx → ctxChannelWake ctx (some ch) = .ok ctx' →
      ContextInv ctx' ∧ ctx'.world = ctx.world ∧
      ∀ otherId, otherId ≠ ch.runId → ctxFindLiveRun ctx' otherId = ctxFindLiveRun ctx otherId) ∧
    (∀ (ctx : MultiRunContext W Locus) (runId : Nat) (dTau : Rat) (e : RunEntry W Locus),
      runId ≠ 0 → ¬ dTau < 0 → runId ∉ ctx.activeCallbackRuns →
      ctxFindLiveRun ctx runId = some e → e.state.status ≠ .active →
      ctxStepRun ctx runId dTau = .error .invalidState ∧
      ctxCancelRun ctx runId = .error .invalidState) :=
  ⟨api_stepRun_isolates_other_runs,
   api_cancelRun_isolates_other_runs,
   api_channelWake_isolates_other_runs,
   api_stepRun_and_cancelRun_terminal_rejected⟩

/-- Non-reentrancy is enforced dynamically per `Run` via a callback call stack (`activeCallbackRuns`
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
   `activeCallbackRuns` stack. -/
@[ogmr_unit interfaceFirewall 10 iface_reentrancy "Per-Run Non-Reentrancy Guard and Guarded Callback Dispatch"]
theorem api_perRun_nonReentrancy_guard {W Locus : Type} (ctx : MultiRunContext W Locus)
    (activeRunId : Nat) (body : MultiRunContext W Locus → MultiRunContext W Locus) :
    (∀ targetId : Nat, targetId ∈ ctx.activeCallbackRuns →
      (targetId ≠ 0 → ∀ dTau : Rat, ctxStepRun ctx targetId dTau = .error .reentrantCall) ∧
      (targetId ≠ 0 → ctxCancelRun ctx targetId = .error .reentrantCall) ∧
      (∀ ch : ChannelHandle, ch.slotId ≠ 0 → ch.runId = targetId →
        ctxChannelWake ctx (some ch) = .error .reentrantCall) ∧
      ctxReleaseRun ctx targetId = ctx) ∧
    (∀ otherRunId : Nat,
      let ctxNested := { ctx with activeCallbackRuns := otherRunId :: activeRunId :: ctx.activeCallbackRuns }
      activeRunId ∈ ctxNested.activeCallbackRuns ∧ otherRunId ∈ ctxNested.activeCallbackRuns) ∧
    (∀ otherId : Nat, otherId ∉ ctx.activeCallbackRuns →
      (∀ dTau : Rat, ctxStepRun ctx otherId dTau ≠ .error .reentrantCall) ∧
      ctxCancelRun ctx otherId ≠ .error .reentrantCall ∧
      (∀ ch : ChannelHandle, ch.runId = otherId →
        ctxChannelWake ctx (some ch) ≠ .error .reentrantCall)) ∧
    (withCallbackGuard ctx activeRunId body).activeCallbackRuns = ctx.activeCallbackRuns := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro targetId hmem
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnz dTau
      unfold ctxStepRun checkRunControlGuard
      simp [hnz, hmem]
    · intro hnz
      unfold ctxCancelRun checkRunControlGuard
      simp [hnz, hmem]
    · intro ch hslot hrid
      unfold ctxChannelWake
      simp [hslot, hrid, hmem]
    · unfold ctxReleaseRun
      simp [hmem]
  · intro otherRunId
    exact ⟨List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩
  · intro otherId hnot
    refine ⟨?_, ?_, ?_⟩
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
    · intro ch hrid
      unfold ctxChannelWake; dsimp only
      split
      · intro h; cases h
      · split
        · rename_i hmem; rw [hrid] at hmem; exact False.elim (hnot hmem)
        · cases ctxFindLiveRun ctx ch.runId with
          | none => intro h; cases h
          | some e =>
            by_cases hbad : (decide (e.state.status ≠ .active) || !isOpenWakeTarget e.state ch.slotId) = true
            · simp only [hbad, ↓reduceIte]; intro h; cases h
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte]; intro h; cases h

/-! ==========================================================================
    SECTION 2: SCOPED CALLBACK TOKEN FIREWALL STATE MACHINE (`interfaceFirewall 20`)
    ========================================================================== -/

/-- Operational channel role observed by stack-frame-scoped callback tokens. -/
inductive CallbackChannelRole where
  | inCh
  | outConcept
  | outNone
  deriving DecidableEq, Repr

/-- Stack-frame-scoped token passed to `openChannel` (`OgmrOpenContext`). -/
structure OpenScopeToken (Locus : Type) where
  active      : Bool
  role        : CallbackChannelRole
  locus       : Option Locus := none
  shouldClose : Bool := false
  deriving DecidableEq, Repr

/-- Stack-frame-scoped token passed to `stepChannel` (`OgmrStepContext`). -/
structure StepScopeToken (Locus : Type) where
  active       : Bool
  role         : CallbackChannelRole
  locus        : Option Locus := none
  matchReports : List (MatchReport Locus) := []
  shouldClose  : Bool := false
  deriving Repr

/-- Stack-frame-scoped write sink passed to `mergeLoci` (`OgmrLocusSink`). -/
structure LocusSinkToken (Locus : Type) where
  active  : Bool
  written : Option Locus := none
  deriving DecidableEq, Repr

def openScopeSetLocus {Locus : Type} (tok : OpenScopeToken Locus) (loc : Locus) :
    Except ApiStatus (OpenScopeToken Locus) :=
  if !tok.active || tok.role == .outNone then .error .invalidState
  else .ok { tok with locus := some loc }

def openScopeClose {Locus : Type} (tok : OpenScopeToken Locus) :
    Except ApiStatus (OpenScopeToken Locus) :=
  if !tok.active || tok.role == .outNone then .error .invalidState
  else .ok { tok with shouldClose := true }

def stepScopeSetLocus {Locus : Type} (tok : StepScopeToken Locus) (loc : Locus) :
    Except ApiStatus (StepScopeToken Locus) :=
  if !tok.active || tok.role == .outNone then .error .invalidState
  else .ok { tok with locus := some loc }

def stepScopeAddMatch {Locus : Type} (tok : StepScopeToken Locus) (hitLocus : Locus) (gain : Rat) :
    Except ApiStatus (StepScopeToken Locus) :=
  if !tok.active || tok.role != .outConcept then .error .invalidState
  else if gain < 0 then .error .invalidArgument
  else .ok { tok with matchReports := tok.matchReports ++ [{ hitLocus := hitLocus, gain := gain }] }

def stepScopeClose {Locus : Type} (tok : StepScopeToken Locus) :
    Except ApiStatus (StepScopeToken Locus) :=
  if !tok.active || tok.role == .outNone then .error .invalidState
  else .ok { tok with shouldClose := true }

def locusSinkWrite {Locus : Type} (tok : LocusSinkToken Locus) (loc : Locus) :
    Except ApiStatus (LocusSinkToken Locus) :=
  if !tok.active then .error .invalidState
  else .ok { tok with written := some loc }

/-- Every cell of OGMR's Scoped Callback Action Matrix is enforced unconditionally by the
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
5. **`LocusSink.Write`**: succeeds iff invoked inside an active `mergeLoci` frame (`active = true`). -/
@[ogmr_unit interfaceFirewall 20 iface_scoped_tokens "Scoped Callback Token Firewall and Channel-Role Permissions"]
theorem scoped_callback_firewall_exact {Locus : Type} :
    -- (1) Out-of-scope (`active = false`) rejects ALL 6 actions with `INVALID_STATE`
    (∀ (ot : OpenScopeToken Locus) (st : StepScopeToken Locus) (lt : LocusSinkToken Locus)
       (loc : Locus) (g : Rat),
      ot.active = false → st.active = false → lt.active = false →
      openScopeSetLocus ot loc = .error .invalidState ∧
      openScopeClose ot = .error .invalidState ∧
      stepScopeSetLocus st loc = .error .invalidState ∧
      stepScopeAddMatch st loc g = .error .invalidState ∧
      stepScopeClose st = .error .invalidState ∧
      locusSinkWrite lt loc = .error .invalidState) ∧
    -- (2) Terminal `OUT(NONE)` rejects ALL 5 channel-scoped actions with `INVALID_STATE`
    (∀ (ot : OpenScopeToken Locus) (st : StepScopeToken Locus) (loc : Locus) (g : Rat),
      ot.role = .outNone → st.role = .outNone →
      openScopeSetLocus ot loc = .error .invalidState ∧
      openScopeClose ot = .error .invalidState ∧
      stepScopeSetLocus st loc = .error .invalidState ∧
      stepScopeAddMatch st loc g = .error .invalidState ∧
      stepScopeClose st = .error .invalidState) ∧
    -- (3) Active `IN` permits SetLocus/Close and rejects AddMatch with `INVALID_STATE`
    (∀ (ot : OpenScopeToken Locus) (st : StepScopeToken Locus) (loc : Locus) (g : Rat),
      ot.active = true → ot.role = .inCh → st.active = true → st.role = .inCh →
      openScopeSetLocus ot loc = .ok { ot with locus := some loc } ∧
      openScopeClose ot = .ok { ot with shouldClose := true } ∧
      stepScopeSetLocus st loc = .ok { st with locus := some loc } ∧
      stepScopeAddMatch st loc g = .error .invalidState ∧
      stepScopeClose st = .ok { st with shouldClose := true }) ∧
    -- (4) Active `OUT(concept)` permits SetLocus/Close and AddMatch iff `0 ≤ g`
    (∀ (ot : OpenScopeToken Locus) (st : StepScopeToken Locus) (loc : Locus) (g : Rat),
      ot.active = true → ot.role = .outConcept → st.active = true → st.role = .outConcept →
      openScopeSetLocus ot loc = .ok { ot with locus := some loc } ∧
      openScopeClose ot = .ok { ot with shouldClose := true } ∧
      stepScopeSetLocus st loc = .ok { st with locus := some loc } ∧
      stepScopeClose st = .ok { st with shouldClose := true } ∧
      (g < 0 → stepScopeAddMatch st loc g = .error .invalidArgument) ∧
      (¬ g < 0 → stepScopeAddMatch st loc g = .ok { st with matchReports := st.matchReports ++ [{ hitLocus := loc, gain := g }] })) ∧
    -- (5) Active `LocusSink.Write` succeeds and records the merged locus
    (∀ (lt : LocusSinkToken Locus) (loc : Locus),
      lt.active = true → locusSinkWrite lt loc = .ok { lt with written := some loc }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ot st lt loc g ho hs hl
    simp [openScopeSetLocus, openScopeClose, stepScopeSetLocus, stepScopeAddMatch, stepScopeClose,
          locusSinkWrite, ho, hs, hl]
  · intro ot st loc g ho hs
    simp [openScopeSetLocus, openScopeClose, stepScopeSetLocus, stepScopeAddMatch, stepScopeClose, ho, hs]
  · intro ot st loc g hoa hor hsa hsr
    simp [openScopeSetLocus, openScopeClose, stepScopeSetLocus, stepScopeAddMatch, stepScopeClose,
          hoa, hor, hsa, hsr]
  · intro ot st loc g hoa hor hsa hsr
    refine ⟨by simp [openScopeSetLocus, hoa, hor],
            by simp [openScopeClose, hoa, hor],
            by simp [stepScopeSetLocus, hsa, hsr],
            by simp [stepScopeClose, hsa, hsr],
            fun hneg => by simp [stepScopeAddMatch, hsa, hsr, hneg],
            fun hnn => by simp [stepScopeAddMatch, hsa, hsr, hnn]⟩
  · intro lt loc hl
    simp [locusSinkWrite, hl]

/-- **Arena Lifetime (Host-Binding ABI Obligation) & `Channel.Wake` Guard Precedence**:
In concrete raw-pointer bindings, every `Channel` is allocated inside its owning `Run`'s arena so
closed channels and terminal `OUT(NONE)` sinks remain memory-valid until `Run.Release` (callers must
NOT dereference a `Channel` handle after its owning `Run` has been released). In the formal handle
model `ctxChannelWake`, error precedence is checked in strict order:
1. Sentinel `none` or `ch.slotId = 0` returns `INVALID_ARGUMENT`;
2. Otherwise, if `ch.runId ∈ ctx.activeCallbackRuns`, returns `REENTRANT_CALL` *before* inspecting
   whether the owning `Run` or target channel is live/active/wakeable;
3. Otherwise (`ch.slotId ≠ 0` and `ch.runId ∉ ctx.activeCallbackRuns`), an absent/released `Run` ID,
   a non-`ACTIVE` `Run`, a closed channel, or a terminal `OUT(NONE)` sink returns `INVALID_STATE`. -/
@[ogmr_unit interfaceFirewall 30 iface_wake_exclusion "Arena-Safe Closed and Terminal-Sink Channel Rejection"]
theorem api_channelWake_closed_or_unhandled_returns_invalidState {W Locus : Type}
    (ctx : MultiRunContext W Locus) :
    ctxChannelWake ctx none = .error .invalidArgument ∧
    (∀ ch : ChannelHandle, ch.slotId = 0 →
      ctxChannelWake ctx (some ch) = .error .invalidArgument) ∧
    (∀ ch : ChannelHandle, ch.slotId ≠ 0 → ch.runId ∈ ctx.activeCallbackRuns →
      ctxChannelWake ctx (some ch) = .error .reentrantCall) ∧
    (∀ ch : ChannelHandle, ch.slotId ≠ 0 → ch.runId ∉ ctx.activeCallbackRuns →
      ctxFindLiveRun ctx ch.runId = none →
      ctxChannelWake ctx (some ch) = .error .invalidState) ∧
    (∀ (ch : ChannelHandle) (e : RunEntry W Locus),
      ch.slotId ≠ 0 → ch.runId ∉ ctx.activeCallbackRuns →
      ctxFindLiveRun ctx ch.runId = some e →
      (e.state.status ≠ .active ∨ isOpenWakeTarget e.state ch.slotId = false) →
      ctxChannelWake ctx (some ch) = .error .invalidState) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro ch hz; unfold ctxChannelWake; simp [hz]
  · intro ch hslot hre; unfold ctxChannelWake; simp [hslot, hre]
  · intro ch hslot hnre hnone; unfold ctxChannelWake; simp [hslot, hnre, hnone]
  · intro ch e hslot hnre hfind hbad
    unfold ctxChannelWake
    simp only [hslot, ↓reduceIte, hnre, hfind]
    cases hbad with
    | inl hst => simp [hst]
    | inr hwt => simp [hwt]

/-! ==========================================================================
    SECTION 3: GUARDED CALLBACK DISPATCH & CONCRETE CLOSED/UNHANDLED WAKE EXCLUSION
    ========================================================================== -/

/-- Guarded execution frame for an `openChannel` callback: pushes `runId` onto
    `activeCallbackRuns`, allocates an active `OpenScopeToken` for `role`, invokes the callback
    body, restores the enclosing `activeCallbackRuns` stack, and returns the **expired**
    (`active := false`) post-return token along with the extracted `OpenReply`. -/
def dispatchOpenFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (role : CallbackChannelRole)
    (body : MultiRunContext W Locus → OpenScopeToken Locus →
            MultiRunContext W Locus × OpenScopeToken Locus × Bandwidth Rat) :
    MultiRunContext W Locus × OpenReply Locus × OpenScopeToken Locus :=
  let ctxEntered := { ctx with activeCallbackRuns := runId :: ctx.activeCallbackRuns }
  let tokIn : OpenScopeToken Locus := { active := true, role := role }
  let (ctxOut, tokOut, effB) := body ctxEntered tokIn
  let ctxRestored := { ctxOut with activeCallbackRuns := ctx.activeCallbackRuns }
  let reply : OpenReply Locus :=
    { effectiveB := effB, newLocus := tokOut.locus, shouldClose := tokOut.shouldClose }
  (ctxRestored, reply, { tokOut with active := false })

/-- Guarded execution frame for a `stepChannel` callback: pushes `runId` onto
    `activeCallbackRuns`, allocates an active `StepScopeToken` for `role`, invokes the callback
    body, restores the enclosing `activeCallbackRuns` stack, and returns the **expired**
    (`active := false`) post-return token along with the extracted `StepReply`. -/
def dispatchStepFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (role : CallbackChannelRole)
    (body : MultiRunContext W Locus → StepScopeToken Locus →
            MultiRunContext W Locus × StepScopeToken Locus × Rat) :
    MultiRunContext W Locus × StepReply Locus × StepScopeToken Locus :=
  let ctxEntered := { ctx with activeCallbackRuns := runId :: ctx.activeCallbackRuns }
  let tokIn : StepScopeToken Locus := { active := true, role := role }
  let (ctxOut, tokOut, amt) := body ctxEntered tokIn
  let ctxRestored := { ctxOut with activeCallbackRuns := ctx.activeCallbackRuns }
  let reply : StepReply Locus :=
    { amount := amt, newLocus := tokOut.locus
    , matchList := tokOut.matchReports, shouldClose := tokOut.shouldClose }
  (ctxRestored, reply, { tokOut with active := false })

/-- Guarded execution frame for a `mergeLoci` callback: pushes `runId` onto
    `activeCallbackRuns`, allocates an active `LocusSinkToken`, invokes the callback body,
    restores the enclosing `activeCallbackRuns` stack, and returns the **expired**
    (`active := false`) post-return token along with the written locus option. -/
def dispatchMergeFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (body : MultiRunContext W Locus → LocusSinkToken Locus →
            MultiRunContext W Locus × LocusSinkToken Locus) :
    MultiRunContext W Locus × Option Locus × LocusSinkToken Locus :=
  let ctxEntered := { ctx with activeCallbackRuns := runId :: ctx.activeCallbackRuns }
  let tokIn : LocusSinkToken Locus := { active := true }
  let (ctxOut, tokOut) := body ctxEntered tokIn
  let ctxRestored := { ctxOut with activeCallbackRuns := ctx.activeCallbackRuns }
  (ctxRestored, tokOut.written, { tokOut with active := false })

/-- Guarded callback dispatch (`dispatchOpenFrame`, `dispatchStepFrame`, `dispatchMergeFrame`)
restores `activeCallbackRuns` on exit, expires every returned scope token (`active = false`) so
retained tokens reject all scoped operations with `INVALID_STATE`, and enforces arbitrary-depth
nested cross-run reentrancy (`A → B → A`) blocking both `A` and `B` while leaving distinct `C` free. -/
@[ogmr_prop iface_reentrancy 10 "Arbitrary-Depth Nested Reentrancy (A -> B -> A) and Post-Return Token Expiration"]
theorem api_guardedDispatch_reentrancy_and_scope_lifetime {W Locus : Type}
    (ctx : MultiRunContext W Locus) (runA runB : Nat) (role : CallbackChannelRole) :
    -- (1) Post-return stack restoration & token expiration for open/step/merge frames
    (∀ body (loc : Locus),
      let resO := dispatchOpenFrame ctx runA role body
      resO.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resO.2.2.active = false ∧
      openScopeSetLocus resO.2.2 loc = .error .invalidState ∧
      openScopeClose resO.2.2 = .error .invalidState) ∧
    (∀ body (loc : Locus) (g : Rat),
      let resS := dispatchStepFrame ctx runA role body
      resS.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resS.2.2.active = false ∧
      stepScopeSetLocus resS.2.2 loc = .error .invalidState ∧
      stepScopeAddMatch resS.2.2 loc g = .error .invalidState ∧
      stepScopeClose resS.2.2 = .error .invalidState) ∧
    (∀ body (loc : Locus),
      let resM := dispatchMergeFrame ctx runA body
      resM.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resM.2.2.active = false ∧
      locusSinkWrite resM.2.2 loc = .error .invalidState) ∧
    -- (2) Nested A -> B -> A callback stack blocks both A and B while leaving distinct C unblocked
    (let ctxA := { ctx with activeCallbackRuns := runA :: ctx.activeCallbackRuns }
     let ctxAB := { ctxA with activeCallbackRuns := runB :: ctxA.activeCallbackRuns }
     (runA ≠ 0 → ∀ dTau : Rat, ctxStepRun ctxAB runA dTau = .error .reentrantCall) ∧
     (runA ≠ 0 → ctxCancelRun ctxAB runA = .error .reentrantCall) ∧
     (∀ ch : ChannelHandle, ch.slotId ≠ 0 → ch.runId = runA →
       ctxChannelWake ctxAB (some ch) = .error .reentrantCall) ∧
     ctxReleaseRun ctxAB runA = ctxAB ∧
     (runB ≠ 0 → ∀ dTau : Rat, ctxStepRun ctxAB runB dTau = .error .reentrantCall) ∧
     (∀ runC : Nat, runC ≠ runA → runC ≠ runB → runC ∉ ctx.activeCallbackRuns →
       (∀ dTau : Rat, ctxStepRun ctxAB runC dTau ≠ .error .reentrantCall) ∧
       ctxCancelRun ctxAB runC ≠ .error .reentrantCall)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro body loc
    dsimp only [dispatchOpenFrame]
    exact ⟨rfl, rfl, by simp [openScopeSetLocus], by simp [openScopeClose]⟩
  · intro body loc g
    dsimp only [dispatchStepFrame]
    exact ⟨rfl, rfl, by simp [stepScopeSetLocus], by simp [stepScopeAddMatch], by simp [stepScopeClose]⟩
  · intro body loc
    dsimp only [dispatchMergeFrame]
    exact ⟨rfl, rfl, by simp [locusSinkWrite]⟩
  · dsimp only
    let ctxA := { ctx with activeCallbackRuns := runA :: ctx.activeCallbackRuns }
    let ctxAB := { ctxA with activeCallbackRuns := runB :: ctxA.activeCallbackRuns }
    have hA_mem : runA ∈ ctxAB.activeCallbackRuns := List.Mem.tail _ (List.Mem.head _)
    have hB_mem : runB ∈ ctxAB.activeCallbackRuns := List.Mem.head _
    have hGuard := api_perRun_nonReentrancy_guard ctxAB runA id
    refine ⟨(hGuard.1 runA hA_mem).1, (hGuard.1 runA hA_mem).2.1,
            (hGuard.1 runA hA_mem).2.2.1, (hGuard.1 runA hA_mem).2.2.2,
            (hGuard.1 runB hB_mem).1, ?_⟩
    intro runC hCA hCB hCnot
    have hCnotAB : runC ∉ ctxAB.activeCallbackRuns := by
      intro hm
      simp only [ctxAB, ctxA, List.mem_cons] at hm
      rcases hm with rfl | rfl | hrest
      · exact hCB rfl
      · exact hCA rfl
      · exact hCnot hrest
    exact ⟨(hGuard.2.2.1 runC hCnotAB).1, (hGuard.2.2.1 runC hCnotAB).2.1⟩

/-- For any live `RunEntry e` whose `runId` is not reentrant, calling `ctxChannelWake` on any
closed `IN` channel, any closed `OUT(concept)` channel, or any terminal `OUT(NONE)` channel (open
or closed) stored inside `e` unconditionally returns `INVALID_STATE` via `ChannelIdInv`. -/
@[ogmr_prop iface_wake_exclusion 10 "Concrete ChannelIdInv-Backed Rejection of Closed and OUT(NONE) Channels"]
theorem api_channelWake_rejects_closed_and_unhandled_concrete {W Locus : Type}
    (ctx : MultiRunContext W Locus) (e : RunEntry W Locus)
    (hfind : ctxFindLiveRun ctx e.runId = some e)
    (hnre : e.runId ∉ ctx.activeCallbackRuns) :
    (∀ c ∈ e.state.inChannels, c.closed = true → c.channelId ≠ 0 →
      ctxChannelWake ctx (some (mkCh e.runId c.channelId)) = .error .invalidState) ∧
    (∀ c ∈ e.state.outChannels, c.closed = true → c.channelId ≠ 0 →
      ctxChannelWake ctx (some (mkCh e.runId c.channelId)) = .error .invalidState) ∧
    (∀ u ∈ e.state.unhandledChs, u.channelId ≠ 0 →
      ctxChannelWake ctx (some (mkCh e.runId u.channelId)) = .error .invalidState) := by
  have hex := isOpenWakeTarget_false_of_closed_or_unhandled e.state e.inv.2.2.2
  have hbase := (api_channelWake_closed_or_unhandled_returns_invalidState ctx).2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hcl hnz
    exact hbase (mkCh e.runId c.channelId) e hnz hnre hfind (Or.inr (hex.1 c hc hcl))
  · intro c hc hcl hnz
    exact hbase (mkCh e.runId c.channelId) e hnz hnre hfind (Or.inr (hex.2.1 c hc hcl))
  · intro u hu hnz
    exact hbase (mkCh e.runId u.channelId) e hnz hnre hfind (Or.inr (hex.2.2 u hu))

/-- Complete argument-error and missing-Run guards on `ctxStepRun` and `ctxCancelRun`:
sentinel `0` returns `INVALID_ARGUMENT`; negative $\Delta\tau$ (when not reentrant) returns
`INVALID_ARGUMENT`; any absent or released `Run` ID returns `INVALID_STATE`. -/
@[ogmr_prop iface_multirun 50 "Sentinel-Zero, Negative-dTau, and Missing-Run Control Guards"]
theorem api_stepRun_cancelRun_guards_complete {W Locus : Type}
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

end OGMR.ApiContract
