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
Hosts assign distinct context IDs when sharing tokens across contexts. Same-thread allocator
callback reentry into a mutable builder returns `REENTRANT_CALL`.
Each `Run` carries an independent execution state, its own monotonic collision-free `Channel` arena,
and its own verified `RunInv`, alongside an active callback call stack `activeCallbackRuns`. -/
@[ogmr_def interfaceModel 10 iface_multirun "Multi-Run Context and Concurrent Isolation"]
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

-- The C binding spells the mutable-builder allocator reentry result OGMR_STATUS_REENTRANT_CALL.
def ctxEmpty {W Locus : Type} (w0 : W) (ctxId : Nat := 0) : MultiRunContext W Locus :=
  { contextId := ctxId, world := w0, nextRunId := 1, runs := [], activeCallbackRuns := [], nextScopeId := 1, activeScopeIds := [] }

abbrev emptyContext {W Locus : Type} (w0 : W) (ctxId : Nat := 0) : MultiRunContext W Locus :=
  ctxEmpty w0 ctxId

theorem ctxEmpty_inv {W Locus : Type} (w0 : W) (ctxId : Nat := 0) :
    ContextInv (ctxEmpty (Locus := Locus) w0 ctxId) :=
  ⟨Nat.le_refl 1, (fun _ h => by cases h), List.Pairwise.nil, Nat.le_refl 1, (fun _ h => by cases h)⟩

/-- Bind the owning context once, before any callback can expose a channel.
    Run and slot numbers are local to this context. -/
def contextAdapter {nM nC : Nat} {W L : Type} (owner : Nat) (a : Adapter nM nC W L) :
    Adapter nM nC W L :=
  let stamp := fun h : ChannelHandle => { h with contextId := owner }
  { a with
    openChannel := fun w i => a.openChannel w { i with channel := stamp i.channel }
    stepChannel := fun w i => a.stepChannel w { i with channel := stamp i.channel }
    closeChannel := fun w i => a.closeChannel w { i with channel := stamp i.channel }
    onDiagnostic := fun w d => a.onDiagnostic w { d with channel := d.channel.map stamp } }

/-- `Run.Create` formal mirror: allocates monotonic `runId`, binds heterogeneous `(clex, cg, adp, cfg)`,
    and constructs initial `VerifiedRun` with ZERO Adapter callbacks (`world` untouched). -/
def ctxCreateRun {nM nC nCV : Nat} {W Locus : Type}
    (ctx : MultiRunContext W Locus)
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (initLocus : Locus) (sourceTag : Nat := 0) :
    MultiRunContext W Locus × Nat :=
  let rid := ctx.nextRunId
  let vr0 := createRunCore cg ctx.world initLocus sourceTag rid ctx.contextId
  let entry : RunEntry W Locus :=
    { runId := rid
    , nM := nM
    , nC := nC
    , nCV := nCV
    , clex := clex
    , cg := cg
    , adp := contextAdapter ctx.contextId adp
    , cfg := cfg
    , state := vr0.run
    , inv := vr0.inv
    , released := false }
  ({ ctx with nextRunId := rid + 1, runs := ctx.runs ++ [entry] }, rid)

/-- `Channel.GetRun` formal mirror (`none → none`, valid handle → owning `runId` in `O(1)`). -/
def ctxChannelGetRun {W L : Type} (ctx : MultiRunContext W L) (chOpt : Option ChannelHandle) : Option Nat :=
  chOpt.bind fun ch => if ch.contextId = ctx.contextId then some ch.getRun else none

/-- Different context IDs distinguish handles even when both arenas assign the same
    run and slot numbers. -/
@[ogmr_prop iface_multirun 45 "Channel Identity Across Contexts"]
theorem channelHandle_disjoint_across_contexts (a b : ChannelHandle)
    (h : a.contextId ≠ b.contextId) : a ≠ b :=
  fun he => h (congrArg ChannelHandle.contextId he)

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
  refine ⟨hinv.1, ?_, ?_, hinv.2.2.2.1, hinv.2.2.2.2⟩
  · intro e he
    have hmem : e.runId ∈ ctx.runs.map RunEntry.runId := by
      rw [← hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e0, he0, hid⟩
    rw [← hid]
    exact hinv.2.1 e0 he0
  · dsimp only; rw [hmap]; exact hinv.2.2.1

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
    - A foreign context ID → `.error .invalidState`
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
    else if ch.contextId ≠ ctx.contextId then
      .error .invalidState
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
    mkCh 0 r1 slot1 ≠ mkCh 0 r2 slot2 :=
  channelHandle_disjoint_across_runs (mkCh 0 r1 slot1) (mkCh 0 r2 slot2) hne

/-- `Channel.GetRun` returns `none` for a missing or foreign handle and projects a local handle's
owning `runId` directly from the handle without scanning the Context (concrete host bindings enforce
constant-time $O(1)$ lookup and arena validity as an audited TCB obligation). -/
@[ogmr_prop iface_multirun 40 "Direct Owning-Run Projection via Channel.GetRun"]
theorem api_channelGetRun_exact {W L : Type} (ctx : MultiRunContext W L) (ch : ChannelHandle) :
    ctxChannelGetRun ctx none = none ∧ ctxChannelGetRun ctx (some ch) =
      if ch.contextId = ctx.contextId then some ch.runId else none :=
  ⟨rfl, rfl⟩

/-- A foreign handle with a nonzero slot cannot wake a channel or reveal a local run. -/
@[ogmr_prop iface_wake_exclusion 20 "Foreign Channel Rejection"]
theorem ctxChannelWake_rejects_foreign_context {W L : Type} (ctx : MultiRunContext W L)
    (ch : ChannelHandle) (h : ch.contextId ≠ ctx.contextId) (hs : ch.slotId ≠ 0) :
    ctxChannelWake ctx (some ch) = .error .invalidState ∧ ctxChannelGetRun ctx (some ch) = none := by
  simp [ctxChannelWake, ctxChannelGetRun, h, hs]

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

/-- Stepping, cancelling, or waking any active `Run` inside a heterogeneous multi-run `Context`
preserves context-wide invariants (`ContextInv`) and every `Run`'s `RunInv`, leaves the state of
every distinct concurrent `Run` (`otherId ≠ targetRunId`) strictly untouched, keeps `world`
unchanged on `Wake`, transitions `Run.GetState` to `CANCELLED` on `Cancel`, and applies ordered guards.
For nonzero Run IDs, reentry yields `REENTRANT_CALL` before negative Step durations yield
`INVALID_ARGUMENT`. Otherwise Step and Cancel on terminal Runs yield `INVALID_STATE`. -/
@[ogmr_prop iface_multirun 20 "Cross-Run State Isolation and Terminal-State Guards"]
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

/-! ==========================================================================
    SECTION 2: SCOPED CALLBACK TOKEN FIREWALL STATE MACHINE (`interfaceFirewall 20`)
    ========================================================================== -/

/-- Operational channel role observed by stack-frame-scoped callback tokens. -/
inductive CallbackChannelRole where
  | inCh
  | outConcept
  | outNone
  deriving DecidableEq, Repr

/-- Stack-frame-scoped token passed to `openChannel` (`OgmrOpenContext`), tagged with a
    monotonic per-invocation `scopeId` so retained tokens cannot survive frame exit or alias later calls. -/
structure OpenScopeToken (Locus : Type) where
  contextId : Nat := 0
  active      : Bool
  role        : CallbackChannelRole
  scopeId     : Nat := 0
  locus       : Option Locus := none
  shouldClose : Bool := false
  deriving DecidableEq, Repr

/-- Stack-frame-scoped token passed to `stepChannel` (`OgmrStepContext`), tagged with a
    monotonic per-invocation `scopeId` so retained tokens cannot survive frame exit or alias later calls. -/
structure StepScopeToken (Locus : Type) where
  contextId : Nat := 0
  active       : Bool
  role         : CallbackChannelRole
  scopeId      : Nat := 0
  locus        : Option Locus := none
  matchReports : List (MatchReport Locus) := []
  shouldClose  : Bool := false
  deriving Repr

/-- Stack-frame-scoped write sink passed to `mergeLoci` (`OgmrLocusSink`), tagged with a
    monotonic per-invocation `scopeId` so retained tokens cannot survive frame exit or alias later calls. -/
structure LocusSinkToken (Locus : Type) where
  contextId : Nat := 0
  active  : Bool
  scopeId : Nat := 0
  written : Option Locus := none
  deriving DecidableEq, Repr

abbrev MergeScopeToken := LocusSinkToken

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

/-- Context-liveness-checked scoped operations enforcing that `tok.scopeId` belongs to the
    currently active frame stack (`ctx.activeScopeIds`), rejecting even tokens copied into `world`
    with `active = true` once their enclosing callback frame exits (or across later invocations). -/
def ctxOpenScopeSetLocus {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : OpenScopeToken Locus) (loc : Locus) : Except ApiStatus (OpenScopeToken Locus) :=
  if tok.contextId ≠ ctx.contextId ∨ tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else openScopeSetLocus tok loc

def ctxOpenScopeClose {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : OpenScopeToken Locus) : Except ApiStatus (OpenScopeToken Locus) :=
  if tok.contextId ≠ ctx.contextId ∨ tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else openScopeClose tok

def ctxStepScopeSetLocus {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : StepScopeToken Locus) (loc : Locus) : Except ApiStatus (StepScopeToken Locus) :=
  if tok.contextId ≠ ctx.contextId ∨ tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else stepScopeSetLocus tok loc

def ctxStepScopeAddMatch {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : StepScopeToken Locus) (hitLocus : Locus) (gain : Rat) :
    Except ApiStatus (StepScopeToken Locus) :=
  if tok.contextId ≠ ctx.contextId ∨ tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else stepScopeAddMatch tok hitLocus gain

def ctxStepScopeClose {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : StepScopeToken Locus) : Except ApiStatus (StepScopeToken Locus) :=
  if tok.contextId ≠ ctx.contextId ∨ tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else stepScopeClose tok

def ctxLocusSinkWrite {W Locus : Type} (ctx : MultiRunContext W Locus)
    (tok : LocusSinkToken Locus) (loc : Locus) : Except ApiStatus (LocusSinkToken Locus) :=
  if tok.contextId ≠ ctx.contextId ∨ tok.scopeId ∉ ctx.activeScopeIds then .error .invalidState
  else locusSinkWrite tok loc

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
2. A foreign `contextId` returns `INVALID_STATE`.
3. Otherwise, if `ch.runId ∈ ctx.activeCallbackRuns`, returns `REENTRANT_CALL` *before* inspecting
   whether the owning `Run` or target channel is live/active/wakeable;
4. Otherwise (`ch.slotId ≠ 0` and `ch.runId ∉ ctx.activeCallbackRuns`), an absent/released `Run` ID,
   a non-`ACTIVE` `Run`, a closed channel, or a terminal `OUT(NONE)` sink returns `INVALID_STATE`. -/
@[ogmr_unit interfaceFirewall 30 iface_wake_exclusion "Arena-Safe Closed and Terminal-Sink Channel Rejection"]
theorem api_channelWake_closed_or_unhandled_returns_invalidState {W Locus : Type}
    (ctx : MultiRunContext W Locus) :
    ctxChannelWake ctx none = .error .invalidArgument ∧
    (∀ ch : ChannelHandle, ch.slotId = 0 →
      ctxChannelWake ctx (some ch) = .error .invalidArgument) ∧
    (∀ ch : ChannelHandle, ch.slotId ≠ 0 → ch.contextId = ctx.contextId → ch.runId ∈ ctx.activeCallbackRuns →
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
  · intro ch hslot hctx hre; unfold ctxChannelWake; simp [hslot, hctx, hre]
  · intro ch hslot hnre hnone; unfold ctxChannelWake; simp [hslot, hnre, hnone]
  · intro ch e hslot hnre hfind hbad
    unfold ctxChannelWake
    simp only [hslot, ↓reduceIte, hnre, hfind]
    split
    · rfl
    cases hbad with
    | inl hst => simp [hst]
    | inr hwt => simp [hwt]

/-! ==========================================================================
    SECTION 3: STRUCTURED GUARDED CALLBACK DISPATCH & NESTED SCOPE MONOTONICITY
    ========================================================================== -/

/-- Live stack-frame token records indexed by monotonic `scopeId`. -/
structure ScopeFrames (Locus : Type) where
  openFrames  : List (Nat × OpenScopeToken Locus) := []
  stepFrames  : List (Nat × StepScopeToken Locus) := []
  mergeFrames : List (Nat × LocusSinkToken Locus) := []

private def updateFrameById {α : Type} (sid : Nat) (f : α → Except ApiStatus α) :
    List (Nat × α) → List (Nat × α)
  | [] => []
  | (k, v) :: rest =>
    if k = sid then (k, (f v).toOption.getD v) :: rest
    else (k, v) :: updateFrameById sid f rest

/-- Structured, arbitrarily nestable host callback program over a `MultiRunContext`.
    Callbacks may arbitrarily mutate host `world` (including stashing copies of active tokens),
    invoke context-checked scoped token operations on any token read from `world`, and invoke
    arbitrarily nested `open`/`step`/`merge` callback frames — while structurally preventing
    any rollback of `MultiRunContext.nextScopeId` or forgery of `activeScopeIds`. -/
inductive CallbackProg (W Locus : Type) where
  | noop
  | updateWorld (f : W → W)
  | seq (p1 p2 : CallbackProg W Locus)
  | callOpenSetLocus (getTok : W → OpenScopeToken Locus) (getLoc : W → Locus)
  | callOpenClose (getTok : W → OpenScopeToken Locus)
  | callStepSetLocus (getTok : W → StepScopeToken Locus) (getLoc : W → Locus)
  | callStepAddMatch (getTok : W → StepScopeToken Locus) (getLoc : W → Locus) (getGain : W → Rat)
  | callStepClose (getTok : W → StepScopeToken Locus)
  | callLocusWrite (getTok : W → LocusSinkToken Locus) (getLoc : W → Locus)
  | nestedOpen (runId : Nat) (role : CallbackChannelRole)
      (onEnter : W → OpenScopeToken Locus → W) (body : CallbackProg W Locus)
      (effB : W → Bandwidth Rat) (onExit : W → OpenReply Locus → W)
  | nestedStep (runId : Nat) (role : CallbackChannelRole)
      (onEnter : W → StepScopeToken Locus → W) (body : CallbackProg W Locus)
      (amt : W → Rat) (onExit : W → StepReply Locus → W)
  | nestedMerge (runId : Nat)
      (onEnter : W → LocusSinkToken Locus → W) (body : CallbackProg W Locus)
      (onExit : W → Option Locus → W)

/-- Execute a `CallbackProg` while monotonically threading `nextScopeId` and strictly scoping
    `activeCallbackRuns`, `activeScopeIds`, and live `ScopeFrames` across arbitrary nesting depth. -/
def execCallbackProg {W Locus : Type} :
    CallbackProg W Locus → MultiRunContext W Locus → ScopeFrames Locus →
    MultiRunContext W Locus × ScopeFrames Locus
  | .noop, ctx, frames => (ctx, frames)
  | .updateWorld f, ctx, frames => ({ ctx with world := f ctx.world }, frames)
  | .seq p1 p2, ctx, frames =>
    let (ctx1, frames1) := execCallbackProg p1 ctx frames
    execCallbackProg p2 ctx1 frames1
  | .callOpenSetLocus getTok getLoc, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with openFrames := updateFrameById tok.scopeId (fun t => openScopeSetLocus t (getLoc ctx.world)) frames.openFrames })
    else (ctx, frames)
  | .callOpenClose getTok, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with openFrames := updateFrameById tok.scopeId openScopeClose frames.openFrames })
    else (ctx, frames)
  | .callStepSetLocus getTok getLoc, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with stepFrames := updateFrameById tok.scopeId (fun t => stepScopeSetLocus t (getLoc ctx.world)) frames.stepFrames })
    else (ctx, frames)
  | .callStepAddMatch getTok getLoc getGain, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with stepFrames := updateFrameById tok.scopeId (fun t => stepScopeAddMatch t (getLoc ctx.world) (getGain ctx.world)) frames.stepFrames })
    else (ctx, frames)
  | .callStepClose getTok, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with stepFrames := updateFrameById tok.scopeId stepScopeClose frames.stepFrames })
    else (ctx, frames)
  | .callLocusWrite getTok getLoc, ctx, frames =>
    let tok := getTok ctx.world
    if tok.contextId = ctx.contextId ∧ tok.scopeId ∈ ctx.activeScopeIds then
      (ctx, { frames with mergeFrames := updateFrameById tok.scopeId (fun t => locusSinkWrite t (getLoc ctx.world)) frames.mergeFrames })
    else (ctx, frames)
  | .nestedOpen runId role onEnter body effB onExit, ctx, frames =>
    let sid := ctx.nextScopeId
    let tokIn : OpenScopeToken Locus := { contextId := ctx.contextId, active := true, role := role, scopeId := sid }
    let ctxEntered : MultiRunContext W Locus :=
      { ctx with
        world              := onEnter ctx.world tokIn
        activeCallbackRuns := runId :: ctx.activeCallbackRuns
        nextScopeId        := sid + 1
        activeScopeIds     := sid :: ctx.activeScopeIds }
    let framesEntered : ScopeFrames Locus :=
      { frames with openFrames := (sid, tokIn) :: frames.openFrames }
    let (ctxOut, framesOut) := execCallbackProg body ctxEntered framesEntered
    let tokOut := ((framesOut.openFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
    let reply : OpenReply Locus :=
      { effectiveB := effB ctxOut.world, newLocus := tokOut.locus, shouldClose := tokOut.shouldClose }
    let ctxRestored : MultiRunContext W Locus :=
      { ctxOut with
        world              := onExit ctxOut.world reply
        activeCallbackRuns := ctx.activeCallbackRuns
        activeScopeIds     := ctx.activeScopeIds }
    let framesRestored : ScopeFrames Locus :=
      { framesOut with openFrames := framesOut.openFrames.filter (fun p => p.1 != sid) }
    (ctxRestored, framesRestored)
  | .nestedStep runId role onEnter body amt onExit, ctx, frames =>
    let sid := ctx.nextScopeId
    let tokIn : StepScopeToken Locus := { contextId := ctx.contextId, active := true, role := role, scopeId := sid }
    let ctxEntered : MultiRunContext W Locus :=
      { ctx with
        world              := onEnter ctx.world tokIn
        activeCallbackRuns := runId :: ctx.activeCallbackRuns
        nextScopeId        := sid + 1
        activeScopeIds     := sid :: ctx.activeScopeIds }
    let framesEntered : ScopeFrames Locus :=
      { frames with stepFrames := (sid, tokIn) :: frames.stepFrames }
    let (ctxOut, framesOut) := execCallbackProg body ctxEntered framesEntered
    let tokOut := ((framesOut.stepFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
    let reply : StepReply Locus :=
      { amount := amt ctxOut.world, newLocus := tokOut.locus
      , matchList := tokOut.matchReports, shouldClose := tokOut.shouldClose }
    let ctxRestored : MultiRunContext W Locus :=
      { ctxOut with
        world              := onExit ctxOut.world reply
        activeCallbackRuns := ctx.activeCallbackRuns
        activeScopeIds     := ctx.activeScopeIds }
    let framesRestored : ScopeFrames Locus :=
      { framesOut with stepFrames := framesOut.stepFrames.filter (fun p => p.1 != sid) }
    (ctxRestored, framesRestored)
  | .nestedMerge runId onEnter body onExit, ctx, frames =>
    let sid := ctx.nextScopeId
    let tokIn : LocusSinkToken Locus := { contextId := ctx.contextId, active := true, scopeId := sid }
    let ctxEntered : MultiRunContext W Locus :=
      { ctx with
        world              := onEnter ctx.world tokIn
        activeCallbackRuns := runId :: ctx.activeCallbackRuns
        nextScopeId        := sid + 1
        activeScopeIds     := sid :: ctx.activeScopeIds }
    let framesEntered : ScopeFrames Locus :=
      { frames with mergeFrames := (sid, tokIn) :: frames.mergeFrames }
    let (ctxOut, framesOut) := execCallbackProg body ctxEntered framesEntered
    let tokOut := ((framesOut.mergeFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
    let ctxRestored : MultiRunContext W Locus :=
      { ctxOut with
        world              := onExit ctxOut.world tokOut.written
        activeCallbackRuns := ctx.activeCallbackRuns
        activeScopeIds     := ctx.activeScopeIds }
    let framesRestored : ScopeFrames Locus :=
      { framesOut with mergeFrames := framesOut.mergeFrames.filter (fun p => p.1 != sid) }
    (ctxRestored, framesRestored)

/-- With distinct context IDs, all six operations reject retained tokens from the other
context with INVALID_STATE. Even a live frame with the same local scope ID remains unchanged. -/
@[ogmr_prop iface_scoped_tokens 60 "Cross-Context Callback Token Isolation"]
theorem api_cross_context_token_isolation {W Locus : Type}
    (a b : MultiRunContext W Locus) (h : a.contextId ≠ b.contextId)
    (ot : OpenScopeToken Locus) (st : StepScopeToken Locus) (mt : MergeScopeToken Locus)
    (ho : ot.contextId = a.contextId) (hs : st.contextId = a.contextId)
    (hm : mt.contextId = a.contextId) (loc : Locus) (gain : Rat) (fs : ScopeFrames Locus) :
    ctxOpenScopeSetLocus b ot loc = .error .invalidState ∧
    ctxOpenScopeClose b ot = .error .invalidState ∧
    ctxStepScopeSetLocus b st loc = .error .invalidState ∧
    ctxStepScopeAddMatch b st loc gain = .error .invalidState ∧
    ctxStepScopeClose b st = .error .invalidState ∧
    ctxLocusSinkWrite b mt loc = .error .invalidState ∧
    execCallbackProg (.callOpenSetLocus (fun _ => ot) (fun _ => loc)) b fs = (b, fs) ∧
    execCallbackProg (.callOpenClose (fun _ => ot)) b fs = (b, fs) ∧
    execCallbackProg (.callStepSetLocus (fun _ => st) (fun _ => loc)) b fs = (b, fs) ∧
    execCallbackProg (.callStepAddMatch (fun _ => st) (fun _ => loc) (fun _ => gain)) b fs = (b, fs) ∧
    execCallbackProg (.callStepClose (fun _ => st)) b fs = (b, fs) ∧
    execCallbackProg (.callLocusWrite (fun _ => mt) (fun _ => loc)) b fs = (b, fs) := by
  simp [ctxOpenScopeSetLocus, ctxOpenScopeClose, ctxStepScopeSetLocus, ctxStepScopeAddMatch,
    ctxStepScopeClose, ctxLocusSinkWrite, execCallbackProg, ho, hs, hm, h]

private theorem contextInv_pushFrame {W Locus : Type} (ctx : MultiRunContext W Locus)
    (hinv : ContextInv ctx) (w' : W) (runId : Nat) :
    ContextInv { ctx with
      world := w'
      activeCallbackRuns := runId :: ctx.activeCallbackRuns
      nextScopeId := ctx.nextScopeId + 1
      activeScopeIds := ctx.nextScopeId :: ctx.activeScopeIds } := by
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, Nat.le_trans hinv.2.2.2.1 (Nat.le_succ _), ?_⟩
  intro s hs
  rw [List.mem_cons] at hs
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
      res.1.nextRunId = ctx.nextRunId := by
  induction prog with
  | noop =>
    intro ctx frames hinv
    exact ⟨hinv, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | updateWorld f =>
    intro ctx frames hinv
    exact ⟨⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩,
           Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | seq p1 p2 ih1 ih2 =>
    intro ctx frames hinv
    dsimp only [execCallbackProg]
    have h1 := ih1 ctx frames hinv
    have h2 := ih2 (execCallbackProg p1 ctx frames).1 (execCallbackProg p1 ctx frames).2 h1.1
    exact ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1,
           h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
           h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩
  | callOpenSetLocus getTok getLoc =>
    intro ctx frames hinv; dsimp only [execCallbackProg]
    split <;> exact ⟨hinv, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | callOpenClose getTok =>
    intro ctx frames hinv; dsimp only [execCallbackProg]
    split <;> exact ⟨hinv, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | callStepSetLocus getTok getLoc =>
    intro ctx frames hinv; dsimp only [execCallbackProg]
    split <;> exact ⟨hinv, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | callStepAddMatch getTok getLoc getGain =>
    intro ctx frames hinv; dsimp only [execCallbackProg]
    split <;> exact ⟨hinv, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | callStepClose getTok =>
    intro ctx frames hinv; dsimp only [execCallbackProg]
    split <;> exact ⟨hinv, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | callLocusWrite getTok getLoc =>
    intro ctx frames hinv; dsimp only [execCallbackProg]
    split <;> exact ⟨hinv, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | nestedOpen runId role onEnter body effB onExit ih =>
    intro ctx frames hinv
    dsimp only [execCallbackProg]
    let tokIn : OpenScopeToken Locus := { contextId := ctx.contextId, active := true, role := role, scopeId := ctx.nextScopeId }
    let framesIn : ScopeFrames Locus := { frames with openFrames := (ctx.nextScopeId, tokIn) :: frames.openFrames }
    have hEnter := contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runId
    have hBody := ih _ framesIn hEnter
    exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
           Nat.le_trans (Nat.le_succ _) hBody.2.1,
           rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2⟩
  | nestedStep runId role onEnter body amt onExit ih =>
    intro ctx frames hinv
    dsimp only [execCallbackProg]
    let tokIn : StepScopeToken Locus := { contextId := ctx.contextId, active := true, role := role, scopeId := ctx.nextScopeId }
    let framesIn : ScopeFrames Locus := { frames with stepFrames := (ctx.nextScopeId, tokIn) :: frames.stepFrames }
    have hEnter := contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runId
    have hBody := ih _ framesIn hEnter
    exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
           Nat.le_trans (Nat.le_succ _) hBody.2.1,
           rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2⟩
  | nestedMerge runId onEnter body onExit ih =>
    intro ctx frames hinv
    dsimp only [execCallbackProg]
    let tokIn : LocusSinkToken Locus := { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
    let framesIn : ScopeFrames Locus := { frames with mergeFrames := (ctx.nextScopeId, tokIn) :: frames.mergeFrames }
    have hEnter := contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runId
    have hBody := ih _ framesIn hEnter
    exact ⟨contextInv_restoreFrame ctx _ _ hinv hBody.1 hBody.2.1,
           Nat.le_trans (Nat.le_succ _) hBody.2.1,
           rfl, rfl, hBody.2.2.2.2.1, hBody.2.2.2.2.2⟩

/-- Dynamic callback-scoped execution wrapper modeling Core's per-Run reentrancy call stack for
    scope-less callbacks (`closeChannel`, `onDiagnostic`, etc.): pushes `activeRunId` onto
    `activeCallbackRuns`, executes an arbitrarily nested structured `CallbackProg` (which can
    mutate `world` and invoke nested `open`/`step`/`merge` callbacks, while structurally unable
    to roll back `nextScopeId` or forge `activeScopeIds`), and unconditionally restores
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
    res.activeScopeIds = ctx.activeScopeIds := by
  dsimp only [withCallbackGuard]
  let ctxEntered : MultiRunContext W Locus :=
    { ctx with activeCallbackRuns := activeRunId :: ctx.activeCallbackRuns }
  have hEnter : ContextInv ctxEntered := ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
  have hBody := execCallbackProg_preserves_inv_and_monotone body ctxEntered {} hEnter
  exact ⟨contextInv_restoreGuard ctx _ hinv hBody.1 hBody.2.1, hBody.2.1, rfl, rfl⟩

/-- Non-reentrancy is enforced dynamically per `Run` via a callback call stack (`activeCallbackRuns`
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
   any rollback of `nextScopeId` across arbitrary nested callbacks. -/
@[ogmr_unit interfaceFirewall 10 iface_reentrancy "Per-Run Non-Reentrancy Guard and Guarded Callback Dispatch"]
theorem api_perRun_nonReentrancy_guard {W Locus : Type} [DecidableEq Locus] (ctx : MultiRunContext W Locus)
    (activeRunId : Nat) (body : CallbackProg W Locus) :
    (∀ targetId : Nat, targetId ∈ ctx.activeCallbackRuns →
      (targetId ≠ 0 → ∀ dTau : Rat, ctxStepRun ctx targetId dTau = .error .reentrantCall) ∧
      (targetId ≠ 0 → ctxCancelRun ctx targetId = .error .reentrantCall) ∧
      (∀ ch : ChannelHandle, ch.slotId ≠ 0 → ch.contextId = ctx.contextId → ch.runId = targetId →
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
    · intro ch hslot hctx hrid
      unfold ctxChannelWake
      simp [hslot, hrid, hmem, hctx]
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

/-- Guarded execution frame for an `openChannel` callback: pushes `runId` onto
    `activeCallbackRuns`, allocates a fresh monotonic `scopeId := ctx.nextScopeId` onto
    `activeScopeIds`, executes an arbitrarily nested `CallbackProg`, restores both stacks while
    strictly and monotonically advancing `nextScopeId`, and returns the expired post-return token
    along with the extracted `OpenReply`. -/
def dispatchOpenFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (role : CallbackChannelRole)
    (onEnter : W → OpenScopeToken Locus → W)
    (body : CallbackProg W Locus)
    (effB : W → Bandwidth Rat) :
    MultiRunContext W Locus × OpenReply Locus × OpenScopeToken Locus :=
  let sid := ctx.nextScopeId
  let tokIn : OpenScopeToken Locus := { contextId := ctx.contextId, active := true, role := role, scopeId := sid }
  let ctxEntered : MultiRunContext W Locus :=
    { ctx with
      world              := onEnter ctx.world tokIn
      activeCallbackRuns := runId :: ctx.activeCallbackRuns
      nextScopeId        := sid + 1
      activeScopeIds     := sid :: ctx.activeScopeIds }
  let (ctxOut, framesOut) := execCallbackProg body ctxEntered { openFrames := [(sid, tokIn)] }
  let tokOut := ((framesOut.openFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
  let ctxRestored : MultiRunContext W Locus :=
    { ctxOut with
      activeCallbackRuns := ctx.activeCallbackRuns
      activeScopeIds     := ctx.activeScopeIds }
  let reply : OpenReply Locus :=
    { effectiveB := effB ctxOut.world, newLocus := tokOut.locus, shouldClose := tokOut.shouldClose }
  (ctxRestored, reply, { tokOut with active := false })

/-- Guarded execution frame for a `stepChannel` callback: pushes `runId` onto
    `activeCallbackRuns`, allocates a fresh monotonic `scopeId := ctx.nextScopeId` onto
    `activeScopeIds`, executes an arbitrarily nested `CallbackProg`, restores both stacks while
    strictly and monotonically advancing `nextScopeId`, and returns the expired post-return token
    along with the extracted `StepReply`. -/
def dispatchStepFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (role : CallbackChannelRole)
    (onEnter : W → StepScopeToken Locus → W)
    (body : CallbackProg W Locus)
    (amt : W → Rat) :
    MultiRunContext W Locus × StepReply Locus × StepScopeToken Locus :=
  let sid := ctx.nextScopeId
  let tokIn : StepScopeToken Locus := { contextId := ctx.contextId, active := true, role := role, scopeId := sid }
  let ctxEntered : MultiRunContext W Locus :=
    { ctx with
      world              := onEnter ctx.world tokIn
      activeCallbackRuns := runId :: ctx.activeCallbackRuns
      nextScopeId        := sid + 1
      activeScopeIds     := sid :: ctx.activeScopeIds }
  let (ctxOut, framesOut) := execCallbackProg body ctxEntered { stepFrames := [(sid, tokIn)] }
  let tokOut := ((framesOut.stepFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
  let ctxRestored : MultiRunContext W Locus :=
    { ctxOut with
      activeCallbackRuns := ctx.activeCallbackRuns
      activeScopeIds     := ctx.activeScopeIds }
  let reply : StepReply Locus :=
    { amount := amt ctxOut.world, newLocus := tokOut.locus
    , matchList := tokOut.matchReports, shouldClose := tokOut.shouldClose }
  (ctxRestored, reply, { tokOut with active := false })

/-- Guarded execution frame for a `mergeLoci` callback: pushes `runId` onto
    `activeCallbackRuns`, allocates a fresh monotonic `scopeId := ctx.nextScopeId` onto
    `activeScopeIds`, executes an arbitrarily nested `CallbackProg`, restores both stacks while
    strictly and monotonically advancing `nextScopeId`, and returns the expired post-return token
    along with the written locus option. -/
def dispatchMergeFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (runId : Nat)
    (onEnter : W → LocusSinkToken Locus → W)
    (body : CallbackProg W Locus) :
    MultiRunContext W Locus × Option Locus × LocusSinkToken Locus :=
  let sid := ctx.nextScopeId
  let tokIn : LocusSinkToken Locus := { contextId := ctx.contextId, active := true, scopeId := sid }
  let ctxEntered : MultiRunContext W Locus :=
    { ctx with
      world              := onEnter ctx.world tokIn
      activeCallbackRuns := runId :: ctx.activeCallbackRuns
      nextScopeId        := sid + 1
      activeScopeIds     := sid :: ctx.activeScopeIds }
  let (ctxOut, framesOut) := execCallbackProg body ctxEntered { mergeFrames := [(sid, tokIn)] }
  let tokOut := ((framesOut.mergeFrames.find? (fun p => p.1 == sid)).map Prod.snd).getD tokIn
  let ctxRestored : MultiRunContext W Locus :=
    { ctxOut with
      activeCallbackRuns := ctx.activeCallbackRuns
      activeScopeIds     := ctx.activeScopeIds }
  (ctxRestored, tokOut.written, { tokOut with active := false })

private theorem ctxOpenScopeSetLocus_of_not_mem {W Locus : Type}
    (ctx : MultiRunContext W Locus) (tok : OpenScopeToken Locus) (loc : Locus)
    (h : tok.scopeId ∉ ctx.activeScopeIds) :
    ctxOpenScopeSetLocus ctx tok loc = .error .invalidState := by
  simp [ctxOpenScopeSetLocus, h]

private theorem ctxOpenScopeClose_of_not_mem {W Locus : Type}
    (ctx : MultiRunContext W Locus) (tok : OpenScopeToken Locus)
    (h : tok.scopeId ∉ ctx.activeScopeIds) :
    ctxOpenScopeClose ctx tok = .error .invalidState := by
  simp [ctxOpenScopeClose, h]

private theorem ctxStepScopeSetLocus_of_not_mem {W Locus : Type}
    (ctx : MultiRunContext W Locus) (tok : StepScopeToken Locus) (loc : Locus)
    (h : tok.scopeId ∉ ctx.activeScopeIds) :
    ctxStepScopeSetLocus ctx tok loc = .error .invalidState := by
  simp [ctxStepScopeSetLocus, h]

private theorem ctxStepScopeAddMatch_of_not_mem {W Locus : Type}
    (ctx : MultiRunContext W Locus) (tok : StepScopeToken Locus) (loc : Locus) (g : Rat)
    (h : tok.scopeId ∉ ctx.activeScopeIds) :
    ctxStepScopeAddMatch ctx tok loc g = .error .invalidState := by
  simp [ctxStepScopeAddMatch, h]

private theorem ctxStepScopeClose_of_not_mem {W Locus : Type}
    (ctx : MultiRunContext W Locus) (tok : StepScopeToken Locus)
    (h : tok.scopeId ∉ ctx.activeScopeIds) :
    ctxStepScopeClose ctx tok = .error .invalidState := by
  simp [ctxStepScopeClose, h]

private theorem ctxLocusSinkWrite_of_not_mem {W Locus : Type}
    (ctx : MultiRunContext W Locus) (tok : LocusSinkToken Locus) (loc : Locus)
    (h : tok.scopeId ∉ ctx.activeScopeIds) :
    ctxLocusSinkWrite ctx tok loc = .error .invalidState := by
  simp [ctxLocusSinkWrite, h]

/-- Canonical callback-frame entry state used by `dispatchOpenFrame`, `dispatchStepFrame`, and
    `dispatchMergeFrame`: pushes `runId` onto `activeCallbackRuns`, allocates fresh monotonic
    `scopeId := ctx.nextScopeId`, and pushes it onto `activeScopeIds`. -/
def enterScopeFrame {W Locus : Type} (ctx : MultiRunContext W Locus) (w' : W) (runId : Nat) :
    MultiRunContext W Locus :=
  { ctx with
    world              := w'
    activeCallbackRuns := runId :: ctx.activeCallbackRuns
    nextScopeId        := ctx.nextScopeId + 1
    activeScopeIds     := ctx.nextScopeId :: ctx.activeScopeIds }

private theorem enterScopeFrame_preserves_excluded {W Locus : Type}
    (ctx : MultiRunContext W Locus) (w' : W) (runId lo hi : Nat)
    (hinv : ContextInv ctx) (hhi : hi ≤ ctx.nextScopeId)
    (hex : ∀ s ∈ ctx.activeScopeIds, s < lo ∨ hi ≤ s) :
    ContextInv (enterScopeFrame ctx w' runId) ∧
    hi ≤ (enterScopeFrame ctx w' runId).nextScopeId ∧
    (∀ s ∈ (enterScopeFrame ctx w' runId).activeScopeIds, s < lo ∨ hi ≤ s) := by
  refine ⟨contextInv_pushFrame ctx hinv w' runId,
          Nat.le_trans hhi (Nat.le_succ _), ?_⟩
  intro s hs
  simp only [enterScopeFrame, List.mem_cons] at hs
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

/-- Universal rejection of ALL context-checked scoped token operations (across all three token
    kinds — `OpenScopeToken`, `StepScopeToken`, and `LocusSinkToken` — supporting arbitrary mixed
    callback nesting and remaining non-vacuous even when `Locus` is uninhabited) for any retired
    scope identifier `sid`. -/
def AllRetiredScopeOpsRejected {W Locus : Type} (c : MultiRunContext W Locus) (sid : Nat) : Prop :=
  sid ∉ c.activeScopeIds ∧
  (∀ tok : OpenScopeToken Locus, tok.scopeId = sid →
    ctxOpenScopeClose c tok = .error .invalidState ∧
    (∀ loc : Locus, ctxOpenScopeSetLocus c tok loc = .error .invalidState)) ∧
  (∀ tok : StepScopeToken Locus, tok.scopeId = sid →
    ctxStepScopeClose c tok = .error .invalidState ∧
    (∀ loc : Locus, ctxStepScopeSetLocus c tok loc = .error .invalidState ∧
      ∀ g : Rat, ctxStepScopeAddMatch c tok loc g = .error .invalidState)) ∧
  (∀ tok : LocusSinkToken Locus, tok.scopeId = sid →
    ∀ loc : Locus, ctxLocusSinkWrite c tok loc = .error .invalidState)

private theorem allRetiredScopeOpsRejected_of_not_mem {W Locus : Type}
    (c : MultiRunContext W Locus) (sid : Nat) (h : sid ∉ c.activeScopeIds) :
    AllRetiredScopeOpsRejected c sid := by
  refine ⟨h, ?_, ?_, ?_⟩
  · intro tok hEq; subst hEq
    exact ⟨ctxOpenScopeClose_of_not_mem c tok h,
           fun loc => ctxOpenScopeSetLocus_of_not_mem c tok loc h⟩
  · intro tok hEq; subst hEq
    exact ⟨ctxStepScopeClose_of_not_mem c tok h,
           fun loc => ⟨ctxStepScopeSetLocus_of_not_mem c tok loc h,
                       fun g => ctxStepScopeAddMatch_of_not_mem c tok loc g h⟩⟩
  · intro tok hEq loc; subst hEq
    exact ctxLocusSinkWrite_of_not_mem c tok loc h

/-- Guarded callback dispatch (`dispatchOpenFrame`, `dispatchStepFrame`, `dispatchMergeFrame` over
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
   explicitly audited Tier 2/3 host obligation). -/
@[ogmr_prop iface_reentrancy 10 "Arbitrary-Depth Nested Reentrancy (A -> B -> A) and Retained-Token Scope Expiration"]
theorem api_guardedDispatch_reentrancy_and_scope_lifetime {W Locus : Type} [DecidableEq Locus]
    (ctx : MultiRunContext W Locus) (hinv : ContextInv ctx)
    (runA runB : Nat) (role : CallbackChannelRole) :
    -- (1) Post-return ContextInv, stack restoration, strict monotone nextScopeId across arbitrary nesting,
    --     AND unconditional token-kind-universal rejection of EVERY retired outer & nested inner scopeId
    --     across return, withCallbackGuard, subsequent enterScopeFrame, and subsequent execCallbackProg!
    (∀ onEnter body effB
        (gBody : CallbackProg W Locus)
        (w2 : W) (p2 : CallbackProg W Locus) (f2 : ScopeFrames Locus),
      let resO := dispatchOpenFrame ctx runA role onEnter body effB
      let ctxG := withCallbackGuard resO.1 runB gBody
      let ctxEnter2 := enterScopeFrame ctxG w2 runB
      let ctxExec2 := (execCallbackProg p2 ctxEnter2 f2).1
      ContextInv resO.1 ∧
      ContextInv ctxG ∧
      resO.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resO.1.activeScopeIds = ctx.activeScopeIds ∧
      ctx.nextScopeId < resO.1.nextScopeId ∧
      resO.1.nextScopeId ≤ ctxG.nextScopeId ∧
      resO.2.2.active = false ∧
      openScopeClose resO.2.2 = .error .invalidState ∧
      (∀ loc : Locus, openScopeSetLocus resO.2.2 loc = .error .invalidState) ∧
      (∀ sid : Nat, ctx.nextScopeId ≤ sid → sid < resO.1.nextScopeId →
        AllRetiredScopeOpsRejected resO.1 sid ∧
        AllRetiredScopeOpsRejected ctxG sid ∧
        AllRetiredScopeOpsRejected ctxEnter2 sid ∧
        AllRetiredScopeOpsRejected ctxExec2 sid)) ∧
    (∀ onEnter body amt
        (gBody : CallbackProg W Locus)
        (w2 : W) (p2 : CallbackProg W Locus) (f2 : ScopeFrames Locus),
      let resS := dispatchStepFrame ctx runA role onEnter body amt
      let ctxG := withCallbackGuard resS.1 runB gBody
      let ctxEnter2 := enterScopeFrame ctxG w2 runB
      let ctxExec2 := (execCallbackProg p2 ctxEnter2 f2).1
      ContextInv resS.1 ∧
      ContextInv ctxG ∧
      resS.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resS.1.activeScopeIds = ctx.activeScopeIds ∧
      ctx.nextScopeId < resS.1.nextScopeId ∧
      resS.1.nextScopeId ≤ ctxG.nextScopeId ∧
      resS.2.2.active = false ∧
      stepScopeClose resS.2.2 = .error .invalidState ∧
      (∀ loc : Locus, stepScopeSetLocus resS.2.2 loc = .error .invalidState ∧
        ∀ g : Rat, stepScopeAddMatch resS.2.2 loc g = .error .invalidState) ∧
      (∀ sid : Nat, ctx.nextScopeId ≤ sid → sid < resS.1.nextScopeId →
        AllRetiredScopeOpsRejected resS.1 sid ∧
        AllRetiredScopeOpsRejected ctxG sid ∧
        AllRetiredScopeOpsRejected ctxEnter2 sid ∧
        AllRetiredScopeOpsRejected ctxExec2 sid)) ∧
    (∀ onEnter body
        (gBody : CallbackProg W Locus)
        (w2 : W) (p2 : CallbackProg W Locus) (f2 : ScopeFrames Locus),
      let resM := dispatchMergeFrame ctx runA onEnter body
      let ctxG := withCallbackGuard resM.1 runB gBody
      let ctxEnter2 := enterScopeFrame ctxG w2 runB
      let ctxExec2 := (execCallbackProg p2 ctxEnter2 f2).1
      ContextInv resM.1 ∧
      ContextInv ctxG ∧
      resM.1.activeCallbackRuns = ctx.activeCallbackRuns ∧
      resM.1.activeScopeIds = ctx.activeScopeIds ∧
      ctx.nextScopeId < resM.1.nextScopeId ∧
      resM.1.nextScopeId ≤ ctxG.nextScopeId ∧
      resM.2.2.active = false ∧
      (∀ loc : Locus, locusSinkWrite resM.2.2 loc = .error .invalidState) ∧
      (∀ sid : Nat, ctx.nextScopeId ≤ sid → sid < resM.1.nextScopeId →
        AllRetiredScopeOpsRejected resM.1 sid ∧
        AllRetiredScopeOpsRejected ctxG sid ∧
        AllRetiredScopeOpsRejected ctxEnter2 sid ∧
        AllRetiredScopeOpsRejected ctxExec2 sid)) ∧
    -- (2) Nested A -> B -> A callback stack blocks both A and B while leaving distinct C unblocked
    (let ctxA := { ctx with activeCallbackRuns := runA :: ctx.activeCallbackRuns }
     let ctxAB := { ctxA with activeCallbackRuns := runB :: ctxA.activeCallbackRuns }
     (runA ≠ 0 → ∀ dTau : Rat, ctxStepRun ctxAB runA dTau = .error .reentrantCall) ∧
     (runA ≠ 0 → ctxCancelRun ctxAB runA = .error .reentrantCall) ∧
     (∀ ch : ChannelHandle, ch.slotId ≠ 0 → ch.contextId = ctx.contextId → ch.runId = runA →
       ctxChannelWake ctxAB (some ch) = .error .reentrantCall) ∧
     ctxReleaseRun ctxAB runA = ctxAB ∧
     (runB ≠ 0 → ∀ dTau : Rat, ctxStepRun ctxAB runB dTau = .error .reentrantCall) ∧
     (∀ runC : Nat, runC ≠ runA → runC ≠ runB → runC ∉ ctx.activeCallbackRuns →
       (∀ dTau : Rat, ctxStepRun ctxAB runC dTau ≠ .error .reentrantCall) ∧
       ctxCancelRun ctxAB runC ≠ .error .reentrantCall)) := by
  have hnotMemOfGe : ∀ sid : Nat, ctx.nextScopeId ≤ sid → sid ∉ ctx.activeScopeIds := by
    intro sid hge hmem
    exact Nat.not_lt.mpr hge (hinv.2.2.2.2 sid hmem).2
  have hnotMemFuture : ∀ (hi sid : Nat) (ids : List Nat),
      ctx.nextScopeId ≤ sid → sid < hi →
      (∀ s ∈ ids, s < ctx.nextScopeId ∨ hi ≤ s) → sid ∉ ids := by
    intro hi sid ids hge hlt hall hmem
    cases hall sid hmem with
    | inl hl => exact Nat.not_lt.mpr hge hl
    | inr hr => exact Nat.not_lt.mpr hr hlt
  have hexBase : ∀ (hi : Nat), ∀ s ∈ ctx.activeScopeIds, s < ctx.nextScopeId ∨ hi ≤ s := by
    intro hi s hs
    exact Or.inl (hinv.2.2.2.2 s hs).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro onEnter body effB gBody w2 p2 f2
    dsimp only [dispatchOpenFrame]
    let tokIn : OpenScopeToken Locus := { contextId := ctx.contextId, active := true, role := role, scopeId := ctx.nextScopeId }
    let ctxIn : MultiRunContext W Locus :=
      { ctx with
        world := onEnter ctx.world tokIn
        activeCallbackRuns := runA :: ctx.activeCallbackRuns
        nextScopeId := ctx.nextScopeId + 1
        activeScopeIds := ctx.nextScopeId :: ctx.activeScopeIds }
    let framesIn : ScopeFrames Locus := { openFrames := [(ctx.nextScopeId, tokIn)] }
    have hEnter : ContextInv ctxIn := contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runA
    have hBody := execCallbackProg_preserves_inv_and_monotone body ctxIn framesIn hEnter
    have hRestInv := contextInv_restoreFrame ctx (execCallbackProg body ctxIn framesIn).1 (execCallbackProg body ctxIn framesIn).1.world hinv hBody.1 hBody.2.1
    have hLt : ctx.nextScopeId < (execCallbackProg body ctxIn framesIn).1.nextScopeId :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hBody.2.1
    let ctxRest : MultiRunContext W Locus :=
      { (execCallbackProg body ctxIn framesIn).1 with
        activeCallbackRuns := ctx.activeCallbackRuns
        activeScopeIds := ctx.activeScopeIds }
    have hG := withCallbackGuard_preserves_excluded ctxRest runB ctx.nextScopeId ctxRest.nextScopeId gBody hRestInv (Nat.le_refl _) (hexBase _)
    have hE2 := enterScopeFrame_preserves_excluded (withCallbackGuard ctxRest runB gBody) w2 runB ctx.nextScopeId ctxRest.nextScopeId hG.1 hG.2.1 hG.2.2
    have hP2 := execCallbackProg_preserves_inv_and_monotone p2 (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB) f2 hE2.1
    refine ⟨hRestInv, hG.1, rfl, rfl, hLt, hG.2.1, rfl, by simp [openScopeClose],
            fun loc => by simp [openScopeSetLocus], ?_⟩
    intro sid hge hlt
    have h1 : sid ∉ ctx.activeScopeIds := hnotMemOfGe sid hge
    have h2 : sid ∉ (withCallbackGuard ctxRest runB gBody).activeScopeIds := h1
    have h3 : sid ∉ (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB).activeScopeIds :=
      hnotMemFuture _ sid _ hge hlt hE2.2.2
    have h4 : sid ∉ (execCallbackProg p2 (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB) f2).1.activeScopeIds := by
      rw [hP2.2.2.2.1]; exact h3
    exact ⟨allRetiredScopeOpsRejected_of_not_mem _ sid h1,
           allRetiredScopeOpsRejected_of_not_mem _ sid h2,
           allRetiredScopeOpsRejected_of_not_mem _ sid h3,
           allRetiredScopeOpsRejected_of_not_mem _ sid h4⟩
  · intro onEnter body amt gBody w2 p2 f2
    dsimp only [dispatchStepFrame]
    let tokIn : StepScopeToken Locus := { contextId := ctx.contextId, active := true, role := role, scopeId := ctx.nextScopeId }
    let ctxIn : MultiRunContext W Locus :=
      { ctx with
        world := onEnter ctx.world tokIn
        activeCallbackRuns := runA :: ctx.activeCallbackRuns
        nextScopeId := ctx.nextScopeId + 1
        activeScopeIds := ctx.nextScopeId :: ctx.activeScopeIds }
    let framesIn : ScopeFrames Locus := { stepFrames := [(ctx.nextScopeId, tokIn)] }
    have hEnter : ContextInv ctxIn := contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runA
    have hBody := execCallbackProg_preserves_inv_and_monotone body ctxIn framesIn hEnter
    have hRestInv := contextInv_restoreFrame ctx (execCallbackProg body ctxIn framesIn).1 (execCallbackProg body ctxIn framesIn).1.world hinv hBody.1 hBody.2.1
    have hLt : ctx.nextScopeId < (execCallbackProg body ctxIn framesIn).1.nextScopeId :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hBody.2.1
    let ctxRest : MultiRunContext W Locus :=
      { (execCallbackProg body ctxIn framesIn).1 with
        activeCallbackRuns := ctx.activeCallbackRuns
        activeScopeIds := ctx.activeScopeIds }
    have hG := withCallbackGuard_preserves_excluded ctxRest runB ctx.nextScopeId ctxRest.nextScopeId gBody hRestInv (Nat.le_refl _) (hexBase _)
    have hE2 := enterScopeFrame_preserves_excluded (withCallbackGuard ctxRest runB gBody) w2 runB ctx.nextScopeId ctxRest.nextScopeId hG.1 hG.2.1 hG.2.2
    have hP2 := execCallbackProg_preserves_inv_and_monotone p2 (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB) f2 hE2.1
    refine ⟨hRestInv, hG.1, rfl, rfl, hLt, hG.2.1, rfl, by simp [stepScopeClose],
            fun loc => ⟨by simp [stepScopeSetLocus], fun g => by simp [stepScopeAddMatch]⟩, ?_⟩
    intro sid hge hlt
    have h1 : sid ∉ ctx.activeScopeIds := hnotMemOfGe sid hge
    have h2 : sid ∉ (withCallbackGuard ctxRest runB gBody).activeScopeIds := h1
    have h3 : sid ∉ (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB).activeScopeIds :=
      hnotMemFuture _ sid _ hge hlt hE2.2.2
    have h4 : sid ∉ (execCallbackProg p2 (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB) f2).1.activeScopeIds := by
      rw [hP2.2.2.2.1]; exact h3
    exact ⟨allRetiredScopeOpsRejected_of_not_mem _ sid h1,
           allRetiredScopeOpsRejected_of_not_mem _ sid h2,
           allRetiredScopeOpsRejected_of_not_mem _ sid h3,
           allRetiredScopeOpsRejected_of_not_mem _ sid h4⟩
  · intro onEnter body gBody w2 p2 f2
    dsimp only [dispatchMergeFrame]
    let tokIn : LocusSinkToken Locus := { contextId := ctx.contextId, active := true, scopeId := ctx.nextScopeId }
    let ctxIn : MultiRunContext W Locus :=
      { ctx with
        world := onEnter ctx.world tokIn
        activeCallbackRuns := runA :: ctx.activeCallbackRuns
        nextScopeId := ctx.nextScopeId + 1
        activeScopeIds := ctx.nextScopeId :: ctx.activeScopeIds }
    let framesIn : ScopeFrames Locus := { mergeFrames := [(ctx.nextScopeId, tokIn)] }
    have hEnter : ContextInv ctxIn := contextInv_pushFrame ctx hinv (onEnter ctx.world tokIn) runA
    have hBody := execCallbackProg_preserves_inv_and_monotone body ctxIn framesIn hEnter
    have hRestInv := contextInv_restoreFrame ctx (execCallbackProg body ctxIn framesIn).1 (execCallbackProg body ctxIn framesIn).1.world hinv hBody.1 hBody.2.1
    have hLt : ctx.nextScopeId < (execCallbackProg body ctxIn framesIn).1.nextScopeId :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hBody.2.1
    let ctxRest : MultiRunContext W Locus :=
      { (execCallbackProg body ctxIn framesIn).1 with
        activeCallbackRuns := ctx.activeCallbackRuns
        activeScopeIds := ctx.activeScopeIds }
    have hG := withCallbackGuard_preserves_excluded ctxRest runB ctx.nextScopeId ctxRest.nextScopeId gBody hRestInv (Nat.le_refl _) (hexBase _)
    have hE2 := enterScopeFrame_preserves_excluded (withCallbackGuard ctxRest runB gBody) w2 runB ctx.nextScopeId ctxRest.nextScopeId hG.1 hG.2.1 hG.2.2
    have hP2 := execCallbackProg_preserves_inv_and_monotone p2 (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB) f2 hE2.1
    refine ⟨hRestInv, hG.1, rfl, rfl, hLt, hG.2.1, rfl,
            fun loc => by simp [locusSinkWrite], ?_⟩
    intro sid hge hlt
    have h1 : sid ∉ ctx.activeScopeIds := hnotMemOfGe sid hge
    have h2 : sid ∉ (withCallbackGuard ctxRest runB gBody).activeScopeIds := h1
    have h3 : sid ∉ (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB).activeScopeIds :=
      hnotMemFuture _ sid _ hge hlt hE2.2.2
    have h4 : sid ∉ (execCallbackProg p2 (enterScopeFrame (withCallbackGuard ctxRest runB gBody) w2 runB) f2).1.activeScopeIds := by
      rw [hP2.2.2.2.1]; exact h3
    exact ⟨allRetiredScopeOpsRejected_of_not_mem _ sid h1,
           allRetiredScopeOpsRejected_of_not_mem _ sid h2,
           allRetiredScopeOpsRejected_of_not_mem _ sid h3,
           allRetiredScopeOpsRejected_of_not_mem _ sid h4⟩
  · dsimp only
    let ctxA := { ctx with activeCallbackRuns := runA :: ctx.activeCallbackRuns }
    let ctxAB := { ctxA with activeCallbackRuns := runB :: ctxA.activeCallbackRuns }
    have hA_mem : runA ∈ ctxAB.activeCallbackRuns := List.Mem.tail _ (List.Mem.head _)
    have hB_mem : runB ∈ ctxAB.activeCallbackRuns := List.Mem.head _
    have hGuard := api_perRun_nonReentrancy_guard ctxAB runA .noop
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
      ctxChannelWake ctx (some (mkCh ctx.contextId e.runId c.channelId)) = .error .invalidState) ∧
    (∀ c ∈ e.state.outChannels, c.closed = true → c.channelId ≠ 0 →
      ctxChannelWake ctx (some (mkCh ctx.contextId e.runId c.channelId)) = .error .invalidState) ∧
    (∀ u ∈ e.state.unhandledChs, u.channelId ≠ 0 →
      ctxChannelWake ctx (some (mkCh ctx.contextId e.runId u.channelId)) = .error .invalidState) := by
  have hex := isOpenWakeTarget_false_of_closed_or_unhandled e.state e.inv.2.2.2
  have hbase := (api_channelWake_closed_or_unhandled_returns_invalidState ctx).2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hcl hnz
    exact hbase (mkCh ctx.contextId e.runId c.channelId) e hnz hnre hfind (Or.inr (hex.1 c hc hcl))
  · intro c hc hcl hnz
    exact hbase (mkCh ctx.contextId e.runId c.channelId) e hnz hnre hfind (Or.inr (hex.2.1 c hc hcl))
  · intro u hu hnz
    exact hbase (mkCh ctx.contextId e.runId u.channelId) e hnz hnre hfind (Or.inr (hex.2.2 u hu))

/-- The zero sentinel returns `INVALID_ARGUMENT`. For nonzero IDs the guard order is
`REENTRANT_CALL`, then `INVALID_ARGUMENT` for a negative Step duration, then
`INVALID_STATE` for an absent or released Run. `NOT_FOUND` applies to unknown nonzero
asset identifiers in builder lookups. -/
@[ogmr_prop iface_multirun 50 "Sentinel-Zero, Negative-dTau, and Missing-Run Control Guards"]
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

def r6Contexts : Bool :=
  let start : StepScopeToken Unit := { active := false, role := .outConcept }
  let a := dispatchStepFrame (ctxEmpty start 11) 1 .outConcept (fun _ t => t) .noop (fun _ => 0)
  let attempt := fun (ctx : MultiRunContext (StepScopeToken Unit) Unit) =>
    dispatchStepFrame ctx 1 .inCh (fun w _ => w) (.callStepClose id) (fun _ => 0)
  let b := attempt (ctxEmpty a.1.world 22)
  let later := attempt a.1
  a.1.world.active && !a.2.2.active && a.1.world.scopeId == b.2.2.scopeId &&
    a.1.world.contextId == 11 && b.2.2.contextId == 22 && !later.2.1.shouldClose && !b.2.1.shouldClose

theorem r6_retained_context_token : r6Contexts = true := by decide +kernel

end OGMR.ApiContract
