import OGMR.Adapter
import OGMR.Engine
import OGMR.SpecAttr

/-!
  # OGMR.ApiContract — Layer 3: Multi-Run `OgmrContext`, First-Class `OgmrChannel` Arena & Reentrancy State Machine (v0.9.0)

  Formalizes the **Surface API & Multi-Run Runtime Layer** of OGMR's 3-layer architecture
  (`Core-Engine` / `Adapter` / `API`):
  1. **Concurrent Multi-Run `OgmrContext` (`MultiRunContext`)**:
     Multiple live `OgmrRun` instances (`runId = 1, 2, ...`, strictly distinct via `ContextInv`)
     sharing ONE mutable world `W`, each carrying its own verified `RunInv` and `ChannelIdInv`.
  2. **First-Class Arena-Owned `OgmrChannel` (`ChannelHandle`, Locked Decision A1)**:
     - `ctxChannelGetRun` (`ogmrChannelGetRun`): `O(1)` owning-Run lookup (`NULL → NULL`);
     - `ctxChannelWake` (`ogmrChannelWake`): automatically routes to `ch.getRun` with ZERO `(run, id)` tuple;
     - Closed channels and terminal `OUT(NONE)` sinks remain arena-valid until `ogmrRunRelease`,
       returning `OGMR_STATUS_INVALID_STATE` cleanly (zero UAF, zero `NOT_FOUND` ambiguity).
  3. **Per-`OgmrRun` Non-Reentrancy Guard**:
     Invoking `ogmrChannelWake`, `ogmrRunStep`, or `ogmrRunCancel` on `runA` from inside a callback
     executing on `runA` returns `OGMR_STATUS_REENTRANT_CALL`, while distinct `runB ≠ runA` remains
     completely independent and callable.
  4. **Zero-Callback `Create / Release` Lifetime Firewall**:
     `ctxCreateRun` (`ogmrRunCreate`) and `ctxReleaseRun` (`ogmrRunRelease`) NEVER invoke Adapter
     callbacks (`world` is identically unchanged), preventing destructor-order use-after-free.
-/

namespace OGMR.ApiContract

open OGMR

/-- One `OgmrRun` slot managed inside an `OgmrContext`, carrying its machine-checked `RunInv` and `ChannelIdInv`. -/
structure RunEntry {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (Locus : Type) where
  runId    : Nat
  state    : RunState nM nC nCV Locus
  inv      : RunInv cg state
  released : Bool := false

/-- A single `OgmrContext` may host arbitrarily many concurrent `OgmrRun` instances sharing one
mutable host World $W$. Each Run owns an independent execution state, its own monotonic collision-free
`OgmrChannel` arena, and its own verified `RunInv`. Mutable operations on one Run never corrupt or
inspect the internal state of any other concurrent Run. -/
@[ogmr_spec capiModel 20 "Multi-Run Context and Concurrent Isolation"]
structure MultiRunContext {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (W Locus : Type) where
  world           : W
  nextRunId       : Nat := 1
  runs            : List (RunEntry cg Locus) := []
  inCallbackRunId : Option Nat := none

/-- Context-level structural invariant: monotonic `nextRunId ≥ 1` and strictly distinct (`Nodup`) `runId`s. -/
def ContextInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : MultiRunContext cg W Locus) : Prop :=
  1 ≤ ctx.nextRunId ∧
  (∀ e ∈ ctx.runs, 1 ≤ e.runId ∧ e.runId < ctx.nextRunId) ∧
  (ctx.runs.map RunEntry.runId).Nodup

def ctxEmpty {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type} (w0 : W) :
    MultiRunContext cg W Locus :=
  { world := w0, nextRunId := 1, runs := [], inCallbackRunId := none }

theorem ctxEmpty_inv {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type} (w0 : W) :
    ContextInv (ctxEmpty cg (Locus := Locus) w0) :=
  ⟨Nat.le_refl 1, (fun _ h => by cases h), List.Pairwise.nil⟩

/-- `ogmrRunCreate` formal mirror: allocates monotonic `runId`, constructs `VerifiedRun` with ZERO callbacks. -/
def ctxCreateRun {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : MultiRunContext cg W Locus) (initLocus : Locus) (sourceTag : Nat := 0) :
    MultiRunContext cg W Locus × Nat :=
  let rid := ctx.nextRunId
  let vr0 := createRunCore cg ctx.world initLocus sourceTag rid
  let entry : RunEntry cg Locus :=
    { runId := rid
    , state := vr0.run
    , inv := vr0.inv
    , released := false }
  ({ ctx with nextRunId := rid + 1, runs := ctx.runs ++ [entry] }, rid)

/-- `ogmrChannelGetRun` formal mirror (`NULL → none`, valid handle → owning `runId` in `O(1)`). -/
def ctxChannelGetRun (chOpt : Option ChannelHandle) : Option Nat :=
  chOpt.map ChannelHandle.getRun

/-- Internal helper: locate a non-released `RunEntry` by `runId`. -/
def ctxFindLiveRun {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : MultiRunContext cg W Locus) (runId : Nat) : Option (RunEntry cg Locus) :=
  ctx.runs.find? (fun e => decide (e.runId = runId) && !e.released)

private def replaceRunEntry {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {Locus : Type}
    (targetRunId : Nat) (upd : RunEntry cg Locus → RunEntry cg Locus) :
    List (RunEntry cg Locus) → List (RunEntry cg Locus)
  | [] => []
  | e :: es =>
    if e.runId = targetRunId then upd e :: es
    else e :: replaceRunEntry targetRunId upd es

private theorem replaceRunEntry_map_runId {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {Locus : Type}
    (targetRunId : Nat) (upd : RunEntry cg Locus → RunEntry cg Locus)
    (hkeep : ∀ e, (upd e).runId = e.runId) (es : List (RunEntry cg Locus)) :
    (replaceRunEntry targetRunId upd es).map RunEntry.runId = es.map RunEntry.runId := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [replaceRunEntry]
    split
    · simp only [List.map_cons, hkeep e]
    · simp only [List.map_cons, ih]

private theorem replaceRunEntry_other_unchanged {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {Locus : Type}
    (targetRunId : Nat) (upd : RunEntry cg Locus → RunEntry cg Locus)
    (hkeep : ∀ e, (upd e).runId = e.runId)
    (es : List (RunEntry cg Locus)) (otherId : Nat) (hne : otherId ≠ targetRunId) :
    (replaceRunEntry targetRunId upd es).find? (fun e => decide (e.runId = otherId) && !e.released) =
    es.find? (fun e => decide (e.runId = otherId) && !e.released) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [replaceRunEntry]
    split
    · rename_i heq
      have hne1 : e.runId ≠ otherId := fun h => hne (h.symm.trans heq)
      have hne2 : (upd e).runId ≠ otherId := by rw [hkeep e]; exact hne1
      simp only [List.find?_cons, decide_eq_false hne1, decide_eq_false hne2, Bool.false_and]
    · simp only [List.find?_cons]
      split
      · rfl
      · exact ih

private theorem replaceRunEntry_preserves_contextInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : MultiRunContext cg W Locus) (w' : W) (targetRunId : Nat)
    (upd : RunEntry cg Locus → RunEntry cg Locus) (hkeep : ∀ e, (upd e).runId = e.runId)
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

/-- `ogmrChannelWake` formal mirror (First-Class `OgmrChannel`):
    - `none` (`NULL`) → `.error .invalidArgument`
    - `ch.slotId == 0` → `.error .invalidArgument`
    - Reentrant call on owning Run (`inCallbackRunId = some ch.runId`) → `.error .reentrantCall`
    - Closed channel, terminal `OUT(NONE)` sink, or non-`ACTIVE` / released Run → `.error .invalidState`
    - Active wakeable `IN` / `OUT(concept)` channel → wakes only its owning Run, leaving all other Runs & `world` untouched. -/
def ctxChannelWake {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : MultiRunContext cg W Locus) (chOpt : Option ChannelHandle) :
    Except ApiStatus (MultiRunContext cg W Locus) :=
  match chOpt with
  | none => .error .invalidArgument
  | some ch =>
    if ch.slotId = 0 then
      .error .invalidArgument
    else if ctx.inCallbackRunId = some ch.runId then
      .error .reentrantCall
    else
      match ctxFindLiveRun ctx ch.runId with
      | none => .error .invalidState
      | some e =>
        if e.state.status ≠ .active || !isOpenWakeTarget e.state ch.slotId then
          .error .invalidState
        else
          let vr : VerifiedRun cg W Locus := { world := ctx.world, run := e.state, inv := e.inv }
          let vr' := wakeChannelCore vr ch
          let e' : RunEntry cg Locus := { e with state := vr'.run, inv := vr'.inv }
          .ok { ctx with runs := replaceRunEntry ch.runId (fun _ => e') ctx.runs }

/-- `ogmrRunStep` formal mirror inside multi-run `OgmrContext` with per-Run reentrancy guard. -/
def ctxStepRun {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (ctx : MultiRunContext cg W Locus) (runId : Nat) (dTau : Rat) :
    Except ApiStatus (MultiRunContext cg W Locus) :=
  if runId = 0 || dTau < 0 then
    .error .invalidArgument
  else if ctx.inCallbackRunId = some runId then
    .error .reentrantCall
  else
    match ctxFindLiveRun ctx runId with
    | none => .error .invalidState
    | some e =>
      if e.state.status ≠ .active then
        .error .invalidState
      else
        let vr : VerifiedRun cg W Locus := { world := ctx.world, run := e.state, inv := e.inv }
        let vr' := stepRunCore clex cg adp cfg vr dTau
        .ok { ctx with world := vr'.world
                     , runs := replaceRunEntry runId
                         (fun _ => { e with state := vr'.run, inv := vr'.inv }) ctx.runs }

/-- `ogmrRunCancel` formal mirror inside multi-run `OgmrContext` with per-Run reentrancy guard. -/
def ctxCancelRun {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (ctx : MultiRunContext cg W Locus) (runId : Nat) :
    Except ApiStatus (MultiRunContext cg W Locus) :=
  if runId = 0 then
    .error .invalidArgument
  else if ctx.inCallbackRunId = some runId then
    .error .reentrantCall
  else
    match ctxFindLiveRun ctx runId with
    | none => .error .invalidState
    | some e =>
      if e.state.status ≠ .active then
        .error .invalidState
      else
        let vr : VerifiedRun cg W Locus := { world := ctx.world, run := e.state, inv := e.inv }
        let vr' := cancelRunCore cg adp vr
        .ok { ctx with world := vr'.world
                     , runs := replaceRunEntry runId
                         (fun _ => { e with state := vr'.run, inv := vr'.inv }) ctx.runs }

/-- `ogmrRunRelease` formal mirror: null-safe no-op if `runId = 0`; ZERO callbacks (`world` untouched!). -/
def ctxReleaseRun {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : MultiRunContext cg W Locus) (runId : Nat) : MultiRunContext cg W Locus :=
  if runId = 0 then ctx
  else { ctx with runs := replaceRunEntry runId (fun e => { e with released := true }) ctx.runs }

/-! ==========================================================================
    UNIVERSAL LAYER-3 API & MULTI-RUN SAFETY THEOREMS (ZERO `sorry`)
    ========================================================================== -/

/-- **Theorem (`api_multiRun_channelHandles_disjoint`, A1)**:
    Channel handles owned by distinct concurrent `OgmrRun`s (`r1 ≠ r2`) NEVER collide,
    even when both allocate the exact same local slot index (`slotId = 1, 2, ...`)! -/
theorem api_multiRun_channelHandles_disjoint (r1 r2 slot1 slot2 : Nat) (hne : r1 ≠ r2) :
    mkCh r1 slot1 ≠ mkCh r2 slot2 :=
  channelHandle_disjoint_across_runs (mkCh r1 slot1) (mkCh r2 slot2) hne

/-- **Theorem (`api_channelGetRun_exact`, A1)**:
    `ogmrChannelGetRun(NULL) = NULL` and `ogmrChannelGetRun(ch) = ch.runId` identically. -/
theorem api_channelGetRun_exact (ch : ChannelHandle) :
    ctxChannelGetRun none = none ∧ ctxChannelGetRun (some ch) = some ch.runId :=
  ⟨rfl, rfl⟩

/-- `ogmrRunCreate` and `ogmrRunRelease` NEVER invoke any Adapter callback (including `openChannel`,
`stepChannel`, `closeChannel`, `mergeLoci`, or `onDiagnostic`) and never dereference `adapter.userdata`.
Automatic `IN` channels open deterministically on the first `ogmrRunStep` call; callers wishing to
deliver explicit `CANCELLED` close callbacks prior to destruction must call `ogmrRunCancel` before
`ogmrRunRelease`. This eliminates constructor/destructor ordering bugs and use-after-free hazards. -/
@[ogmr_spec capiModel 30 "Zero-Callback Run Creation and Release"]
theorem api_createRun_and_releaseRun_zero_callbacks {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (ctx : MultiRunContext cg W Locus) (initLocus : Locus) (sourceTag runId : Nat) :
    (ctxCreateRun ctx initLocus sourceTag).1.world = ctx.world ∧
    (ctxReleaseRun ctx runId).world = ctx.world := by
  refine ⟨rfl, ?_⟩
  unfold ctxReleaseRun
  split <;> rfl

/-- **Theorem (`api_createRun_preserves_contextInv`)**:
    Creating a new concurrent `OgmrRun` allocates a strictly fresh `runId` and preserves `ContextInv`. -/
theorem api_createRun_preserves_contextInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (ctx : MultiRunContext cg W Locus) (initLocus : Locus) (sourceTag : Nat)
    (hinv : ContextInv ctx) :
    ContextInv (ctxCreateRun ctx initLocus sourceTag).1 ∧
    (ctxCreateRun ctx initLocus sourceTag).2 = ctx.nextRunId := by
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

/-- **Theorem (`api_channelWake_null_returns_invalidArgument`, A1)**:
    Passing `NULL` (`none`) to `ogmrChannelWake` unconditionally returns `OGMR_STATUS_INVALID_ARGUMENT`. -/
theorem api_channelWake_null_returns_invalidArgument {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (ctx : MultiRunContext cg W Locus) :
    ctxChannelWake ctx none = .error .invalidArgument := rfl

/-- Non-reentrancy is enforced strictly per `OgmrRun`: invoking `ogmrRunStep`, `ogmrRunCancel`, or
`ogmrChannelWake` targeting a Run that is currently executing an Adapter callback unconditionally
returns `OGMR_STATUS_REENTRANT_CALL` without mutating state. Concurrent calls targeting a **distinct**
Run remain completely independent. -/
@[ogmr_spec capiFirewall 10 "Per-Run Non-Reentrancy Guard"]
theorem api_channelWake_reentrant_sameRun_rejected {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (ctx : MultiRunContext cg W Locus) (ch : ChannelHandle)
    (hslot : ch.slotId ≠ 0) (hre : ctx.inCallbackRunId = some ch.runId) :
    ctxChannelWake ctx (some ch) = .error .reentrantCall := by
  unfold ctxChannelWake
  simp [hslot, hre]

/-- Because every `OgmrChannel` is allocated inside its owning `OgmrRun`'s arena, handles for closed
channels and terminal `OUT(NONE)` sinks remain memory-valid until `ogmrRunRelease`. Calling
`ogmrChannelWake` on a closed channel, a terminal `OUT(NONE)` sink, or a Run that is no longer
`ACTIVE` safely returns `OGMR_STATUS_INVALID_STATE` with zero use-after-free risk. -/
@[ogmr_spec capiFirewall 30 "Arena-Safe Closed and Terminal-Sink Channel Rejection"]
theorem api_channelWake_closed_or_unhandled_returns_invalidState {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : MultiRunContext cg W Locus) (ch : ChannelHandle) (e : RunEntry cg Locus)
    (hslot : ch.slotId ≠ 0) (hnre : ctx.inCallbackRunId ≠ some ch.runId)
    (hfind : ctxFindLiveRun ctx ch.runId = some e)
    (hbad : e.state.status ≠ .active ∨ isOpenWakeTarget e.state ch.slotId = false) :
    ctxChannelWake ctx (some ch) = .error .invalidState := by
  unfold ctxChannelWake
  simp only [hslot, ↓reduceIte, hnre, hfind]
  cases hbad with
  | inl hst => simp [hst]
  | inr hwt => simp [hwt]

/-- **Theorem (`api_channelWake_isolates_other_runs`, A1)**:
    When `ctxChannelWake ctx (some ch) = .ok ctx'`, waking `ch` preserves `ContextInv`,
    NEVER modifies `ctx.world`, and leaves EVERY distinct concurrent Run `otherId ≠ ch.runId` 100% untouched! -/
theorem api_channelWake_isolates_other_runs {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (ctx ctx' : MultiRunContext cg W Locus) (ch : ChannelHandle)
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
          have hmap_eq :
              (replaceRunEntry ch.runId
                (fun _ => { e with state := (wakeChannelCore { world := ctx.world, run := e.state, inv := e.inv } ch).run
                                 , inv := (wakeChannelCore { world := ctx.world, run := e.state, inv := e.inv } ch).inv })
                ctx.runs).map RunEntry.runId = ctx.runs.map RunEntry.runId := by
            clear hfind
            induction ctx.runs with
            | nil => rfl
            | cons x xs ih =>
              simp only [replaceRunEntry]
              split
              · rename_i hxeq
                simp only [List.map_cons, he_id, hxeq]
              · simp only [List.map_cons, ih]
          refine ⟨⟨hinv.1, ?_, by dsimp only; rw [hmap_eq]; exact hinv.2.2⟩, rfl, ?_⟩
          · intro x hx
            have hmem : x.runId ∈ ctx.runs.map RunEntry.runId := by
              rw [← hmap_eq]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
            rw [List.mem_map] at hmem
            rcases hmem with ⟨e0, he0, hid⟩
            rw [← hid]; exact hinv.2.1 e0 he0
          · intro otherId hne
            unfold ctxFindLiveRun
            dsimp only
            clear hfind hmap_eq
            induction ctx.runs with
            | nil => rfl
            | cons x xs ih =>
              simp only [replaceRunEntry]
              split
              · rename_i hxeq
                have h1 : x.runId ≠ otherId := fun h => hne (h.symm.trans hxeq)
                have h2 : e.runId ≠ otherId := fun h => hne (h.symm.trans he_id)
                simp only [List.find?_cons, decide_eq_false h1, decide_eq_false h2, Bool.false_and]
              · simp only [List.find?_cons]
                split
                · rfl
                · exact ih

/-- Stepping or waking any active Run inside a multi-run `OgmrContext` preserves context-wide
invariants (`ContextInv`) and every Run's `RunInv`, while leaving the state of every other
concurrent Run (`otherId ≠ targetRunId`) strictly untouched. -/
@[ogmr_spec capiModel 40 "Cross-Run State Isolation on Step and Wake"]
theorem api_stepRun_preserves_all_runInv_and_contextInv {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (ctx ctx' : MultiRunContext cg W Locus) (runId : Nat) (dTau : Rat)
    (hinv : ContextInv ctx) (hok : ctxStepRun clex adp cfg ctx runId dTau = .ok ctx') :
    ContextInv ctx' ∧
    ∀ otherId, otherId ≠ runId → ctxFindLiveRun ctx' otherId = ctxFindLiveRun ctx otherId := by
  unfold ctxStepRun at hok
  dsimp only at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hfind : ctxFindLiveRun ctx runId with
      | none => simp [hfind] at hok
      | some e =>
        simp only [hfind] at hok
        split at hok
        · cases hok
        · injection hok with hctx'
          subst hctx'
          have he_id : e.runId = runId := by
            unfold ctxFindLiveRun at hfind
            have hpred := List.find?_some hfind
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
            exact hpred.1
          have hmap_eq :
              (replaceRunEntry runId
                (fun _ => { e with state := (stepRunCore clex cg adp cfg { world := ctx.world, run := e.state, inv := e.inv } dTau).run
                                 , inv := (stepRunCore clex cg adp cfg { world := ctx.world, run := e.state, inv := e.inv } dTau).inv })
                ctx.runs).map RunEntry.runId = ctx.runs.map RunEntry.runId := by
            clear hfind
            induction ctx.runs with
            | nil => rfl
            | cons x xs ih =>
              simp only [replaceRunEntry]
              split
              · rename_i hxeq
                simp only [List.map_cons, he_id, hxeq]
              · simp only [List.map_cons, ih]
          refine ⟨⟨hinv.1, ?_, by dsimp only; rw [hmap_eq]; exact hinv.2.2⟩, ?_⟩
          · intro x hx
            have hmem : x.runId ∈ ctx.runs.map RunEntry.runId := by
              rw [← hmap_eq]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
            rw [List.mem_map] at hmem
            rcases hmem with ⟨e0, he0, hid⟩
            rw [← hid]; exact hinv.2.1 e0 he0
          · intro otherId hne
            unfold ctxFindLiveRun
            dsimp only
            clear hfind hmap_eq
            induction ctx.runs with
            | nil => rfl
            | cons x xs ih =>
              simp only [replaceRunEntry]
              split
              · rename_i hxeq
                have h1 : x.runId ≠ otherId := fun h => hne (h.symm.trans hxeq)
                have h2 : e.runId ≠ otherId := fun h => hne (h.symm.trans he_id)
                simp only [List.find?_cons, decide_eq_false h1, decide_eq_false h2, Bool.false_and]
              · simp only [List.find?_cons]
                split
                · rfl
                · exact ih

/-- **Theorem (`api_cancelRun_reentrant_rejected`)**:
    Calling `ogmrRunCancel(run)` from inside an Adapter callback on that same `run`
    returns `OGMR_STATUS_REENTRANT_CALL`. -/
theorem api_cancelRun_reentrant_rejected {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (ctx : MultiRunContext cg W Locus) (runId : Nat)
    (hnz : runId ≠ 0) (hre : ctx.inCallbackRunId = some runId) :
    ctxCancelRun adp ctx runId = .error .reentrantCall := by
  unfold ctxCancelRun
  simp [hnz, hre]

/-- **Theorem (`api_releaseRun_preserves_contextInv`)**:
    Releasing any `runId` (including `0 = NULL` no-op) preserves `ContextInv`. -/
theorem api_releaseRun_preserves_contextInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (ctx : MultiRunContext cg W Locus) (runId : Nat) (hinv : ContextInv ctx) :
    ContextInv (ctxReleaseRun ctx runId) := by
  unfold ctxReleaseRun
  split
  · exact hinv
  · exact replaceRunEntry_preserves_contextInv ctx ctx.world runId (fun e => { e with released := true }) (fun _ => rfl) hinv

end OGMR.ApiContract
