import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems
import OGMR.Spec.Attr

/-!
  # OGMR.Runtime.Engine.TraceTheorems — Observable `TraceAdapter` & Exact Callback Trace Proofs

  Wraps any `Adapter nM nC W Locus` into an observable `traceAdapter` recording every
  `openChannel`, `stepChannel`, `closeChannel`, `mergeLoci`, and `onDiagnostic` invocation in
  exact execution order, and proves universal example-independent callback-delivery theorems:
  1. Exact cancellation close-event trace (exact-once `closeCh(.cancelled)` per open boundary
     channel, zero `openCh`/`stepCh`/`mergeLoci`/`diag`, frozen accounting);
  2. Auto-`IN` first-tick canonical open trace, zero reopen on subsequent ticks, `.bandwidthClamped`
     diagnostic on `b < 0`, and immediate `closeCh(.byWorld)` on `shouldClose || B_eff = 0`;
  3. Immediate `openChannel` `shouldClose = true` on `OUT(concept)` (`openCh` + `closeCh(.byWorld)`,
     zero concept `stepCh`, exact `.rest` + unhandled routing);
  4. Complete unrefusable `OUT(NONE)` firewall & trace across BOTH `emitUnhandled` (discrete 3-event
     `[openCh, stepCh, closeCh(.depleted)]`) AND `vrFlushPersistentUnhandled` (exact 1 `stepCh` per
     open active persistent sink, arbitrary `StepReply` ignored, zero `openCh`/`closeCh`);
  5. Stage-0 `vrWakeInChannels` exact trace (`dTau = 0, budget = .finite 0`, `.suppliedClamped` iff
     `rep.amount ≠ 0`, zero inflow/ledger mutation, exact `woken := false`);
  6. `resolvePoolLocus` exact `mergeLoci` call count (`0` for `≤ 1` positive locus, `1` for `≥ 2`).
-/

namespace OGMR
open scoped FieldOps

/-! ## 1. Observable Callback Event Trace Wrapper -/

/-- Structured record of a single Core → Adapter callback invocation. -/
inductive CallbackEvent (nM nC : Nat) (Locus : Type) where
  | openCh    (info : ChannelOpenInfo nM nC Locus)
  | stepCh    (info : ChannelStepInfo nM nC Locus)
  | closeCh   (info : ChannelCloseInfo nM nC Locus)
  | mergeLoci (inputs : List (Locus × Rat))
  | diag      (d : Diagnostic)
  deriving Repr

def CallbackEvent.isOpen {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .openCh _ => true
  | _ => false

def CallbackEvent.isStep {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .stepCh _ => true
  | _ => false

def CallbackEvent.isClose {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .closeCh _ => true
  | _ => false

def CallbackEvent.isMergeLoci {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .mergeLoci _ => true
  | _ => false

def CallbackEvent.isDiagnostic {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .diag _ => true
  | _ => false

def CallbackEvent.isConceptStep {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .stepCh info => info.conceptId.isSome
  | _ => false

/-- Observable tracing adapter: delegates every callback identically to `adp` on `st.1`
    while appending the exact `CallbackEvent` to `st.2`. -/
def traceAdapter {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) :
    Adapter nM nC (W × List (CallbackEvent nM nC Locus)) Locus where
  openChannel st info :=
    let (w', rep) := adp.openChannel st.1 info
    ((w', st.2 ++ [.openCh info]), rep)
  stepChannel st info :=
    let (w', rep) := adp.stepChannel st.1 info
    ((w', st.2 ++ [.stepCh info]), rep)
  closeChannel st info :=
    let w' := adp.closeChannel st.1 info
    (w', st.2 ++ [.closeCh info])
  mergeLoci st xs :=
    let (w', loc) := adp.mergeLoci st.1 xs
    ((w', st.2 ++ [.mergeLoci xs]), loc)
  onDiagnostic st d :=
    let w' := adp.onDiagnostic st.1 d
    (w', st.2 ++ [.diag d])

/-- Equal Core IR gives identical run state and world for every adapter and schedule.
For `traceAdapter` the world includes the full ordered callback trace and every merge input. -/
theorem runSteps_of_lowerGraph_eq {nM nC nV : Nat} {clex : CompiledLexicon nM nC}
    {g₁ g₂ : FlowGraph nM nC nV} (h : lowerGraph clex g₁ = lowerGraph clex g₂)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (world : W) (loc : Locus) (tag runId : Nat) (schedule : List ((W → W) × List ChannelHandle × Rat)) :
    let r₁ := runSteps clex g₁ adp cfg (createRun clex g₁ world loc tag runId) schedule
    let r₂ := runSteps clex g₂ adp cfg (createRun clex g₂ world loc tag runId) schedule
    (h ▸ r₁ : VerifiedRun (lowerGraph clex g₂) W Locus) = r₂ ∧ r₁.world = r₂.world := by
  unfold runSteps createRun
  generalize lowerGraph clex g₁ = a, lowerGraph clex g₂ = b at h ⊢
  cases h
  exact ⟨rfl, rfl⟩

private theorem traceAdapter_open {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus)
    (w : W) (tr : List (CallbackEvent nM nC Locus)) (info : ChannelOpenInfo nM nC Locus) :
    (traceAdapter adp).openChannel (w, tr) info =
      (((adp.openChannel w info).1, tr ++ [.openCh info]), (adp.openChannel w info).2) := rfl

private theorem traceAdapter_step {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus)
    (w : W) (tr : List (CallbackEvent nM nC Locus)) (info : ChannelStepInfo nM nC Locus) :
    (traceAdapter adp).stepChannel (w, tr) info =
      (((adp.stepChannel w info).1, tr ++ [.stepCh info]), (adp.stepChannel w info).2) := rfl

private theorem traceAdapter_close {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus)
    (w : W) (tr : List (CallbackEvent nM nC Locus)) (info : ChannelCloseInfo nM nC Locus) :
    (traceAdapter adp).closeChannel (w, tr) info =
      (adp.closeChannel w info, tr ++ [.closeCh info]) := rfl

private theorem traceAdapter_merge {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus)
    (w : W) (tr : List (CallbackEvent nM nC Locus)) (xs : List (Locus × Rat)) :
    (traceAdapter adp).mergeLoci (w, tr) xs =
      (((adp.mergeLoci w xs).1, tr ++ [.mergeLoci xs]), (adp.mergeLoci w xs).2) := rfl

private theorem traceAdapter_diag {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus)
    (w : W) (tr : List (CallbackEvent nM nC Locus)) (d : Diagnostic) :
    (traceAdapter adp).onDiagnostic (w, tr) d =
      (adp.onDiagnostic w d, tr ++ [.diag d]) := rfl

/-! ## 2. Exact Cancellation Close-Event Trace & Frozen Accounting -/

def cancelInCloseEvents {nM nC nCV : Nat} {Locus : Type} (ctxId runId sourceTag : Nat)
    (cs : List (InChState nM nCV Locus)) : List (CallbackEvent nM nC Locus) :=
  cs.filterMap (fun c =>
    if !c.closed then
      some (.closeCh { channel := mkCh ctxId runId c.channelId, direction := .inp, measureId := c.measureId
                     , conceptId := none, reason := .cancelled, params := [], locus := c.locus
                     , sourceTag := sourceTag })
    else none)

def cancelOutCloseEvents {nM nC nCV : Nat} {Locus : Type} (ctxId runId sourceTag : Nat)
    (cs : List (OutChState nM nC nCV Locus)) : List (CallbackEvent nM nC Locus) :=
  cs.filterMap (fun c =>
    if !c.closed then
      some (.closeCh { channel := mkCh ctxId runId c.channelId, direction := .out, measureId := c.measureId
                     , conceptId := some c.conceptId, reason := .cancelled, params := c.params
                     , locus := c.locus, sourceTag := sourceTag })
    else none)

def cancelUnhCloseEvents {nM nC : Nat} {Locus : Type} (ctxId runId sourceTag : Nat)
    (cs : List (UnhandledChState nM Locus)) : List (CallbackEvent nM nC Locus) :=
  cs.filterMap (fun u =>
    if !u.closed then
      some (.closeCh { channel := mkCh ctxId runId u.channelId, direction := .out, measureId := u.measureId
                     , conceptId := none, reason := .cancelled, params := [], locus := u.locus
                     , sourceTag := sourceTag })
    else none)

private theorem foldl_cancelIn_trace {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (ctxId runId sourceTag : Nat)
    (cs : List (InChState nM nCV Locus)) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (acc : List (InChState nM nCV Locus)) :
    (cs.foldl (cancelInStep (traceAdapter adp) ctxId runId sourceTag) ((w, tr), acc)).1.2 =
      tr ++ cancelInCloseEvents ctxId runId sourceTag cs := by
  induction cs generalizing w tr acc with
  | nil => simp [cancelInCloseEvents]
  | cons c cs ih =>
    rw [List.foldl_cons, cancelInCloseEvents, List.filterMap_cons]
    change (cs.foldl (cancelInStep (traceAdapter adp) ctxId runId sourceTag)
             (if !c.closed then
               let info : ChannelCloseInfo nM nC Locus :=
                 { channel := mkCh ctxId runId c.channelId, direction := .inp, measureId := c.measureId
                 , conceptId := none, reason := .cancelled, params := [], locus := c.locus
                 , sourceTag := sourceTag }
               ((adp.closeChannel w info, tr ++ [.closeCh info]), acc ++ [{ c with closed := true, woken := false }])
              else ((w, tr), acc ++ [c]))).1.2 = _
    cases hc : c.closed
    · simp only [Bool.not_false, ↓reduceIte]
      rw [ih]; simp [cancelInCloseEvents, List.append_assoc]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih w tr (acc ++ [c])

private theorem foldl_cancelOut_trace {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (ctxId runId sourceTag : Nat)
    (cs : List (OutChState nM nC nCV Locus)) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (acc : List (OutChState nM nC nCV Locus)) :
    let res := cs.foldl (cancelOutStep (traceAdapter adp) ctxId runId sourceTag) ((w, tr), acc)
    res.1.2 = tr ++ cancelOutCloseEvents ctxId runId sourceTag cs ∧
    res.2.map (·.q) = acc.map (·.q) ++ cs.map (·.q) := by
  induction cs generalizing w tr acc with
  | nil => simp [cancelOutCloseEvents]
  | cons c cs ih =>
    dsimp only
    rw [List.foldl_cons, cancelOutCloseEvents, List.filterMap_cons, List.map_cons]
    let info : ChannelCloseInfo nM nC Locus :=
      { channel := mkCh ctxId runId c.channelId, direction := .out, measureId := c.measureId
      , conceptId := some c.conceptId, reason := .cancelled, params := c.params
      , locus := c.locus, sourceTag := sourceTag }
    have hstep : cancelOutStep (traceAdapter adp) ctxId runId sourceTag ((w, tr), acc) c =
        if !c.closed then ((adp.closeChannel w info, tr ++ [.closeCh info]), acc ++ [{ c with closed := true, woken := false }])
        else ((w, tr), acc ++ [c]) := rfl
    rw [hstep]
    cases hc : c.closed
    · simp only [Bool.not_false, ↓reduceIte]
      have h := ih (adp.closeChannel w info) (tr ++ [.closeCh info]) (acc ++ [{ c with closed := true, woken := false }])
      exact ⟨by rw [h.1]; simp [cancelOutCloseEvents, List.append_assoc, info],
             by rw [h.2]; simp [List.append_assoc]⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h := ih w tr (acc ++ [c])
      exact ⟨h.1, by rw [h.2]; simp [List.append_assoc]⟩

private theorem foldl_cancelUnh_trace {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (ctxId runId sourceTag : Nat)
    (cs : List (UnhandledChState nM Locus)) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (acc : List (UnhandledChState nM Locus)) :
    (cs.foldl (cancelUnhandledStep (traceAdapter adp) ctxId runId sourceTag) ((w, tr), acc)).1.2 =
      tr ++ cancelUnhCloseEvents ctxId runId sourceTag cs := by
  induction cs generalizing w tr acc with
  | nil => simp [cancelUnhCloseEvents]
  | cons u cs ih =>
    rw [List.foldl_cons, cancelUnhCloseEvents, List.filterMap_cons]
    let info : ChannelCloseInfo nM nC Locus :=
      { channel := mkCh ctxId runId u.channelId, direction := .out, measureId := u.measureId
      , conceptId := none, reason := .cancelled, params := [], locus := u.locus
      , sourceTag := sourceTag }
    have hstep : cancelUnhandledStep (traceAdapter adp) ctxId runId sourceTag ((w, tr), acc) u =
        if !u.closed then ((adp.closeChannel w info, tr ++ [.closeCh info]), acc ++ [{ u with closed := true }])
        else ((w, tr), acc ++ [u]) := rfl
    rw [hstep]
    cases hu : u.closed
    · simp only [Bool.not_false, ↓reduceIte]
      rw [ih]; simp [cancelUnhCloseEvents, List.append_assoc, info]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih w tr (acc ++ [u])

private theorem filterMap_all_close {α : Type} {nM nC : Nat} {Locus : Type}
    (xs : List α) (f : α → Option (CallbackEvent nM nC Locus))
    (h : ∀ x ev, f x = some ev → ev.isClose = true) :
    ∀ ev ∈ xs.filterMap f, ev.isClose = true ∧ ev.isOpen = false ∧ ev.isStep = false ∧ ev.isMergeLoci = false ∧ ev.isDiagnostic = false := by
  intro ev hev
  rw [List.mem_filterMap] at hev
  rcases hev with ⟨x, _, hfx⟩
  have hcl := h x ev hfx
  cases ev <;> simp [CallbackEvent.isClose, CallbackEvent.isOpen, CallbackEvent.isStep, CallbackEvent.isMergeLoci, CallbackEvent.isDiagnostic] at hcl ⊢

/-- Cancelling any active Run transitions immediately to `CANCELLED`, closes every boundary channel
(`AllBoundaryClosed`), emits **exact-once** `closeChannel(CANCELLED)` with each channel's live locus
and clamped parameters for every previously open `IN`, `OUT(concept)`, and `OUT(NONE)` channel,
emits **zero** `openChannel`, `stepChannel`, `mergeLoci`, or `onDiagnostic` callbacks, and leaves
`ledger`, `nodeAcc`, `intBufs`, `pendingTokens`, `outChannels.map (·.q)`, and `physicalHeld` frozen. -/
@[ogmr_unit runtimeLifecycle 40 lifecycle_cancel_wake "Immediate Cancellation, Dormant Hold, Wake, and Immediate Open Rejection"]
theorem engine_cancelRun_exact_trace {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
    (hact : vr.run.status = .active) :
    let res := cancelRunCore cg (traceAdapter adp) vr
    let expectedCloses :=
      cancelInCloseEvents (nC := nC) vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.inChannels ++
      cancelOutCloseEvents vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.outChannels ++
      cancelUnhCloseEvents (nC := nC) vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.unhandledChs
    res.run.status = .cancelled ∧
    AllBoundaryClosed res.run ∧
    res.world.2 = vr.world.2 ++ expectedCloses ∧
    (∀ ev ∈ expectedCloses, ev.isClose = true ∧ ev.isOpen = false ∧ ev.isStep = false ∧ ev.isMergeLoci = false ∧ ev.isDiagnostic = false) ∧
    res.run.ledger = vr.run.ledger ∧
    res.run.nodeAcc = vr.run.nodeAcc ∧
    res.run.intBufs = vr.run.intBufs ∧
    res.run.pendingTokens = vr.run.pendingTokens ∧
    res.run.outChannels.map (·.q) = vr.run.outChannels.map (·.q) ∧
    (∀ m : Fin nM, physicalHeld cg res.run m = physicalHeld cg vr.run m) := by
  have hall := engine_cancelRun_all_closed cg (traceAdapter adp) vr hact
  have hne : ¬ (vr.run.status ≠ .active) := fun h => h hact
  dsimp only
  have htrace_and_q :
      (cancelRunCore cg (traceAdapter adp) vr).world.2 =
        vr.world.2 ++ (cancelInCloseEvents (nC := nC) vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.inChannels ++
                       cancelOutCloseEvents vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.outChannels ++
                       cancelUnhCloseEvents (nC := nC) vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.unhandledChs) ∧
      (cancelRunCore cg (traceAdapter adp) vr).run.outChannels.map (·.q) = vr.run.outChannels.map (·.q) := by
    unfold cancelRunCore
    simp only [hne, ↓reduceIte]
    have h1 := foldl_cancelIn_trace adp vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.inChannels vr.world.1 vr.world.2 []
    cases hr1 : vr.run.inChannels.foldl (cancelInStep (traceAdapter adp) vr.run.contextId vr.run.runId vr.run.sourceTag) (vr.world, []) with
    | mk st1 chs1 =>
      cases st1 with
      | mk w1 tr1 =>
        rw [hr1] at h1; dsimp only at h1
        have h2 := foldl_cancelOut_trace adp vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.outChannels w1 tr1 []
        cases hr2 : vr.run.outChannels.foldl (cancelOutStep (traceAdapter adp) vr.run.contextId vr.run.runId vr.run.sourceTag) ((w1, tr1), []) with
        | mk st2 chs2 =>
          cases st2 with
          | mk w2 tr2 =>
            rw [hr2] at h2; dsimp only at h2
            have h3 := foldl_cancelUnh_trace adp vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.unhandledChs w2 tr2 []
            dsimp only
            rw [h3, h2.1, h1]
            exact ⟨by simp [List.append_assoc], by simpa using h2.2⟩
  have hevClose : ∀ ev ∈ (cancelInCloseEvents (nC := nC) vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.inChannels ++
                          cancelOutCloseEvents vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.outChannels ++
                          cancelUnhCloseEvents (nC := nC) vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.unhandledChs),
      ev.isClose = true ∧ ev.isOpen = false ∧ ev.isStep = false ∧ ev.isMergeLoci = false ∧ ev.isDiagnostic = false := by
    intro ev hev
    simp only [List.mem_append] at hev
    rcases hev with (h1 | h2) | h3
    · exact filterMap_all_close _ _ (fun _ _ h => by split at h <;> cases h; rfl) ev h1
    · exact filterMap_all_close _ _ (fun _ _ h => by split at h <;> cases h; rfl) ev h2
    · exact filterMap_all_close _ _ (fun _ _ h => by split at h <;> cases h; rfl) ev h3
  have hledger : (cancelRunCore cg (traceAdapter adp) vr).run.ledger = vr.run.ledger := by
    unfold cancelRunCore; simp [hne]
  have hacc : (cancelRunCore cg (traceAdapter adp) vr).run.nodeAcc = vr.run.nodeAcc := by
    unfold cancelRunCore; simp [hne]
  have hbuf : (cancelRunCore cg (traceAdapter adp) vr).run.intBufs = vr.run.intBufs := by
    unfold cancelRunCore; simp [hne]
  have htok : (cancelRunCore cg (traceAdapter adp) vr).run.pendingTokens = vr.run.pendingTokens := by
    unfold cancelRunCore; simp [hne]
  have hheld : ∀ m : Fin nM, physicalHeld cg (cancelRunCore cg (traceAdapter adp) vr).run m = physicalHeld cg vr.run m := by
    intro m
    have hb1 := vr.inv.1 m
    have hb2 := (cancelRunCore cg (traceAdapter adp) vr).inv.1 m
    rw [hledger] at hb2
    unfold LedgerBalanced at hb1 hb2
    have heq := hb2.symm.trans hb1
    have hadd_mid : ∀ a b c x y : Rat, ((a + x) + b) + c = ((a + y) + b) + c → x = y := fun a b c x y h => by
      have h1 := congrArg (fun z => -a + (z + -c + -b)) h
      have hsub : ∀ p q : Rat, (p + q) + -q = p := fun p q => by rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rw [hsub, hsub, hsub, hsub, ← Rat.add_assoc, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add] at h1
      exact h1
    exact hadd_mid _ _ _ _ _ heq
  exact ⟨hall.1, hall.2, htrace_and_q.1, hevClose, hledger, hacc, hbuf, htok, htrace_and_q.2, hheld⟩

/-! ## 3. Auto-`IN` First-Tick Open Trace, Zero Reopen & Immediate-Close -/

/-- Once automatic `IN` entries have been opened on the first tick (`inEntriesOpened = true`),
all subsequent invocations of `vrEnsureInEntriesOpened` are strict no-ops emitting **zero**
Adapter callbacks. -/
@[ogmr_prop lifecycle_ledger 50 "Idempotent First-Tick Auto-IN Opening (Zero Reopen)"]
theorem engine_autoIn_reopen_zero_callbacks {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
    (hopened : vr.run.inEntriesOpened = true) :
    vrEnsureInEntriesOpened (traceAdapter adp) vr = vr ∧
    (vrEnsureInEntriesOpened (traceAdapter adp) vr).world.2 = vr.world.2 := by
  unfold vrEnsureInEntriesOpened
  simp [hopened]

/-- Per-entry observable callback trace of `openAutoInStep`: emits exact 1 `openChannel` with
canonical `ChannelOpenInfo`, `BANDWIDTH_CLAMPED` iff `effectiveB = .finite b` with `b < 0`,
immediate `closeChannel(BY_WORLD)` iff `shouldClose || clampBandwidth effectiveB = .finite 0`,
and **zero** `stepChannel` callbacks. -/
@[ogmr_prop lifecycle_ledger 60 "Exact Canonical Auto-IN Open Trace and Zero-Bandwidth Closure"]
theorem engine_openAutoInStep_exact_trace {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (ctxId rId srcTag : Nat) (initLoc : Locus)
    (w : W) (tr : List (CallbackEvent nM nC Locus))
    (chs : List (InChState nM nCV Locus)) (cid : Nat) (p : InEntryDef nM nCV) :
    let openInfo : ChannelOpenInfo nM nC Locus :=
      { channel := mkCh ctxId rId cid, direction := .inp, measureId := p.measure, conceptId := none
      , params := [], topologyBandwidth := p.topoB, locus := initLoc, sourceTag := srcTag }
    let rep := (adp.openChannel w openInfo).2
    let diagEvs : List (CallbackEvent nM nC Locus) :=
      match rep.effectiveB with
      | .finite b => if b < 0 then [.diag { code := .bandwidthClamped, channel := some (mkCh ctxId rId cid), reported := b, clamped := 0 }] else []
      | .infinite => []
    let closed0 := rep.shouldClose || decide (clampBandwidth rep.effectiveB = .finite 0)
    let closeEvs : List (CallbackEvent nM nC Locus) :=
      if closed0 then
        [.closeCh { channel := mkCh ctxId rId cid, direction := .inp, measureId := p.measure
                  , conceptId := none, reason := .byWorld, params := []
                  , locus := rep.newLocus.getD initLoc, sourceTag := srcTag }]
      else []
    let res := openAutoInStep (traceAdapter adp) ctxId rId srcTag initLoc ((w, tr), chs, cid) p
    res.1.2 = tr ++ ([.openCh openInfo] ++ diagEvs ++ closeEvs) ∧
    (∀ ev ∈ ([.openCh openInfo] ++ diagEvs ++ closeEvs), ev.isStep = false) ∧
    res.2.2 = cid + 1 := by
  rcases adp with ⟨o, s, c, m, d⟩
  dsimp only [openAutoInStep, traceAdapter]
  cases h : o w
      { channel := mkCh ctxId rId cid, direction := .inp, measureId := p.measure, conceptId := none
      , params := [], topologyBandwidth := p.topoB, locus := initLoc, sourceTag := srcTag } with
  | mk w1 rep =>
    dsimp only
    cases hB : rep.effectiveB with
    | infinite =>
      cases hcl : (rep.shouldClose || decide (clampBandwidth .infinite = .finite 0)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
      · refine ⟨trivial, ?_, trivial⟩
        intro ev hev; rw [List.mem_singleton] at hev; rw [hev]; rfl
      · refine ⟨trivial, ?_, trivial⟩
        intro ev hev; simp only [List.mem_append, List.mem_singleton] at hev
        rcases hev with rfl | rfl <;> rfl
    | finite b =>
      by_cases hn : b < 0
      · simp only [hn, ↓reduceIte]
        cases hcl : (rep.shouldClose || decide (clampBandwidth (.finite b) = .finite 0)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
        · refine ⟨trivial, ?_, trivial⟩
          intro ev hev; simp only [List.mem_append, List.mem_singleton] at hev
          rcases hev with rfl | rfl <;> rfl
        · refine ⟨trivial, ?_, trivial⟩
          intro ev hev; simp only [List.mem_append, List.mem_singleton] at hev
          rcases hev with rfl | rfl | rfl <;> rfl
      · simp only [hn, ↓reduceIte]
        cases hcl : (rep.shouldClose || decide (clampBandwidth (.finite b) = .finite 0)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
        · refine ⟨trivial, ?_, trivial⟩
          intro ev hev; rw [List.mem_singleton] at hev; rw [hev]; rfl
        · refine ⟨trivial, ?_, trivial⟩
          intro ev hev; simp only [List.mem_append, List.mem_singleton] at hev
          rcases hev with rfl | rfl <;> rfl

/-! ## 4. Immediate `openChannel` `shouldClose = true` on `OUT(concept)` -/

private theorem traceAdapter_resolvePoolLocus_merge_only {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (fb : Locus) (ex : Option (Locus × Rat)) (inc : List (Locus × Rat)) :
    ∃ suf, (resolvePoolLocus (traceAdapter adp) (w, tr) fb ex inc).1.2 = tr ++ suf ∧
           (∀ ev ∈ suf, ev.isMergeLoci = true) := by
  unfold resolvePoolLocus
  dsimp only
  split
  · exact ⟨[], by simp, fun _ h => by cases h⟩
  · exact ⟨[], by simp, fun _ h => by cases h⟩
  · exact ⟨[.mergeLoci _], rfl, fun ev hev => by
      rw [List.mem_singleton] at hev; rw [hev]; rfl⟩

private theorem traceAdapter_addToIntBuf_no_conceptStep {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (eid : Nat) (m0 : Fin nM) (sh : Rat) (loc : Locus) (rdt span : Rat)
    (bs : List (IntBuf nM nCV Locus)) (w' : W) (tr' : List (CallbackEvent nM nC Locus))
    (bs' : List (IntBuf nM nCV Locus))
    (h : addToIntBuf (traceAdapter adp) (w, tr) eid m0 sh loc rdt span bs = some ((w', tr'), bs')) :
    ∃ suf, tr' = tr ++ suf ∧ ∀ ev ∈ suf, ev.isConceptStep = false ∧ ev.isOpen = false ∧ ev.isClose = false := by
  induction bs generalizing w' tr' bs' with
  | nil => cases h
  | cons ib ibs ih =>
    unfold addToIntBuf at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨_, htr⟩, _⟩
      exact ⟨[], by simp [htr], fun _ hm => by cases hm⟩
    · cases hgo : addToIntBuf (traceAdapter adp) (w, tr) eid m0 sh loc rdt span ibs with
      | none => rw [hgo] at h; cases h
      | some p =>
        rw [hgo] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hw_eq, _⟩
        have htr' : p.1.2 = tr' := congrArg Prod.snd hw_eq
        rw [← htr']
        exact ih p.1.1 p.1.2 p.2 hgo

theorem traceAdapter_routeAllocated_no_conceptStep {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (m0 : Fin nM) (loc : Locus) (ic : Bool) (sk : StreamKey) (rdt : Rat)
    (al : List (CoreEdge nCV × Rat)) (bs : List (IntBuf nM nCV Locus))
    (ts : List (Token nM nCV Locus)) (zh : Nat) (rs : Rat) (zr : List (ZeroVisit nCV Locus) := [])
    (spanDt : Option Rat := none) (credit : Bool := true) :
    ∃ suf, (routeAllocated (traceAdapter adp) (w, tr) m0 loc ic sk rdt al bs ts zh rs zr spanDt credit).1.2 = tr ++ suf ∧
           ∀ ev ∈ suf, ev.isConceptStep = false ∧ ev.isOpen = false ∧ ev.isClose = false := by
  induction al generalizing w tr bs ts with
  | nil => exact ⟨[], by simp [routeAllocated], fun _ h => by cases h⟩
  | cons p rest ih =>
    rcases p with ⟨e, sh⟩
    unfold routeAllocated
    by_cases hsh : sh = 0
    · simp only [hsh, ↓reduceIte]; exact ih w tr bs ts
    · simp only [hsh, ↓reduceIte]
      cases e.bandwidth with
      | infinite => exact ih w tr bs _
      | finite b =>
        cases hadd : addToIntBuf (traceAdapter adp) (w, tr) e.edgeId m0 sh loc rdt (arrivalSpan ic rdt spanDt) bs with
        | none => exact ih w tr _ ts
        | some q =>
          rcases q with ⟨⟨w1, tr1⟩, bs1⟩
          rcases traceAdapter_addToIntBuf_no_conceptStep adp w tr e.edgeId m0 sh loc rdt (arrivalSpan ic rdt spanDt) bs w1 tr1 bs1 hadd with ⟨s1, htr1, hs1⟩
          rcases ih w1 tr1 bs1 ts with ⟨s2, htr2, hs2⟩
          refine ⟨s1 ++ s2, by rw [htr2, htr1, List.append_assoc], fun ev hev => ?_⟩
          rw [List.mem_append] at hev
          cases hev with
          | inl h1 => exact hs1 ev h1
          | inr h2 => exact hs2 ev h2

theorem traceAdapter_emitUnhandled_no_conceptStep {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (nid : Nat) (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dt amt : Rat) (loc : Locus) (pk : Option UnhandledKey) (tag ctxId rid : Nat) :
    ∃ suf, (emitUnhandled (traceAdapter adp) (w, tr) nid chs m dt amt loc pk tag ctxId rid).1.2 = tr ++ suf ∧
           ∀ ev ∈ suf, ev.isConceptStep = false := by
  unfold emitUnhandled
  by_cases hamt : amt ≤ 0
  · simp only [hamt, ↓reduceIte]; exact ⟨[], by simp, fun _ h => by cases h⟩
  · simp only [hamt, ↓reduceIte]
    cases pk with
    | none =>
      let ch := mkCh ctxId rid nid
      let oI : ChannelOpenInfo nM nC Locus :=
        { channel := ch, direction := .out, measureId := m, conceptId := none
        , params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := tag }
      let sI : ChannelStepInfo nM nC Locus :=
        { channel := ch, direction := .out, measureId := m, conceptId := none
        , params := [], dTau := dt, budget := .finite amt, locus := loc, sourceTag := tag }
      let cI : ChannelCloseInfo nM nC Locus :=
        { channel := ch, direction := .out, measureId := m, conceptId := none
        , reason := .depleted, params := [], locus := loc, sourceTag := tag }
      refine ⟨[.openCh oI, .stepCh sI, .closeCh cI], ?_, ?_⟩
      · simp [traceAdapter_open, traceAdapter_step, traceAdapter_close, ch, oI, sI, cI, List.append_assoc]
      · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl <;> rfl
    | some key =>
      dsimp only
      split
      · rename_i ex _
        by_cases hp : ex.pendingAmt > 0
        · simp only [hp, ↓reduceIte]
          exact ⟨[.mergeLoci [(ex.locus, ex.pendingAmt), (loc, amt)]], rfl,
                 fun ev hev => by rw [List.mem_singleton] at hev; rw [hev]; rfl⟩
        · simp only [hp, ↓reduceIte]
          exact ⟨[], by simp, fun _ h => by cases h⟩
      · let oI : ChannelOpenInfo nM nC Locus :=
          { channel := mkCh ctxId rid nid, direction := .out, measureId := m, conceptId := none
          , params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := tag }
        exact ⟨[.openCh oI], rfl, fun ev hev => by rw [List.mem_singleton] at hev; rw [hev]; rfl⟩

private theorem routeAllocated_world {nM nC nCV : Nat} {W L : Type}
    (adp : Adapter nM nC W L) (w : W) (m : Fin nM) (loc : L) (ic : Bool)
    (sk : StreamKey) (dt : Rat) (al : List (CoreEdge nCV × Rat))
    (bs : List (IntBuf nM nCV L)) (ts : List (Token nM nCV L))
    (zh : Nat) (ref : Rat) (zr : List (ZeroVisit nCV L)) (span : Option Rat) (credit : Bool) :
    (routeAllocated adp w m loc ic sk dt al bs ts zh ref zr span credit).1 = w := by
  have same (id : Nat) (s : Rat) (xs ys : List (IntBuf nM nCV L)) (w' : W)
      (he : addToIntBuf adp w id m s loc dt (arrivalSpan ic dt span) xs = some (w', ys)) : w' = w := by
    induction xs generalizing ys with
    | nil => cases he
    | cons b rest ih =>
      unfold addToIntBuf at he
      split at he
      · cases he; rfl
      · cases hr : addToIntBuf adp w id m s loc dt (arrivalSpan ic dt span) rest with
        | none => rw [hr] at he; cases he
        | some p => rw [hr] at he; cases he; exact ih _ hr
  induction al generalizing bs ts with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨e, s⟩ := p
    unfold routeAllocated
    split
    · exact ih _ _
    cases e.bandwidth with
    | infinite => exact ih _ _
    | finite _ =>
      cases h : addToIntBuf adp w e.edgeId m s loc dt (arrivalSpan ic dt span) bs with
      | none => exact ih _ _
      | some p =>
        obtain ⟨w', bs'⟩ := p
        have hw := same _ _ _ _ _ h
        rw [hw]
        exact ih _ _

/-- The terminal suffix and persistent sink state immediately after rejection.
The tick flush uses the pending duration and resets it for the next feed. -/
def RejectedRestTrace {nM nC : Nat} {Locus : Type}
    (chs : List (UnhandledChState nM Locus)) (nid ctxId rid tag : Nat)
    (m : Fin nM) (loc : Locus) (rem avail0 restSpan : Rat) (continuous : Bool)
    (key : UnhandledKey) (events : List (CallbackEvent nM nC Locus))
    (nextId : Nat) (after : List (UnhandledChState nM Locus)) : Prop :=
  let ch := mkCh ctxId rid nid
  let opening : CallbackEvent nM nC Locus := .openCh
    { channel := ch, direction := .out, measureId := m, conceptId := none
      params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := tag }
  if rem ≤ 0 then events = [] ∧ nextId = nid ∧ after = chs
  else if continuous then
    match chs.find? (fun c => !c.closed ∧ c.key = key ∧ c.measureId = m) with
    | none =>
      events = [opening] ∧ nextId = nid + 1 ∧
      after = chs ++ [{ channelId := nid, key := key, measureId := m, locus := loc
                        fedThisTick := true, closed := false, pendingAmt := rem
                        pendingDt := clampNonneg restSpan }]
    | some old =>
      events = (if old.pendingAmt > 0 then
        [.mergeLoci [(old.locus, old.pendingAmt), (loc, rem)]] else []) ∧
      nextId = nid ∧
      ∃ merged, after = chs.map (fun c =>
        if c.channelId = old.channelId then
          { c with locus := if old.pendingAmt > 0 then merged else loc
                   fedThisTick := true, pendingAmt := c.pendingAmt + rem
                   pendingDt := fmax old.pendingDt (clampNonneg restSpan) }
        else c)
  else
    events = [opening,
      .stepCh { channel := ch, direction := .out, measureId := m, conceptId := none
                params := [], dTau := avail0, budget := .finite rem, locus := loc, sourceTag := tag },
      .closeCh { channel := ch, direction := .out, measureId := m, conceptId := none
                 reason := .depleted, params := [], locus := loc, sourceTag := tag }] ∧
    nextId = nid + 1 ∧ after = chs

private theorem rejectedRestTrace_exact {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (st : W × List (CallbackEvent nM nC Locus))
    (chs : List (UnhandledChState nM Locus)) (nid ctxId rid tag : Nat)
    (m : Fin nM) (loc : Locus) (rem avail0 restSpan : Rat) (continuous : Bool)
    (key : UnhandledKey) :
    let eu := emitUnhandled (traceAdapter adp) st nid chs m
      (if continuous then restSpan else avail0) rem loc (if continuous then some key else none) tag ctxId rid
    ∃ events, eu.1.2 = st.2 ++ events ∧
      RejectedRestTrace chs nid ctxId rid tag m loc rem avail0 restSpan continuous key events eu.2.1 eu.2.2 := by
  dsimp only [emitUnhandled, RejectedRestTrace]
  by_cases h : rem ≤ 0
  · simp [h]
  simp only [h, ↓reduceIte]
  cases continuous with
  | false => simp [traceAdapter, List.append_assoc]
  | true =>
    simp only [↓reduceIte]
    cases hf : chs.find? (fun c => !c.closed ∧ c.key = key ∧ c.measureId = m) with
    | none => exact ⟨_, rfl, rfl, rfl, rfl⟩
    | some old =>
      by_cases hp : old.pendingAmt > 0
      · simp only [hp, ↓reduceIte]
        exact ⟨_, rfl, rfl, trivial, (adp.mergeLoci st.1 [(old.locus, old.pendingAmt), (loc, rem)]).2, rfl⟩
      · simp only [hp, ↓reduceIte]
        exact ⟨[], by simp, rfl, trivial, loc, trivial⟩

/-- Whenever `vrFeedHeadToOutCh` opens a fresh `OUT(concept)` channel (`refillOutCh = none`) and
the Adapter returns `shouldClose = true`, the observable trace strictly follows the exact order
`sPre ++ [.openCh openInfo] ++ sDiag ++ [.closeCh closeInfo] ++ sUnh` with **zero**
`stepChannel` callbacks on the concept channel and **zero** callbacks during `REST` routing
(`sRest = []`), where `sPre` contains only optional pre-open `mergeLoci` events,
`sDiag` contains only optional clamping diagnostics. A nonpositive REST remainder gives
an empty suffix. A positive discrete remainder gives `[openCh, stepCh, closeCh(.depleted)]`
immediately with `dTau = avail0`. A positive continuous remainder opens or reuses the
persistent `OUT(NONE)` channel keyed by node, stream origin and measure. Only an existing
positive pending amount triggers a merge. The tick flush steps the same ID with the
clipped active span `min(t.effSpan, avail0)`, taking the maximum across coalesced feeds.
The rejected concept channel closes with `q = 0` and `streamKey = none`. Absorption stays
unchanged and `ledger.unhandled` increases by the exact unallocated REST remainder. -/
@[ogmr_prop lifecycle_cancel_wake 20 "Exact Open-Close Trace and REST Routing on Immediate OUT Rejection"]
theorem engine_out_openShouldClose_exact_trace_and_rest {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (ht : vr.run.pendingTokens = t :: ts)
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat)
    (hAllowed : t.blockedAt t.targetNode = false)
    (hNoRefill : refillOutCh (traceAdapter adp) vr.world t tickDt vr.run.outChannels = none)
    (hShouldClose :
      let pLoc := resolvePoolLocus (traceAdapter adp) vr.world t.locus none (tokenWeightedLoci t 1)
      let openInfo : ChannelOpenInfo nM nC Locus :=
        { channel := mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId, direction := .out
        , measureId := t.measureId, conceptId := some conceptId
        , params := params, topologyBandwidth := topoB
        , locus := pLoc.2, sourceTag := vr.run.sourceTag }
      (adp.openChannel pLoc.1.1 openInfo).2.shouldClose = true) :
    let res := vrFeedHeadToOutCh (traceAdapter adp) vr ⟨t, ts, ht⟩ conceptId params topoB tickDt
    let pLoc := resolvePoolLocus (traceAdapter adp) vr.world t.locus none (tokenWeightedLoci t 1)
    let cid := vr.run.nextChannelId
    let openInfo : ChannelOpenInfo nM nC Locus :=
      { channel := mkCh vr.run.contextId vr.run.runId cid, direction := .out
      , measureId := t.measureId, conceptId := some conceptId
      , params := params, topologyBandwidth := topoB
      , locus := pLoc.2, sourceTag := vr.run.sourceTag }
    let rep := (adp.openChannel pLoc.1.1 openInfo).2
    let loc1 := rep.newLocus.getD pLoc.2
    let closeInfo : ChannelCloseInfo nM nC Locus :=
      { channel := mkCh vr.run.contextId vr.run.runId cid, direction := .out
      , measureId := t.measureId, conceptId := some conceptId
      , reason := .byWorld, params := params
      , locus := loc1, sourceTag := vr.run.sourceTag }
    let rem := (allocateEdges (coreExitEdges cg t.targetNode .rest) t.amount).2
    let avail0 := clampNonneg (fmin t.remDt tickDt)
    let restSpan := if t.isContinuous then fmin t.effSpan avail0 else 0
    let fsk := if t.isContinuous then t.streamKey else StreamKey.outFlow cid
    (∃ sPre sDiag sRest sUnh,
      res.world.2 = vr.world.2 ++ sPre ++ [.openCh openInfo] ++ sDiag ++ [.closeCh closeInfo] ++ sRest ++ sUnh ∧
      (∀ ev ∈ sPre, ev.isMergeLoci = true) ∧
      (∀ ev ∈ sDiag, ev.isDiagnostic = true) ∧
      sRest = [] ∧
      RejectedRestTrace vr.run.unhandledChs (cid + 1) vr.run.contextId vr.run.runId vr.run.sourceTag
        t.measureId loc1 rem avail0 restSpan t.isContinuous (.restSpill t.targetNode.val fsk)
        sUnh res.run.nextChannelId res.run.unhandledChs) ∧
    (∀ m : Fin nM, (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed) ∧
    (res.run.ledger t.measureId).unhandled = (vr.run.ledger t.measureId).unhandled + rem ∧
    (∃ closedCh ∈ res.run.outChannels,
      closedCh.channelId = cid ∧ closedCh.closed = true ∧ closedCh.q = 0 ∧ closedCh.streamKey = none) := by
  dsimp only
  have hUnfold :
      (vrFeedHeadToOutCh (traceAdapter adp) vr ⟨t, ts, ht⟩ conceptId params topoB tickDt).world =
        (vrFeedHeadToOutChWorldRun (traceAdapter adp) vr t ts conceptId params topoB tickDt).1 ∧
      (vrFeedHeadToOutCh (traceAdapter adp) vr ⟨t, ts, ht⟩ conceptId params topoB tickDt).run =
        (vrFeedHeadToOutChWorldRun (traceAdapter adp) vr t ts conceptId params topoB tickDt).2 := by
    unfold vrFeedHeadToOutCh
    split
    · rename_i hnil; rw [ht] at hnil; cases hnil
    · rename_i t' ts' hcons
      rw [ht] at hcons; injection hcons with ht1 hts1; subst ht1 hts1
      simp only [hAllowed, Bool.false_eq_true, ↓reduceIte, and_self]
  rw [hUnfold.1, hUnfold.2]
  unfold vrFeedHeadToOutChWorldRun
  rw [hNoRefill]
  dsimp only
  let pLoc := resolvePoolLocus (traceAdapter adp) vr.world t.locus none (tokenWeightedLoci t 1)
  let cid := vr.run.nextChannelId
  let openInfo : ChannelOpenInfo nM nC Locus :=
    { channel := mkCh vr.run.contextId vr.run.runId cid, direction := .out
    , measureId := t.measureId, conceptId := some conceptId
    , params := params, topologyBandwidth := topoB
    , locus := pLoc.2, sourceTag := vr.run.sourceTag }
  have hcl : ((traceAdapter adp).openChannel pLoc.1 openInfo).2.shouldClose = true := hShouldClose
  rw [ite_eq_left hcl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases traceAdapter_resolvePoolLocus_merge_only adp vr.world.1 vr.world.2 t.locus none (tokenWeightedLoci t 1) with ⟨s0, hs0_eq, hs0_ok⟩
    let w1raw := (adp.openChannel pLoc.1.1 openInfo).1
    let rep := (adp.openChannel pLoc.1.1 openInfo).2
    let trOpen := pLoc.1.2 ++ [.openCh openInfo]
    have hw1 :
        ∃ sDiag,
          (match rep.effectiveB with
           | .finite b => if b < 0 then (traceAdapter adp).onDiagnostic (w1raw, trOpen) { code := .bandwidthClamped, channel := some (mkCh vr.run.contextId vr.run.runId cid), reported := b, clamped := 0 } else (w1raw, trOpen)
           | .infinite => (w1raw, trOpen)).2 = trOpen ++ sDiag ∧
          ∀ ev ∈ sDiag, ev.isDiagnostic = true := by
      cases rep.effectiveB with
      | infinite => exact ⟨[], by simp, fun _ h => by cases h⟩
      | finite b =>
        by_cases hn : b < 0
        · simp only [hn, ↓reduceIte, traceAdapter_diag]
          exact ⟨[.diag { code := .bandwidthClamped, channel := some (mkCh vr.run.contextId vr.run.runId cid), reported := b, clamped := 0 }], rfl,
                 fun ev hev => by rw [List.mem_singleton] at hev; rw [hev]; rfl⟩
        · simp only [hn, ↓reduceIte]; exact ⟨[], by simp, fun _ h => by cases h⟩
    rcases hw1 with ⟨sDiag, hsDiag_eq, hsDiag_ok⟩
    let stW1 := match rep.effectiveB with
      | .finite b => if b < 0 then (traceAdapter adp).onDiagnostic (w1raw, trOpen) { code := .bandwidthClamped, channel := some (mkCh vr.run.contextId vr.run.runId cid), reported := b, clamped := 0 } else (w1raw, trOpen)
      | .infinite => (w1raw, trOpen)
    let loc1 := rep.newLocus.getD pLoc.2
    let closeInfo : ChannelCloseInfo nM nC Locus :=
      { channel := mkCh vr.run.contextId vr.run.runId cid, direction := .out
      , measureId := t.measureId, conceptId := some conceptId
      , reason := .byWorld, params := params
      , locus := loc1, sourceTag := vr.run.sourceTag }
    let wClose := (traceAdapter adp).closeChannel stW1 closeInfo
    have hwClose_tr : wClose.2 = stW1.2 ++ [.closeCh closeInfo] := rfl
    let restAl := allocateEdges (coreExitEdges cg t.targetNode .rest) t.amount
    let fsk : StreamKey := if t.isContinuous then t.streamKey else .outFlow cid
    let avail0 := clampNonneg (fmin t.remDt tickDt)
    let restSpan := if t.isContinuous then fmin t.effSpan avail0 else 0
    let routeSpan := if t.isContinuous then some restSpan else none
    let rt := routeAllocated (traceAdapter adp) wClose t.measureId loc1 t.isContinuous fsk avail0 restAl.1 vr.run.intBufs ts (t.zeroHops + 1) t.refScale (.node t.targetNode :: t.zeroRejected) routeSpan false
    have hsRt_eq : rt.1.2 = wClose.2 ++ [] := by
      unfold rt
      rw [routeAllocated_world, List.append_nil]
    let key := UnhandledKey.restSpill t.targetNode.val fsk
    let eu := emitUnhandled (traceAdapter adp) rt.1 (cid + 1) vr.run.unhandledChs t.measureId
      (if t.isContinuous then restSpan else avail0) restAl.2 loc1 (if t.isContinuous then some key else none)
      vr.run.sourceTag vr.run.contextId vr.run.runId
    obtain ⟨sUnh, hsUnh_eq, hsUnh_ok⟩ := rejectedRestTrace_exact adp rt.1 vr.run.unhandledChs
      (cid + 1) vr.run.contextId vr.run.runId vr.run.sourceTag t.measureId loc1 restAl.2 avail0
      restSpan t.isContinuous key
    refine ⟨s0, sDiag, [], sUnh, ?_, hs0_ok, hsDiag_ok, rfl, hsUnh_ok⟩
    change eu.1.2 = _
    rw [hsUnh_eq, hsRt_eq, hwClose_tr, hsDiag_eq]
    dsimp only [trOpen]
    rw [hs0_eq]
  · intro m; simp [ledgerUnhandled]; split <;> rfl
  · simp [ledgerUnhandled]; rfl
  · refine ⟨_, List.mem_append_right _ (List.Mem.head _), rfl, rfl, rfl, rfl⟩

/-! ## 5. Complete `OUT(NONE)` Unrefusable Firewall & Per-Tick Coalesced Trace -/

/-- Exact discrete 3-event trace of `emitUnhandled` when `persistKey = none` and `amt > 0`:
emits `[openCh(OUT(NONE), B=∞), stepCh(OUT(NONE), budget=.finite amt), closeCh(OUT(NONE), DEPLETED)]`
in strict order, advancing `nextChannelId` by 1 without polluting persistent `unhandledChs`. -/
@[ogmr_prop lifecycle_firewall 20 "Exact Discrete 3-Event Unhandled Sink Trace"]
theorem engine_emitUnhandled_discrete_exact_trace {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (nextId : Nat) (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dTau amt : Rat) (hpos : (0 : Rat) < amt) (locus : Locus)
    (srcTag ctxId runId : Nat) :
    let ch := mkCh ctxId runId nextId
    let eu := emitUnhandled (traceAdapter adp) (w, tr) nextId chs m dTau amt locus none srcTag ctxId runId
    eu.1.2 = tr ++
      [ .openCh { channel := ch, direction := .out, measureId := m, conceptId := none
                , params := [], topologyBandwidth := .infinite, locus := locus, sourceTag := srcTag }
      , .stepCh { channel := ch, direction := .out, measureId := m, conceptId := none
                , params := [], dTau := dTau, budget := .finite amt, locus := locus, sourceTag := srcTag }
      , .closeCh { channel := ch, direction := .out, measureId := m, conceptId := none
                 , reason := .depleted, params := [], locus := locus, sourceTag := srcTag } ] ∧
    eu.2.1 = nextId + 1 ∧
    eu.2.2 = chs := by
  have hnotle : ¬ (amt ≤ 0) := Rat.not_le.mpr hpos
  unfold emitUnhandled
  simp [hnotle, traceAdapter_open, traceAdapter_step, traceAdapter_close, List.append_assoc]

def flushUnhandledStepEvents {nM nC : Nat} {Locus : Type} (ctxId runId sourceTag : Nat)
    (us : List (UnhandledChState nM Locus)) : List (CallbackEvent nM nC Locus) :=
  us.filterMap (fun u =>
    if !u.closed && decide (u.pendingAmt > (0 : Rat)) then
      some (.stepCh { channel := mkCh ctxId runId u.channelId, direction := .out, measureId := u.measureId
                    , conceptId := none, params := [], dTau := u.pendingDt
                    , budget := .finite u.pendingAmt, locus := u.locus, sourceTag := sourceTag })
    else none)

private theorem foldl_flushUnhandled_trace {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (ctxId runId sourceTag : Nat)
    (us : List (UnhandledChState nM Locus)) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (acc : List (UnhandledChState nM Locus)) :
    (us.foldl (flushUnhandledStep (traceAdapter adp) ctxId runId sourceTag) ((w, tr), acc)).1.2 =
      tr ++ flushUnhandledStepEvents ctxId runId sourceTag us := by
  induction us generalizing w tr acc with
  | nil => simp [flushUnhandledStepEvents]
  | cons u us ih =>
    rw [List.foldl_cons, flushUnhandledStepEvents, List.filterMap_cons]
    let info : ChannelStepInfo nM nC Locus :=
      { channel := mkCh ctxId runId u.channelId, direction := .out, measureId := u.measureId
      , conceptId := none, params := [], dTau := u.pendingDt
      , budget := .finite u.pendingAmt, locus := u.locus, sourceTag := sourceTag }
    have hstep : flushUnhandledStep (traceAdapter adp) ctxId runId sourceTag ((w, tr), acc) u =
        if !u.closed && decide (u.pendingAmt > (0 : Rat)) then
          (((adp.stepChannel w info).1, tr ++ [.stepCh info]), acc ++ [{ u with pendingAmt := 0, pendingDt := 0 }])
        else ((w, tr), acc ++ [u]) := rfl
    rw [hstep]
    cases hc : (!u.closed && decide (u.pendingAmt > (0 : Rat)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih w tr (acc ++ [u])
    · simp only [↓reduceIte]
      rw [ih]; simp [flushUnhandledStepEvents, List.append_assoc, info]

private theorem foldl_flushUnhandled_ignore_reply {nM nC : Nat} {W1 W2 Locus : Type}
    (adp1 : Adapter nM nC W1 Locus) (adp2 : Adapter nM nC W2 Locus)
    (ctxId runId sourceTag : Nat) (us : List (UnhandledChState nM Locus))
    (w1 : W1) (w2 : W2) (acc : List (UnhandledChState nM Locus)) :
    (us.foldl (flushUnhandledStep adp1 ctxId runId sourceTag) (w1, acc)).2 =
    (us.foldl (flushUnhandledStep adp2 ctxId runId sourceTag) (w2, acc)).2 := by
  induction us generalizing w1 w2 acc with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons, flushUnhandledStep]
    cases hc : (!u.closed && decide (u.pendingAmt > (0 : Rat)))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih w1 w2 (acc ++ [u])
    · simp only [↓reduceIte]; exact ih _ _ _

/-- Complete persistent `OUT(NONE)` flush firewall and exact trace:
1. Regardless of what `StepReply` (negative amount, locus change, `shouldClose = true`, or match
   reports) any two Adapters return, `vrFlushPersistentUnhandled` produces the **identically equal**
   `RunState`;
2. Under `traceAdapter`, `vrFlushPersistentUnhandled` emits **exact 1 `stepChannel`** per open
   persistent `OUT(NONE)` channel with `pendingAmt > 0` (coalesced once per tick), and **zero**
   `openChannel`, `closeChannel`, `mergeLoci`, or `onDiagnostic` callbacks. -/
@[ogmr_prop lifecycle_firewall 30 "Exact Persistent Sink Coalesced Flush Firewall and Trace"]
theorem engine_flushPersistentUnhandled_firewall_and_trace {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W1 W2 Locus : Type}
    (adp1 : Adapter nM nC W1 Locus) (vr1 : VerifiedRun cg W1 Locus)
    (adp2 : Adapter nM nC W2 Locus) (vr2 : VerifiedRun cg W2 Locus)
    (hSame : vr1.run = vr2.run)
    (adpT : Adapter nM nC W1 Locus)
    (vrT : VerifiedRun cg (W1 × List (CallbackEvent nM nC Locus)) Locus) :
    (vrFlushPersistentUnhandled adp1 vr1).run = (vrFlushPersistentUnhandled adp2 vr2).run ∧
    (vrFlushPersistentUnhandled (traceAdapter adpT) vrT).world.2 =
      vrT.world.2 ++ flushUnhandledStepEvents (nC := nC) vrT.run.contextId vrT.run.runId vrT.run.sourceTag vrT.run.unhandledChs ∧
    (∀ ev ∈ flushUnhandledStepEvents (nC := nC) vrT.run.contextId vrT.run.runId vrT.run.sourceTag vrT.run.unhandledChs,
      ev.isStep = true ∧ ev.isOpen = false ∧ ev.isClose = false ∧ ev.isConceptStep = false) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold vrFlushPersistentUnhandled
    dsimp only
    rw [hSame]
    congr 1
    exact foldl_flushUnhandled_ignore_reply adp1 adp2 vr2.run.contextId vr2.run.runId vr2.run.sourceTag vr2.run.unhandledChs vr1.world vr2.world []
  · unfold vrFlushPersistentUnhandled
    exact foldl_flushUnhandled_trace adpT vrT.run.contextId vrT.run.runId vrT.run.sourceTag vrT.run.unhandledChs vrT.world.1 vrT.world.2 []
  · intro ev hev
    unfold flushUnhandledStepEvents at hev
    rw [List.mem_filterMap] at hev
    rcases hev with ⟨u, _, hu⟩
    split at hu <;> cases hu
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact terminal effects of one token, including the trace if the resulting
    persistent channels are flushed now. Reuse takes the maximum pending span. -/
def TokenTerminalTrace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W L : Type}
    (adp : Adapter nM nC W L)
    (vr res : VerifiedRun cg (W × List (CallbackEvent nM nC L)) L)
    (t : Token nM nCV L) (avail amount : Rat) (key : UnhandledKey) : Prop :=
  let dt := clampNonneg avail
  (∃ events, res.world.2 = vr.world.2 ++ events ∧
    RejectedRestTrace vr.run.unhandledChs vr.run.nextChannelId vr.run.contextId vr.run.runId
      vr.run.sourceTag t.measureId t.locus amount dt (fmin t.effSpan dt) t.isContinuous key
      events res.run.nextChannelId res.run.unhandledChs) ∧
  (vrFlushPersistentUnhandled (traceAdapter adp) res).world.2 =
    res.world.2 ++ flushUnhandledStepEvents res.run.contextId res.run.runId res.run.sourceTag res.run.unhandledChs

private theorem terminal_trace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W L : Type}
    (adp : Adapter nM nC W L)
    (vr res : VerifiedRun cg (W × List (CallbackEvent nM nC L)) L)
    (t : Token nM nCV L) (avail amount : Rat) (key : UnhandledKey)
    (he : (res.world, res.run.nextChannelId, res.run.unhandledChs) =
      emitUnhandled (traceAdapter adp) vr.world vr.run.nextChannelId vr.run.unhandledChs
        t.measureId (t.terminalDt avail) amount t.locus (if t.isContinuous then some key else none)
        vr.run.sourceTag vr.run.contextId vr.run.runId) :
    TokenTerminalTrace adp vr res t avail amount key := by
  refine ⟨?_, (engine_flushPersistentUnhandled_firewall_and_trace
    adp ⟨vr.world.1, vr.run, vr.inv⟩ (traceAdapter adp) vr rfl adp res).2.1⟩
  have h := rejectedRestTrace_exact adp vr.world vr.run.unhandledChs vr.run.nextChannelId
    vr.run.contextId vr.run.runId vr.run.sourceTag t.measureId t.locus amount
    (clampNonneg avail) (fmin t.effSpan (clampNonneg avail)) t.isContinuous key
  dsimp only [Token.terminalDt] at he
  rw [← he] at h
  exact h

/-- Each conversion hop reports its own loss. For continuous input the persistent
    sink records the smaller of active support and the available window. Its flush
    reports that duration, extended only by a longer pending feed on the same sink. -/
@[ogmr_prop lifecycle_firewall 51 "Active Support of Conversion Losses"]
theorem engine_conversion_terminal_trace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} (adp : Adapter nM nC W L)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC L)) L)
    (t : Token nM nCV L) (ts : List (Token nM nCV L)) (ht : vr.run.pendingTokens = t :: ts)
    (e : ConvEdge nM Rat) (hm : t.measureId = e.u) (avail : Rat) :
    TokenTerminalTrace adp vr (vrConvertHeadHop (traceAdapter adp) vr e avail ⟨t, ts, ht, hm⟩)
      t avail (fclamp e.loss 0 1 * t.amount) (.convLoss t.targetNode.val e.u.val e.v.val t.streamKey) := by
  apply terminal_trace
  unfold vrConvertHeadHop
  split
  · rename_i h; rw [ht] at h; cases h
  · rename_i _ _ h; rw [ht] at h; cases h
    dsimp only
    rw [hm]

/-- A router sends its deficit, or the entire head at the dust cutoff, to the
    same stream key. Continuous feeds contribute only their clipped active span
    to the maximum pending duration reported at flush. -/
@[ogmr_prop lifecycle_firewall 52 "Active Support of Router Deficits and Dust"]
theorem engine_router_terminal_trace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} (adp : Adapter nM nC W L)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC L)) L)
    (t : Token nM nCV L) (ts : List (Token nM nCV L)) (ht : vr.run.pendingTokens = t :: ts)
    (avail eps : Rat) :
    let dust := decide (t.zeroHops ≥ nCV) && decide (eps > 0) && decide (t.amount < eps * t.refScale)
    let spill := if dust then t.amount else (allocateEdges (coreOutEdges cg t.targetNode) t.amount).2
    TokenTerminalTrace adp vr (vrRouteHeadInternal (traceAdapter adp) vr avail eps ⟨t, ts, ht⟩)
      t avail spill (.routerSpill t.targetNode.val t.streamKey) := by
  dsimp only
  apply terminal_trace
  unfold vrRouteHeadInternal
  split
  · rename_i h; rw [ht] at h; cases h
  · rename_i _ _ h; rw [ht] at h; cases h
    dsimp only
    split
    · rfl
    · dsimp only
      rw [routeAllocated_world]

/-- A blocked OUT feed consumes the head without a concept callback. A positive
    continuous return opens or reuses its REST sink and contributes the clipped
    active span. A positive impulse emits the immediate terminal open, step and
    close with the clamped available window. -/
@[ogmr_prop lifecycle_firewall 53 "Blocked OUT Feed and Terminal Channel Reuse"]
theorem engine_blocked_feed_trace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} [DecidableEq L] (adp : Adapter nM nC W L)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC L)) L)
    (t : Token nM nCV L) (ts : List (Token nM nCV L)) (ht : vr.run.pendingTokens = t :: ts)
    (cid : Fin nC) (ps : List Rat) (bw : Bandwidth Rat) (tick : Rat)
    (hb : t.blockedAt t.targetNode = true) :
    let res := vrFeedHeadToOutCh (traceAdapter adp) vr ⟨t, ts, ht⟩ cid ps bw tick
    res = vrDropBlockedOutHead (traceAdapter adp) vr t ts ht tick ∧
    res.run.outChannels = vr.run.outChannels ∧ res.run.pendingTokens = ts ∧
    TokenTerminalTrace adp vr res t (fmin t.remDt tick) t.amount (.restSpill t.targetNode.val t.streamKey) := by
  have he : vrFeedHeadToOutCh (traceAdapter adp) vr ⟨t, ts, ht⟩ cid ps bw tick =
      vrDropBlockedOutHead (traceAdapter adp) vr t ts ht tick := by
    unfold vrFeedHeadToOutCh
    split
    · rename_i h; rw [ht] at h; cases h
    · rename_i _ _ h; rw [ht] at h; cases h
      simp only [hb, ↓reduceIte]
  dsimp only
  rw [he]
  refine ⟨rfl, rfl, rfl, terminal_trace _ _ _ _ _ _ _ ?_⟩
  dsimp only [vrDropBlockedOutHead, vrDropHeadUnhandled, Token.terminalDt]
  rw [clampNonneg_of_nonneg (clampNonneg_nonneg _)]

/-- After promotion and coalescing, dispatch of a blocked OUT head has the same
    terminal trace as direct feeding, including priority over dust cutoff. It
    removes the head without opening or stepping a concept channel. -/
@[ogmr_prop lifecycle_firewall 54 "Blocked OUT Dispatch Before Dust Cutoff"]
theorem engine_blocked_pending_trace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} [DecidableEq L] (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W L)
    (cfg : RunConfig) (vr : VerifiedRun cg (W × List (CallbackEvent nM nC L)) L)
    (tick : Rat) (fuel : Nat) (defer : Option (List Nat))
    (t : Token nM nCV L) (ts : List (Token nM nCV L))
    (ht : (vrPromoteCascadeReady cg cfg defer tick vr).run.pendingTokens = t :: ts)
    (cid : Fin nC) (ps : List Rat) (bw : Bandwidth Rat)
    (ho : cg.nodes t.targetNode = .worldOut t.measureId cid ps bw)
    (hb : (coalesceHeadTokens cg t ts).1.blockedAt t.targetNode = true) :
    let vp := vrPromoteCascadeReady cg cfg defer tick vr
    let vc := vrCoalesceWithHead cg vp t ts ht
    let x := (coalesceHeadTokens cg t ts).1
    let xs := (coalesceHeadTokens cg t ts).2
    ∃ res, vrResolvePendingStep clex (traceAdapter adp) cfg vr tick fuel defer = .inr (res, fuel) ∧
      res.run.outChannels = vc.run.outChannels ∧ res.run.pendingTokens = xs ∧
      TokenTerminalTrace adp vc res x (fmin x.remDt tick) x.amount (.restSpill t.targetNode.val x.streamKey) := by
  let vp := vrPromoteCascadeReady cg cfg defer tick vr
  let vc := vrCoalesceWithHead cg vp t ts ht
  have hc := vrCoalesceWithHead_pendingTokens cg vp t ts ht
  have hv := (coalesceHeadTokens_meta cg t ts).1
  obtain ⟨he, hout, hpop, htrace⟩ := engine_blocked_feed_trace adp vc _ _ hc cid ps bw tick (by rw [hv]; exact hb)
  rw [hv] at htrace
  refine ⟨_, ?_, hout, hpop, htrace⟩
  rw [he]
  have hd : isCascadeTokenDeferred cg cfg defer vp.run t = false := by
    unfold isCascadeTokenDeferred
    split <;> simp [isDeferredExactLifToken, ho, CoreNode.measure]
  have hm : ¬ t.measureId ≠ (cg.nodes t.targetNode).measure := by rw [ho]; exact not_not_intro rfl
  unfold vrResolvePendingStep
  dsimp only
  split
  · rename_i h; rw [ht] at h; cases h
  · rename_i _ _ h; rw [ht] at h; cases h
    simp only [vp] at hd
    simp only [hd, Bool.false_eq_true, ↓reduceIte, hm, dite_false]
    split
    · rename_i _ hn; rw [ho] at hn; cases hn
    · rename_i _ _ _ hn; rw [ho] at hn; cases hn
    · rename_i _ _ _ _ hn; rw [ho] at hn; cases hn
      simp only [hb, ↓reduceIte]
      rfl

/-- Both `vrLeakNode` (clamped positive LIF decay leak $d > 0$) and `vrDropHeadUnhandled`
(dropping an unhandled or cycle-cutoff token) increment `(ledger m).unhandled` by the exact
dissipated measure amount. -/
@[ogmr_prop lifecycle_firewall 40 "Exact Unhandled Ledger Accounting on Leak and Drop"]
theorem engine_unhandled_entry_ledger_exact {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    (∀ (v : Fin nCV) (delta dTau : Rat) (isCont : Bool),
      let d := fclamp delta 0 (vr.run.nodeAcc v)
      0 < d →
      ((vrLeakNode adp vr v delta dTau isCont).run.ledger (cg.nodes v).measure).unhandled =
        (vr.run.ledger (cg.nodes v).measure).unhandled + d) ∧
    (∀ (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
       (ht : vr.run.pendingTokens = t :: ts) (dTau : Rat) (pKey : Option UnhandledKey),
      ((vrDropHeadUnhandled adp vr t ts ht dTau pKey).run.ledger t.measureId).unhandled =
        (vr.run.ledger t.measureId).unhandled + t.amount) := by
  refine ⟨?_, ?_⟩
  · intro v delta dTau isCont d hd
    have hnotle : ¬ (d ≤ 0) := Rat.not_le.mpr hd
    unfold vrLeakNode
    simp [d, hnotle, ledgerUnhandled]; rfl
  · intro t ts ht dTau pKey
    unfold vrDropHeadUnhandled
    simp [ledgerUnhandled]; rfl

/-! ## 6. Stage-0 `vrWakeInChannels` Exact Trace & Zero-Budget Clamping -/

/-- Stage-0 `vrWakeInChannels` steps only open woken `IN` channels at strictly `dTau = 0, budget = .finite 0`,
emits `SUPPLIED_CLAMPED` iff `rep.amount ≠ 0`, emits `closeChannel(BY_WORLD)` iff `rep.shouldClose`,
clears `woken := false`, and leaves `ledger`, `nodeAcc`, `intBufs`, `outChannels`, `pendingTokens`,
and `unhandledChs` identically unchanged. -/
@[ogmr_prop lifecycle_cancel_wake 40 "Stage-0 Zero-Budget IN Wake Trace and Supply Clamping"]
theorem engine_wakeIn_exact_trace_and_clamp {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus) :
    let res := vrWakeInChannels (traceAdapter adp) vr
    res.run.ledger = vr.run.ledger ∧
    res.run.nodeAcc = vr.run.nodeAcc ∧
    res.run.intBufs = vr.run.intBufs ∧
    res.run.outChannels = vr.run.outChannels ∧
    res.run.pendingTokens = vr.run.pendingTokens ∧
    res.run.unhandledChs = vr.run.unhandledChs ∧
    ∃ suf, res.world.2 = vr.world.2 ++ suf ∧
      ∀ ev ∈ suf,
        (match ev with
         | .stepCh info => info.direction = .inp ∧ info.conceptId = none ∧ info.dTau = 0 ∧ info.budget = .finite 0
         | .diag d => d.code = .suppliedClamped ∧ d.clamped = 0
         | .closeCh info => info.direction = .inp ∧ info.conceptId = none ∧ info.reason = .byWorld
         | _ => False) := by
  dsimp only
  unfold vrWakeInChannels
  generalize vr.run.inChannels.filterMap (fun c => if (!c.closed && c.woken) = true then some c.channelId else none) = ids
  have hfold : ∀ (l : List Nat) (cur : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus),
      let r1 := l.foldl (fun (cur : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus) cid =>
        match cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
        | none => cur
        | some ch =>
          let chHandle := mkCh cur.run.contextId cur.run.runId ch.channelId
          let (w1raw, rep) := (traceAdapter adp).stepChannel cur.world
            { channel := chHandle, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := 0, budget := .finite 0
            , locus := ch.locus, sourceTag := cur.run.sourceTag }
          let w1 :=
            if rep.amount ≠ 0 then (traceAdapter adp).onDiagnostic w1raw { code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := 0 }
            else w1raw
          let loc1 := rep.newLocus.getD ch.locus
          let isClosing := rep.shouldClose
          let w2 :=
            if isClosing then
              (traceAdapter adp).closeChannel w1
                { channel := chHandle, direction := .inp, measureId := ch.measureId
                , conceptId := none, reason := .byWorld, params := [], locus := loc1
                , sourceTag := cur.run.sourceTag }
            else w1
          let r' : RunState nM nC nCV Locus :=
            { cur.run with inChannels := cur.run.inChannels.map (fun c =>
                if c.channelId = cid then
                  { c with locus := loc1, closed := isClosing, woken := false }
                else c) }
          { world := w2, run := r'
          , inv := ⟨cur.inv.1, cur.inv.2.1, cur.inv.2.2.1,
                    channelIdInv_of_same_ids cur.run r' rfl
                      (by dsimp only [r']; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl)
                      rfl rfl cur.inv.2.2.2⟩ }) cur
      r1.run.ledger = cur.run.ledger ∧
      r1.run.nodeAcc = cur.run.nodeAcc ∧
      r1.run.intBufs = cur.run.intBufs ∧
      r1.run.outChannels = cur.run.outChannels ∧
      r1.run.pendingTokens = cur.run.pendingTokens ∧
      r1.run.unhandledChs = cur.run.unhandledChs ∧
      ∃ suf, r1.world.2 = cur.world.2 ++ suf ∧
        ∀ ev ∈ suf,
          (match ev with
           | .stepCh info => info.direction = .inp ∧ info.conceptId = none ∧ info.dTau = 0 ∧ info.budget = .finite 0
           | .diag d => d.code = .suppliedClamped ∧ d.clamped = 0
           | .closeCh info => info.direction = .inp ∧ info.conceptId = none ∧ info.reason = .byWorld
           | _ => False) := by
    intro l
    induction l with
    | nil => intro cur; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, [], by simp, fun _ h => by cases h⟩
    | cons cid l ih =>
      intro cur
      simp only [List.foldl_cons]
      cases hfind : cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
      | none => exact ih cur
      | some ch =>
        let stepInfo : ChannelStepInfo nM nC Locus :=
          { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := 0, budget := .finite 0
          , locus := ch.locus, sourceTag := cur.run.sourceTag }
        have hStep :
            let (w1raw, rep) := (traceAdapter adp).stepChannel cur.world stepInfo
            let w1 :=
              if rep.amount ≠ 0 then (traceAdapter adp).onDiagnostic w1raw
                { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := rep.amount, clamped := 0 }
              else w1raw
            let w2 :=
              if rep.shouldClose then (traceAdapter adp).closeChannel w1
                { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
                , conceptId := none, reason := .byWorld, params := [], locus := rep.newLocus.getD ch.locus
                , sourceTag := cur.run.sourceTag }
              else w1
            ∃ s1, w2.2 = cur.world.2 ++ s1 ∧
              ∀ ev ∈ s1,
                (match ev with
                 | .stepCh info => info.direction = .inp ∧ info.conceptId = none ∧ info.dTau = 0 ∧ info.budget = .finite 0
                 | .diag d => d.code = .suppliedClamped ∧ d.clamped = 0
                 | .closeCh info => info.direction = .inp ∧ info.conceptId = none ∧ info.reason = .byWorld
                 | _ => False) := by
          dsimp only
          cases hcurW : cur.world with
          | mk w0 tr0 =>
            have hst : (traceAdapter adp).stepChannel (w0, tr0) stepInfo =
                (((adp.stepChannel w0 stepInfo).1, tr0 ++ [.stepCh stepInfo]), (adp.stepChannel w0 stepInfo).2) := rfl
            cases hadp : adp.stepChannel w0 stepInfo with
            | mk wRaw rep =>
              rw [hadp] at hst; dsimp only at hst
              change ∃ s1, (if ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).2.shouldClose then
                  (traceAdapter adp).closeChannel (if ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).2.amount ≠ 0 then
                    (traceAdapter adp).onDiagnostic ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).1
                      { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).2.amount, clamped := 0 }
                    else ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).1)
                    { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
                    , conceptId := none, reason := .byWorld, params := [], locus := ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).2.newLocus.getD ch.locus
                    , sourceTag := cur.run.sourceTag }
                else if ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).2.amount ≠ 0 then
                    (traceAdapter adp).onDiagnostic ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).1
                      { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).2.amount, clamped := 0 }
                  else ((traceAdapter adp).stepChannel (w0, tr0) stepInfo).1).2 = tr0 ++ s1 ∧ _
              rw [hst]; dsimp only
              by_cases ha : rep.amount = 0 <;> cases hcl : rep.shouldClose <;>
                simp only [ha, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, traceAdapter_diag, traceAdapter_close, List.append_assoc]
              · exact ⟨[.stepCh stepInfo], by simp, fun ev hev => by
                         rw [List.mem_singleton] at hev; rw [hev]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
              · exact ⟨[.stepCh stepInfo,
                        .closeCh { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
                                 , conceptId := none, reason := .byWorld, params := [], locus := rep.newLocus.getD ch.locus
                                 , sourceTag := cur.run.sourceTag }],
                       by simp, fun ev hev => by
                         simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                         rcases hev with rfl | rfl
                         · exact ⟨rfl, rfl, rfl, rfl⟩
                         · exact ⟨rfl, rfl, rfl⟩⟩
              · exact ⟨[.stepCh stepInfo, .diag { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := rep.amount, clamped := 0 }],
                       by simp, fun ev hev => by
                         simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                         rcases hev with rfl | rfl
                         · exact ⟨rfl, rfl, rfl, rfl⟩
                         · exact ⟨rfl, rfl⟩⟩
              · exact ⟨[.stepCh stepInfo,
                        .diag { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := rep.amount, clamped := 0 },
                        .closeCh { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
                                 , conceptId := none, reason := .byWorld, params := [], locus := rep.newLocus.getD ch.locus
                                 , sourceTag := cur.run.sourceTag }],
                       by simp, fun ev hev => by
                         simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                         rcases hev with rfl | rfl | rfl
                         · exact ⟨rfl, rfl, rfl, rfl⟩
                         · exact ⟨rfl, rfl⟩
                         · exact ⟨rfl, rfl, rfl⟩⟩
        rcases hStep with ⟨s1, hs1_eq, hs1_ok⟩
        let pStep := (traceAdapter adp).stepChannel cur.world stepInfo
        let w1 := if pStep.2.amount ≠ 0 then (traceAdapter adp).onDiagnostic pStep.1
            { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := pStep.2.amount, clamped := 0 }
          else pStep.1
        let loc1 := pStep.2.newLocus.getD ch.locus
        let w2 := if pStep.2.shouldClose then (traceAdapter adp).closeChannel w1
            { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, reason := .byWorld, params := [], locus := loc1
            , sourceTag := cur.run.sourceTag }
          else w1
        let r' : RunState nM nC nCV Locus :=
          { cur.run with inChannels := cur.run.inChannels.map (fun c =>
              if c.channelId = cid then { c with locus := loc1, closed := pStep.2.shouldClose, woken := false } else c) }
        let curNext : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus :=
          { world := w2, run := r'
          , inv := ⟨cur.inv.1, cur.inv.2.1, cur.inv.2.2.1,
                    channelIdInv_of_same_ids cur.run r' rfl
                      (by dsimp only [r']; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl)
                      rfl rfl cur.inv.2.2.2⟩ }
        have hrest := ih curNext
        rcases hrest with ⟨hl, ha, hi, ho, hp, hu, s2, hs2_eq, hs2_ok⟩
        refine ⟨hl, ha, hi, ho, hp, hu, s1 ++ s2, by rw [hs2_eq]; exact (congrArg (· ++ s2) hs1_eq).trans (List.append_assoc _ _ _), fun ev hev => ?_⟩
        rw [List.mem_append] at hev
        cases hev with
        | inl h1 => exact hs1_ok ev h1
        | inr h2 => exact hs2_ok ev h2
  exact hfold ids vr

/-! ## 7. `resolvePoolLocus` Exact `mergeLoci` Call Count (`0` vs `1`) -/

/-- `addToIntBuf` accepts an unused adapter and appends raw weighted loci without
callbacks. A pipe with zero discharge makes no merge callback. For a positive
discharge (`dq > 0`), `stepOneIntBufList` uses the same rule as `resolvePoolLocus`.
Zero or one positive entry needs no callback. Two or more trigger exactly one
`mergeLoci` call with the complete list of positive weighted entries. -/
@[ogmr_prop adapter_locus 30 "Exact N-ary mergeLoci Invocation Count (0 vs 1)"]
theorem engine_resolvePoolLocus_exact_trace {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (fb : Locus) (ex : Option (Locus × Rat)) (inc : List (Locus × Rat)) :
    let base : List (Locus × Rat) := match ex with
      | some (eloc, ew) => if decide (ew > 0) then [(eloc, ew)] else []
      | none => []
    let pts := base ++ inc.filter (fun p => decide (p.2 > 0))
    let res := resolvePoolLocus (traceAdapter adp) (w, tr) fb ex inc
    (pts = [] → res = ((w, tr), fb)) ∧
    (∀ loc wt, pts = [(loc, wt)] → res = ((w, tr), loc)) ∧
    (∀ p1 p2 rest, pts = p1 :: p2 :: rest →
      res = (((adp.mergeLoci w (p1 :: p2 :: rest)).1, tr ++ [.mergeLoci (p1 :: p2 :: rest)]),
             (adp.mergeLoci w (p1 :: p2 :: rest)).2)) ∧
    (∀ (edgeId : Nat) (m0 : Fin nM) (share : Rat) (loc : Locus) (remDt span : Rat)
       (bufs bufs' : List (IntBuf nM nCV Locus)) (w' : W × List (CallbackEvent nM nC Locus)),
      addToIntBuf (traceAdapter adp) (w, tr) edgeId m0 share loc remDt span bufs = some (w', bufs') →
      w' = (w, tr)) ∧
    (∀ (b : IntBuf nM nCV Locus) (bs : List (IntBuf nM nCV Locus)),
      let dq := b.q * pipeVolume (pipeSchedule b)
      dq ≠ 0 →
      let rawPool := if b.pendingLoci.isEmpty then [(b.locus, b.q)] else b.pendingLoci
      let posPool := rawPool.filter (fun p => decide (p.2 > 0))
      (posPool = [] → (stepOneIntBufList (traceAdapter adp) (w, tr) b.edgeId (b :: bs)).1 = (w, tr)) ∧
      (∀ loc wt, posPool = [(loc, wt)] → (stepOneIntBufList (traceAdapter adp) (w, tr) b.edgeId (b :: bs)).1 = (w, tr)) ∧
      (∀ p1 p2 rest, posPool = p1 :: p2 :: rest →
        (stepOneIntBufList (traceAdapter adp) (w, tr) b.edgeId (b :: bs)).1.2 =
          tr ++ [.mergeLoci (p1 :: p2 :: rest)])) := by
  dsimp only [resolvePoolLocus]
  generalize (match ex with | some (eloc, ew) => if decide (ew > 0) then [(eloc, ew)] else [] | none => []) ++ inc.filter (fun p => decide (p.2 > 0)) = pts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h]
  · intro loc wt h; rw [h]
  · intro p1 p2 rest h; rw [h]; rfl
  · intro edgeId m0 share loc remDt span bufs
    induction bufs with
    | nil => intro _ _ h; cases h
    | cons ib ibs ih =>
      intro bufs' w' h
      unfold addToIntBuf at h
      split at h
      · injection h with hpair
        exact (Prod.mk.inj hpair).1.symm
      · cases hgo : addToIntBuf (traceAdapter adp) (w, tr) edgeId m0 share loc remDt span ibs with
        | none => rw [hgo] at h; cases h
        | some p =>
          rw [hgo] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          exact ih p.2 p.1 hgo
  · intro b bs hdq
    refine ⟨?_, ?_, ?_⟩
    · intro hpool
      unfold stepOneIntBufList
      simp only [↓reduceIte, hdq, resolvePoolLocus, hpool]
      rfl
    · intro loc wt hpool
      unfold stepOneIntBufList
      simp only [↓reduceIte, hdq, resolvePoolLocus, hpool]
      rfl
    · intro p1 p2 rest hpool
      unfold stepOneIntBufList
      simp only [↓reduceIte, hdq, resolvePoolLocus, hpool]
      rfl

end OGMR
