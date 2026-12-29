import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems
import OGMR.Spec.Attr

/-!
  # OGMR.Runtime.Engine.TraceTheorems — Observable `TraceAdapter` & Callback Trace Proofs (v1.0.0)

  Wraps any `Adapter nM nC W Locus` into an observable `traceAdapter` recording every
  `inChannelOpen`, `inChannelStep`, `inChannelClose`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`, `mergeLoci`,
  `onDiagnostic`, and `cancelResidual` invocation in execution order, and proves universal example-independent
  callback-delivery theorems:
  1. Cancellation close- and residual-drain trace (one `inChannelClose(.cancelled)` per open `IN`
     channel and one `outChannelClose(.cancelled)` per open `OUT(concept)` channel with live
     `(inLocus, outLocus)` fibers, internal retirement of `OUT(NONE)` streams without
     `outChannelClose`, followed by deterministic 4-pass `cancelResidual` drain across
     `outChannels`, `nodeAcc`, `intBufs`, and `pendingTokens`, transferring exact `physicalHeld`
     into `ledger[m].cancelled` and zeroing all physical stores);
  2. Auto-`IN` first-tick canonical open trace (`inChannelOpen`, `BANDWIDTH_CLAMPED` on negative finite
     bandwidth, `inChannelClose(.byWorld)` on `shouldClose`, `inLocus`/`outLocus` fiber isolation, zero
     reopen on subsequent ticks) and Stage-1 `stepInChOne` trace (at any `dt ≥ 0`, bandwidth-sliced
     `budget`, `SUPPLIED_CLAMPED` iff `rep.supply` falls outside `[0, budget]`, `inChannelClose(.byWorld)`
     iff `rep.shouldClose`);
  3. Stage-2 bandwidth-sliced Control-Volume `vrSettleOutChAt` settlement trace (`[stepEv] ++
     sDiag ++ sUnh ++ closeEvs`, where `stepEv` is `outChannelPulse` for instantaneous pulse channels
     and `outChannelStream` otherwise, `outChannelPulse` always closes `DEPLETED` and `outChannelStream` closes
     `BY_WORLD` iff `shouldClose`, with zero nested concept steps, preserved `inLocus`, updated
     `outLocus`, and clamped `absorbed` accounting);
  4. Unrefusable `OUT(NONE)` delivery trace across `emitUnhandled` (single `outChannelPulse` with
     `conceptId = none` for discrete spills, zero `outChannelOpen`/`outChannelClose` for continuous stream
     registration, `mergeLoci` on coalescing) and `vrFlushPersistentUnhandled` (one `outChannelStream`
     with `conceptId = none` per open active persistent stream, arbitrary `OutStepReply` ignored,
     zero `outChannelOpen`/`outChannelClose`), plus conversion, router, and blocked-OUT terminal traces;
  5. `resolvePoolLocus` `mergeLoci` call count (`0` for `≤ 1` positive locus, `1` for `≥ 2`).
-/

namespace OGMR
open scoped FieldOps

/-! ## 1. Observable Callback Event Trace Wrapper -/

/-- Structured record of a single Core → Adapter callback invocation. -/
inductive CallbackEvent (nM nC : Nat) (Locus : Type) where
  | inChannelOpen     (info : InChannelOpenInfo nM Locus)
  | inChannelStep     (info : InChannelStepInfo nM Locus)
  | inChannelClose    (info : InChannelCloseInfo nM Locus)
  | outChannelOpen    (info : OutChannelOpenInfo nM nC Locus)
  | outChannelPulse  (info : OutChannelPulseInfo nM nC Locus)
  | outChannelStream (info : OutChannelStreamInfo nM nC Locus)
  | outChannelClose   (info : OutChannelCloseInfo nM nC Locus)
  | mergeLoci       (inputs : List (Locus × Rat))
  | diag            (d : Diagnostic)
  | cancelResidual  (info : CancelResidualInfo nM Locus)
  deriving Repr

def CallbackEvent.isOpen {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .inChannelOpen _  => true
  | .outChannelOpen _ => true
  | _ => false

def CallbackEvent.isStep {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .inChannelStep _     => true
  | .outChannelPulse _  => true
  | .outChannelStream _ => true
  | _ => false

def CallbackEvent.isClose {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .inChannelClose _  => true
  | .outChannelClose _ => true
  | _ => false

def CallbackEvent.isMergeLoci {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .mergeLoci _ => true
  | _ => false

def CallbackEvent.isDiagnostic {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .diag _ => true
  | _ => false

def CallbackEvent.isCancelResidual {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .cancelResidual _ => true
  | _ => false

def CallbackEvent.isConceptStep {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .outChannelPulse info  => info.conceptId.isSome
  | .outChannelStream info => info.conceptId.isSome
  | _ => false

def CallbackEvent.isUnhEvent {nM nC : Nat} {Locus : Type} : CallbackEvent nM nC Locus → Bool
  | .outChannelPulse info  => info.conceptId.isNone
  | .outChannelStream info => info.conceptId.isNone
  | .mergeLoci _     => true
  | _                => false

/-- Observable tracing adapter: delegates every callback identically to `adp` on `st.1`
    while appending the corresponding `CallbackEvent` to `st.2`. -/
def traceAdapter {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) :
    Adapter nM nC (W × List (CallbackEvent nM nC Locus)) Locus where
  inChannelOpen st info :=
    let (w', rep) := adp.inChannelOpen st.1 info
    ((w', st.2 ++ [.inChannelOpen info]), rep)
  inChannelStep st info :=
    let (w', rep) := adp.inChannelStep st.1 info
    ((w', st.2 ++ [.inChannelStep info]), rep)
  inChannelClose st info :=
    let w' := adp.inChannelClose st.1 info
    (w', st.2 ++ [.inChannelClose info])
  outChannelOpen st info :=
    let (w', rep) := adp.outChannelOpen st.1 info
    ((w', st.2 ++ [.outChannelOpen info]), rep)
  outChannelPulse st info :=
    let (w', rep) := adp.outChannelPulse st.1 info
    ((w', st.2 ++ [.outChannelPulse info]), rep)
  outChannelStream st info :=
    let (w', rep) := adp.outChannelStream st.1 info
    ((w', st.2 ++ [.outChannelStream info]), rep)
  outChannelClose st info :=
    let w' := adp.outChannelClose st.1 info
    (w', st.2 ++ [.outChannelClose info])
  mergeLoci st xs :=
    let (w', loc) := adp.mergeLoci st.1 xs
    ((w', st.2 ++ [.mergeLoci xs]), loc)
  onDiagnostic st d :=
    let w' := adp.onDiagnostic st.1 d
    (w', st.2 ++ [.diag d])
  cancelResidual st info :=
    let w' := adp.cancelResidual st.1 info
    (w', st.2 ++ [.cancelResidual info])

/-- Equal Core IR gives identical run state and world for every adapter and schedule.
For `traceAdapter` the world includes the full ordered callback trace and every merge input. -/
theorem runSteps_of_lowerGraph_eq {nM nC nV : Nat} {clex : CompiledLexicon nM nC}
    {g₁ g₂ : FlowGraph nM nC nV} (h : lowerGraph clex g₁ = lowerGraph clex g₂)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (world : W) (loc : Locus) (tag runId : Nat) (schedule : List ((W → W) × Rat)) :
    let r₁ := runSteps clex g₁ adp cfg (createRun clex g₁ world loc tag runId) schedule
    let r₂ := runSteps clex g₂ adp cfg (createRun clex g₂ world loc tag runId) schedule
    (h ▸ r₁ : VerifiedRun (lowerGraph clex g₂) W Locus) = r₂ ∧ r₁.world = r₂.world := by
  unfold runSteps createRun
  generalize lowerGraph clex g₁ = a, lowerGraph clex g₂ = b at h ⊢
  cases h
  exact ⟨rfl, rfl⟩

private theorem traceAdapter_stepPulse {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus)
    (w : W) (tr : List (CallbackEvent nM nC Locus)) (info : OutChannelPulseInfo nM nC Locus) :
    (traceAdapter adp).outChannelPulse (w, tr) info =
      (((adp.outChannelPulse w info).1, tr ++ [.outChannelPulse info]), (adp.outChannelPulse w info).2) := rfl

/-! ## 2. Cancellation Close-Event Trace & Frozen Accounting -/

def cancelInCloseEvents {nM nC nCV : Nat} {Locus : Type} (sourceTag : Nat)
    (cs : List (InChState nM nCV Locus)) : List (CallbackEvent nM nC Locus) :=
  cs.filterMap (fun c =>
    if !c.closed then
      some (.inChannelClose { channelId := c.channelId, measureId := c.measureId
                            , reason := .cancelled
                            , inLocus := c.inLocus, outLocus := c.effOutLocus, sourceTag := sourceTag })
    else none)

def cancelOutCloseEvents {nM nC nCV : Nat} {Locus : Type} (sourceTag : Nat)
    (cs : List (OutChState nM nC nCV Locus)) : List (CallbackEvent nM nC Locus) :=
  cs.filterMap (fun c =>
    if !c.closed then
      some (.outChannelClose { channelId := c.channelId, measureId := c.measureId
                             , conceptId := c.conceptId, reason := .cancelled, params := c.params
                             , inLocus := c.inLocus, outLocus := c.effOutLocus, sourceTag := sourceTag })
    else none)

private theorem foldl_snoc_trace {α : Type} {nM nC : Nat} {W Locus : Type}
    (step : (W × List (CallbackEvent nM nC Locus)) × List α → α → (W × List (CallbackEvent nM nC Locus)) × List α)
    (evOf : α → Option (CallbackEvent nM nC Locus))
    (hstep : ∀ w tr acc x,
      match evOf x with
      | some ev => ∃ w' x', step ((w, tr), acc) x = ((w', tr ++ [ev]), acc ++ [x'])
      | none    => ∃ w' x', step ((w, tr), acc) x = ((w', tr), acc ++ [x']))
    (xs : List α) (w : W) (tr : List (CallbackEvent nM nC Locus)) (acc : List α) :
    (xs.foldl step ((w, tr), acc)).1.2 = tr ++ xs.filterMap evOf := by
  induction xs generalizing w tr acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.filterMap_cons]
    have h := hstep w tr acc x
    cases hev : evOf x with
    | none =>
      rw [hev] at h; rcases h with ⟨w', x', hst⟩
      rw [hst]; exact ih w' tr (acc ++ [x'])
    | some ev =>
      rw [hev] at h; rcases h with ⟨w', x', hst⟩
      rw [hst, ih]; simp [List.append_assoc]

private theorem foldl_cancelIn_trace {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (cs : List (InChState nM nCV Locus)) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (acc : List (InChState nM nCV Locus)) :
    (cs.foldl (cancelInStep (traceAdapter adp) sourceTag) ((w, tr), acc)).1.2 =
      tr ++ cancelInCloseEvents sourceTag cs :=
  foldl_snoc_trace _ _ (fun w tr acc c => by
    dsimp only [cancelInStep, traceAdapter]; cases hc : c.closed
    · simp only [Bool.not_false, ↓reduceIte]; exact ⟨_, _, rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩) cs w tr acc

private theorem foldl_cancelOut_trace {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (cs : List (OutChState nM nC nCV Locus)) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (acc : List (OutChState nM nC nCV Locus)) :
    let res := cs.foldl (cancelOutStep (traceAdapter adp) sourceTag) ((w, tr), acc)
    res.1.2 = tr ++ cancelOutCloseEvents sourceTag cs ∧
    res.2.map (·.q) = acc.map (·.q) ++ cs.map (·.q) := by
  refine ⟨foldl_snoc_trace _ _ (fun w tr acc c => by
    dsimp only [cancelOutStep, traceAdapter]; cases hc : c.closed
    · simp only [Bool.not_false, ↓reduceIte]; exact ⟨_, _, rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩) cs w tr acc, ?_⟩
  induction cs generalizing w tr acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, List.map_cons]
    have hstep : cancelOutStep (traceAdapter adp) sourceTag ((w, tr), acc) c =
        if !c.closed then
          ((traceAdapter adp).outChannelClose (w, tr)
            { channelId := c.channelId, measureId := c.measureId
            , conceptId := c.conceptId, reason := .cancelled, params := c.params
            , inLocus := c.inLocus, outLocus := c.effOutLocus, sourceTag := sourceTag },
           acc ++ [{ c with closed := true }])
        else ((w, tr), acc ++ [c]) := rfl
    rw [hstep]; cases hc : c.closed
    · simp only [Bool.not_false, ↓reduceIte]; rw [ih]; simp [List.append_assoc]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [ih]; simp [List.append_assoc]

private theorem foldl_cancelUnh_world {nM : Nat} {W Locus : Type}
    (cs : List (UnhandledChState nM Locus)) (w : W) (acc : List (UnhandledChState nM Locus)) :
    (cs.foldl (cancelUnhandledStep (nM := nM) (W := W) (Locus := Locus)) (w, acc)).1 = w := by
  induction cs generalizing acc with
  | nil => rfl
  | cons u cs ih =>
    rw [List.foldl_cons]
    dsimp only [cancelUnhandledStep]
    split <;> exact ih _

private theorem filterMap_all_close {α : Type} {nM nC : Nat} {Locus : Type}
    (xs : List α) (f : α → Option (CallbackEvent nM nC Locus))
    (h : ∀ x ev, f x = some ev → ev.isClose = true) :
    ∀ ev ∈ xs.filterMap f, ev.isClose = true ∧ ev.isOpen = false ∧ ev.isStep = false ∧ ev.isMergeLoci = false ∧ ev.isDiagnostic = false ∧ ev.isCancelResidual = false := by
  intro ev hev
  rw [List.mem_filterMap] at hev
  rcases hev with ⟨x, _, hfx⟩
  have hcl := h x ev hfx
  cases ev <;> simp [CallbackEvent.isClose, CallbackEvent.isOpen, CallbackEvent.isStep, CallbackEvent.isMergeLoci, CallbackEvent.isDiagnostic, CallbackEvent.isCancelResidual] at hcl ⊢

def cancelDrainEventsOf {α : Type} {nM nC : Nat} {Locus : Type} (sourceTag : Nat)
    (meas : α → Fin nM) (qty : α → Rat) (loc : α → Locus) (xs : List α) :
    List (CallbackEvent nM nC Locus) :=
  xs.filterMap (fun x =>
    if qty x > 0 then
      some (.cancelResidual { measureId := meas x, amount := qty x, locus := loc x, sourceTag := sourceTag })
    else none)

def cancelResidualEvents {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {Locus : Type}
    (r : RunState nM nC nCV Locus) : List (CallbackEvent nM nC Locus) :=
  cancelDrainEventsOf (nC := nC) r.sourceTag OutChState.measureId OutChState.q OutChState.effOutLocus r.outChannels ++
  cancelDrainEventsOf (nC := nC) r.sourceTag (fun v => (cg.nodes v).measure) r.nodeAcc (fun v => (r.nodeLocus v).getD r.initLocus) (List.finRange nCV) ++
  cancelDrainEventsOf (nC := nC) r.sourceTag IntBuf.measureId IntBuf.q IntBuf.locus r.intBufs ++
  cancelDrainEventsOf (nC := nC) r.sourceTag Token.measureId Token.amount Token.locus r.pendingTokens

/-- Sum of all `cancelResidual` callback amounts delivered for measure `m` across a callback trace. -/
def sumCancelResidualEvents {nM nC : Nat} {Locus : Type}
    (evs : List (CallbackEvent nM nC Locus)) (m : Fin nM) : Rat :=
  evs.foldl (fun acc ev =>
    match ev with
    | .cancelResidual info => if info.measureId = m then acc + info.amount else acc
    | _ => acc) 0

private theorem sumCancelResidualEvents_cons {nM nC : Nat} {Locus : Type}
    (ev : CallbackEvent nM nC Locus) (evs : List (CallbackEvent nM nC Locus)) (m : Fin nM) :
    sumCancelResidualEvents (ev :: evs) m =
      (match ev with
       | .cancelResidual info => if info.measureId = m then info.amount else 0
       | _ => 0) + sumCancelResidualEvents evs m := by
  have hshift : ∀ (l : List (CallbackEvent nM nC Locus)) (a : Rat),
      l.foldl (fun acc e => match e with
        | .cancelResidual info => if info.measureId = m then acc + info.amount else acc
        | _ => acc) a = a + sumCancelResidualEvents l m := by
    intro l; induction l with
    | nil => intro a; simp [sumCancelResidualEvents, Rat.add_zero]
    | cons x xs ih =>
      intro a; unfold sumCancelResidualEvents; simp only [List.foldl_cons]
      cases x with
      | cancelResidual info =>
        simp only
        split
        · rw [ih (a + info.amount), ih (0 + info.amount), Rat.zero_add, Rat.add_assoc]
        · rw [ih a, ih 0, Rat.zero_add]
      | _ =>
        simp only
        rw [ih a, ih 0, Rat.zero_add]
  unfold sumCancelResidualEvents
  simp only [List.foldl_cons]
  cases ev with
  | cancelResidual info =>
    simp only
    split
    · rw [Rat.zero_add, hshift]; rfl
    · rw [Rat.zero_add]
  | _ =>
    simp only [Rat.zero_add]

private theorem sumCancelResidualEvents_append {nM nC : Nat} {Locus : Type}
    (evs1 evs2 : List (CallbackEvent nM nC Locus)) (m : Fin nM) :
    sumCancelResidualEvents (evs1 ++ evs2) m =
      sumCancelResidualEvents evs1 m + sumCancelResidualEvents evs2 m := by
  induction evs1 with
  | nil => simp [sumCancelResidualEvents, Rat.zero_add]
  | cons ev rest ih =>
    simp only [List.cons_append, sumCancelResidualEvents_cons, ih, Rat.add_assoc]

private theorem sumCancelResidualEvents_drainOf {α : Type} {nM nC : Nat} {Locus : Type}
    (sourceTag : Nat) (meas : α → Fin nM) (qty : α → Rat) (loc : α → Locus)
    (xs : List α) (hxs : ∀ x ∈ xs, (0 : Rat) ≤ qty x) (m : Fin nM) :
    sumCancelResidualEvents (cancelDrainEventsOf (nC := nC) sourceTag meas qty loc xs) m =
      sumByMeasure meas qty xs m := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [sumByMeasure_cons]
    unfold cancelDrainEventsOf
    rw [List.filterMap_cons]
    have hx0 : (0 : Rat) ≤ qty x := hxs x (List.Mem.head _)
    have hrest : ∀ y ∈ rest, (0 : Rat) ≤ qty y := fun y hy => hxs y (List.Mem.tail _ hy)
    by_cases hgt : qty x > 0
    · simp only [hgt, ↓reduceIte, sumCancelResidualEvents_cons]
      rw [show List.filterMap _ rest = cancelDrainEventsOf (nC := nC) sourceTag meas qty loc rest from rfl, ih hrest]
    · have hzero : qty x = 0 := Rat.le_antisymm (Rat.not_lt.mp hgt) hx0
      simp only [hgt, ↓reduceIte]
      rw [show List.filterMap _ rest = cancelDrainEventsOf (nC := nC) sourceTag meas qty loc rest from rfl, ih hrest, hzero]
      split <;> simp [Rat.zero_add]

private theorem foldl_cancelDrain_trace {α : Type} {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (meas : α → Fin nM) (qty : α → Rat) (loc : α → Locus)
    (xs : List α) (w : W) (tr : List (CallbackEvent nM nC Locus)) (L : Fin nM → MeasureLedger Rat) :
    (xs.foldl (fun acc x => cancelDrainItem (traceAdapter adp) sourceTag (meas x) (qty x) (loc x) acc) ((w, tr), L)).1.2 =
      tr ++ cancelDrainEventsOf (nC := nC) sourceTag meas qty loc xs := by
  induction xs generalizing w tr L with
  | nil => simp [cancelDrainEventsOf]
  | cons x rest ih =>
    unfold cancelDrainEventsOf
    rw [List.foldl_cons, List.filterMap_cons]
    by_cases hgt : qty x > 0
    · have hst : cancelDrainItem (traceAdapter adp) sourceTag (meas x) (qty x) (loc x) ((w, tr), L) =
          ((adp.cancelResidual w { measureId := meas x, amount := qty x, locus := loc x, sourceTag := sourceTag },
            tr ++ [.cancelResidual { measureId := meas x, amount := qty x, locus := loc x, sourceTag := sourceTag }]),
           ledgerCancel L (meas x) (qty x)) := by
        unfold cancelDrainItem traceAdapter; simp only [hgt, ↓reduceIte]
      rw [hst, ih]
      simp [hgt, cancelDrainEventsOf, List.append_assoc]
    · have hst : cancelDrainItem (traceAdapter adp) sourceTag (meas x) (qty x) (loc x) ((w, tr), L) = ((w, tr), L) := by
        unfold cancelDrainItem; simp only [hgt, ↓reduceIte]
      rw [hst, ih]
      simp [hgt, cancelDrainEventsOf]

private theorem filterMap_all_cancelResidual {α : Type} {nM nC : Nat} {Locus : Type}
    (xs : List α) (f : α → Option (CallbackEvent nM nC Locus))
    (h : ∀ x ev, f x = some ev → ev.isCancelResidual = true) :
    ∀ ev ∈ xs.filterMap f, ev.isCancelResidual = true ∧ ev.isOpen = false ∧ ev.isStep = false ∧ ev.isClose = false ∧ ev.isMergeLoci = false ∧ ev.isDiagnostic = false := by
  intro ev hev
  rw [List.mem_filterMap] at hev
  rcases hev with ⟨x, _, hfx⟩
  have hcr := h x ev hfx
  cases ev <;> simp [CallbackEvent.isCancelResidual, CallbackEvent.isOpen, CallbackEvent.isStep, CallbackEvent.isClose, CallbackEvent.isMergeLoci, CallbackEvent.isDiagnostic] at hcr ⊢

/-- Cancelling an active Execution transitions it to `CANCELLED` and closes every open `IN`,
`OUT(concept)`, and `OUT(NONE)` channel. Each previously open `IN` channel receives one
`inChannelClose(CANCELLED)` callback and each previously open `OUT(concept)` channel receives one
`outChannelClose(CANCELLED)` callback carrying its live `inLocus`, `outLocus`, and clamped concept
parameters, while persistent continuous `OUT(NONE)` sinks retire internally without calling
`outChannelClose`. Immediately afterward, the runtime drains all positive held measure in canonical
deterministic four-pass order (output channel buffers, node accumulators, finite-bandwidth internal
pipes, and pending tokens), emitting one logical `cancelResidual` event per positive residual slot
with its `(measureId, amount, locus, sourceTag)` payload, transferring the drained total into each
measure's `cancelled` ledger column, and zeroing every physical store (`held = 0`). No open, step,
`mergeLoci`, or `diagnostic` callbacks are emitted, and for every measure $m$ the sum of exact
residual drain amounts equals the pre-cancellation `held` total. -/
@[ogmr_unit runtimeLifecycle 40 lifecycle_cancel_wake "Cancellation, Control-Volume Hold, and Closure Unsealing"]
theorem engine_cancelRun_exact_trace {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
    (hact : vr.run.status = .active) :
    let res := cancelRunCore cg (traceAdapter adp) vr
    let expectedCloses :=
      cancelInCloseEvents (nC := nC) vr.run.sourceTag vr.run.inChannels ++
      cancelOutCloseEvents vr.run.sourceTag vr.run.outChannels
    let expectedResiduals := cancelResidualEvents cg vr.run
    res.run.status = .cancelled ∧
    AllBoundaryClosed res.run ∧
    res.world.2 = vr.world.2 ++ expectedCloses ++ expectedResiduals ∧
    (∀ ev ∈ expectedCloses, ev.isClose = true ∧ ev.isOpen = false ∧ ev.isStep = false ∧ ev.isMergeLoci = false ∧ ev.isDiagnostic = false ∧ ev.isCancelResidual = false) ∧
    (∀ ev ∈ expectedResiduals, ev.isCancelResidual = true ∧ ev.isOpen = false ∧ ev.isStep = false ∧ ev.isClose = false ∧ ev.isMergeLoci = false ∧ ev.isDiagnostic = false) ∧
    (∀ m : Fin nM, physicalHeld cg res.run m = 0) ∧
    (∀ m : Fin nM, res.run.ledger m =
      { vr.run.ledger m with cancelled := (vr.run.ledger m).cancelled + physicalHeld cg vr.run m }) ∧
    (∀ m : Fin nM, sumCancelResidualEvents expectedResiduals m = physicalHeld cg vr.run m) := by
  have hall := engine_cancelRun_all_closed cg (traceAdapter adp) vr hact
  have hne : ¬ (vr.run.status ≠ .active) := fun h => h hact
  dsimp only
  have htrace :
      (cancelRunCore cg (traceAdapter adp) vr).world.2 =
        vr.world.2 ++
        (cancelInCloseEvents (nC := nC) vr.run.sourceTag vr.run.inChannels ++
         cancelOutCloseEvents vr.run.sourceTag vr.run.outChannels) ++
        cancelResidualEvents cg vr.run := by
    unfold cancelRunCore
    simp only [hne, ↓reduceIte]
    have h1 := foldl_cancelIn_trace adp vr.run.sourceTag vr.run.inChannels vr.world.1 vr.world.2 []
    cases hr1 : vr.run.inChannels.foldl (cancelInStep (traceAdapter adp) vr.run.sourceTag) (vr.world, []) with
    | mk st1 chs1 =>
      cases st1 with
      | mk w1 tr1 =>
        rw [hr1] at h1; dsimp only at h1
        have h2 := foldl_cancelOut_trace adp vr.run.sourceTag vr.run.outChannels w1 tr1 []
        cases hr2 : vr.run.outChannels.foldl (cancelOutStep (traceAdapter adp) vr.run.sourceTag) ((w1, tr1), []) with
        | mk st2 chs2 =>
          cases st2 with
          | mk w2 tr2 =>
            rw [hr2] at h2; dsimp only at h2
            have h3 := foldl_cancelUnh_world (nM := nM) (W := W × List (CallbackEvent nM nC Locus)) (Locus := Locus)
              vr.run.unhandledChs (w2, tr2) []
            dsimp only
            rw [h3]
            have hA := foldl_cancelDrain_trace adp vr.run.sourceTag OutChState.measureId OutChState.q OutChState.effOutLocus
              vr.run.outChannels w2 tr2 vr.run.ledger
            cases hwA : vr.run.outChannels.foldl (cancelDrainOutStep (traceAdapter adp) vr.run.sourceTag) ((w2, tr2), vr.run.ledger) with
            | mk stA LA =>
              cases stA with
              | mk wA trA =>
                rw [show vr.run.outChannels.foldl (fun acc x => cancelDrainItem (traceAdapter adp) vr.run.sourceTag x.measureId x.q x.effOutLocus acc) ((w2, tr2), vr.run.ledger) = ((wA, trA), LA) from hwA] at hA
                dsimp only at hA
                have hB := foldl_cancelDrain_trace adp vr.run.sourceTag
                  (fun v => (cg.nodes v).measure) vr.run.nodeAcc (fun v => (vr.run.nodeLocus v).getD vr.run.initLocus)
                  (List.finRange nCV) wA trA LA
                cases hwB : (List.finRange nCV).foldl (cancelDrainNodeStep cg (traceAdapter adp) vr.run.sourceTag vr.run.initLocus vr.run.nodeAcc vr.run.nodeLocus) ((wA, trA), LA) with
                | mk stB LB =>
                  cases stB with
                  | mk wB trB =>
                    rw [show (List.finRange nCV).foldl (fun acc v => cancelDrainItem (traceAdapter adp) vr.run.sourceTag (cg.nodes v).measure (vr.run.nodeAcc v) ((vr.run.nodeLocus v).getD vr.run.initLocus) acc) ((wA, trA), LA) = ((wB, trB), LB) from hwB] at hB
                    dsimp only at hB
                    have hC := foldl_cancelDrain_trace adp vr.run.sourceTag IntBuf.measureId IntBuf.q IntBuf.locus
                      vr.run.intBufs wB trB LB
                    cases hwC : vr.run.intBufs.foldl (cancelDrainIntBufStep (traceAdapter adp) vr.run.sourceTag) ((wB, trB), LB) with
                    | mk stC LC =>
                      cases stC with
                      | mk wC trC =>
                        rw [show vr.run.intBufs.foldl (fun acc b => cancelDrainItem (traceAdapter adp) vr.run.sourceTag b.measureId b.q b.locus acc) ((wB, trB), LB) = ((wC, trC), LC) from hwC] at hC
                        dsimp only at hC
                        have hD := foldl_cancelDrain_trace adp vr.run.sourceTag Token.measureId Token.amount Token.locus
                          vr.run.pendingTokens wC trC LC
                        change (vr.run.pendingTokens.foldl (fun acc t => cancelDrainItem (traceAdapter adp) vr.run.sourceTag t.measureId t.amount t.locus acc) ((wC, trC), LC)).1.2 = _
                        rw [hD, hC, hB, hA, h2.1, h1]
                        unfold cancelResidualEvents
                        simp [List.append_assoc]
  have hevClose : ∀ ev ∈ (cancelInCloseEvents (nC := nC) vr.run.sourceTag vr.run.inChannels ++
                          cancelOutCloseEvents vr.run.sourceTag vr.run.outChannels),
      ev.isClose = true ∧ ev.isOpen = false ∧ ev.isStep = false ∧ ev.isMergeLoci = false ∧ ev.isDiagnostic = false ∧ ev.isCancelResidual = false := by
    intro ev hev
    simp only [List.mem_append] at hev
    rcases hev with h1 | h2
    · exact filterMap_all_close _ _ (fun _ _ h => by split at h <;> cases h; rfl) ev h1
    · exact filterMap_all_close _ _ (fun _ _ h => by split at h <;> cases h; rfl) ev h2
  have hevRes : ∀ ev ∈ cancelResidualEvents cg vr.run,
      ev.isCancelResidual = true ∧ ev.isOpen = false ∧ ev.isStep = false ∧ ev.isClose = false ∧ ev.isMergeLoci = false ∧ ev.isDiagnostic = false := by
    intro ev hev
    unfold cancelResidualEvents at hev
    simp only [List.mem_append] at hev
    rcases hev with ((h1 | h2) | h3) | h4
    · exact filterMap_all_cancelResidual _ _ (fun _ _ h => by split at h <;> cases h; rfl) ev h1
    · exact filterMap_all_cancelResidual _ _ (fun _ _ h => by split at h <;> cases h; rfl) ev h2
    · exact filterMap_all_cancelResidual _ _ (fun _ _ h => by split at h <;> cases h; rfl) ev h3
    · exact filterMap_all_cancelResidual _ _ (fun _ _ h => by split at h <;> cases h; rfl) ev h4
  have hsumRes : ∀ m : Fin nM, sumCancelResidualEvents (cancelResidualEvents cg vr.run) m = physicalHeld cg vr.run m := by
    intro m
    unfold cancelResidualEvents physicalHeld
    rw [sumCancelResidualEvents_append, sumCancelResidualEvents_append, sumCancelResidualEvents_append,
        sumCancelResidualEvents_drainOf _ _ _ _ _ vr.inv.2.1.2.2.1 m,
        sumCancelResidualEvents_drainOf _ _ _ _ _ (fun v _ => (vr.inv.2.1.1 v).1) m,
        sumCancelResidualEvents_drainOf _ _ _ _ _ vr.inv.2.1.2.1 m,
        sumCancelResidualEvents_drainOf _ _ _ _ _ vr.inv.2.1.2.2.2.1 m]
    change sumOutBufs vr.run.outChannels m + sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m + sumTokens vr.run.pendingTokens m =
           sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m + sumOutBufs vr.run.outChannels m + sumTokens vr.run.pendingTokens m
    congr 1
    have hrearr : ∀ (O N I : Rat), (O + N) + I = (N + I) + O := by
      intro O N I
      rw [Rat.add_comm O N, Rat.add_assoc N O I, Rat.add_comm O I, ← Rat.add_assoc N I O]
    exact hrearr _ _ _
  exact ⟨hall.1, hall.2, htrace, hevClose, hevRes,
         cancelRunCore_physicalHeld_zero cg (traceAdapter adp) vr hact,
         cancelRunCore_ledger_eq cg (traceAdapter adp) vr hact,
         hsumRes⟩

/-! ## 3. Auto-`IN` First-Tick Open Trace, Zero Reopen & Stage-1 `IN` Step Trace -/

/-- After initialization on the first tick, automatic-entry opening in Stage 0 is a no-op (emitting
no additional `inChannelOpen` callbacks and leaving state unchanged); existing open `IN` channels
continue to participate via `inChannelStep` on every tick. -/
@[ogmr_prop lifecycle_ledger 50 "Idempotent First-Tick Auto-IN Opening"]
theorem engine_autoIn_reopen_zero_callbacks {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
    (hopened : vr.run.inEntriesOpened = true) :
    vrEnsureInEntriesOpened (traceAdapter adp) vr = vr ∧
    (vrEnsureInEntriesOpened (traceAdapter adp) vr).world.2 = vr.world.2 := by
  unfold vrEnsureInEntriesOpened
  simp [hopened]

/-- Opening each automatic `IN` entry emits one `inChannelOpen` callback carrying its 0-based
canonical `entryIndex`, total `entryCount`, derived read-only `topologyBandwidth`, and initial
`inLocus`. If the reply specifies a negative finite bandwidth, the runtime emits
`BANDWIDTH_CLAMPED` via `diagnostic` (with `sourceTag`) and clamps the effective bandwidth to $0$.
If immediate closure is requested, it emits `inChannelClose(BY_WORLD)` with the resolved output
fiber and marks the channel closed. The created channel keeps its `inLocus` fixed at the initial
locus, stores the clamped effective bandwidth, initializes its output fiber to `newOutLocus`
(defaulting to `inLocus`), and increments the Execution's `ChannelId` counter by $1$. -/
@[ogmr_prop lifecycle_ledger 60 "Auto-IN Open Trace and Locus Isolation"]
theorem engine_openAutoInStep_exact_trace {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (srcTag : Nat) (initLoc : Locus) (entryCount : Nat)
    (w : W) (tr : List (CallbackEvent nM nC Locus))
    (chs : List (InChState nM nCV Locus)) (cid : ChannelId) (p : InEntryDef nM nCV) :
    let openInfo : InChannelOpenInfo nM Locus :=
      { channelId := cid, measureId := p.measure
      , entryIndex := chs.length, entryCount := entryCount
      , topologyBandwidth := p.topoB, inLocus := initLoc, sourceTag := srcTag }
    let rep := (adp.inChannelOpen w openInfo).2
    let emitLoc := rep.newOutLocus.getD initLoc
    let diagEvs : List (CallbackEvent nM nC Locus) :=
      match rep.bandwidth with
      | .infinite => []
      | .finite b =>
        if b < 0 then
          [.diag { code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag }]
        else []
    let closeEvs : List (CallbackEvent nM nC Locus) :=
      if rep.shouldClose then
        [.inChannelClose { channelId := cid, measureId := p.measure, reason := .byWorld
                         , inLocus := initLoc, outLocus := emitLoc, sourceTag := srcTag }]
      else []
    let res := openAutoInStep (traceAdapter adp) srcTag initLoc entryCount ((w, tr), chs, cid) p
    res.1.2 = tr ++ ([.inChannelOpen openInfo] ++ diagEvs ++ closeEvs) ∧
    (∃ ch, res.2.1 = chs ++ [ch] ∧
      ch.channelId = cid ∧ ch.targetNode = p.targetNode ∧ ch.measureId = p.measure ∧
      ch.topoB = p.topoB ∧ ch.bandwidth = clampBandwidth rep.bandwidth ∧
      ch.inLocus = initLoc ∧
      ch.effOutLocus = emitLoc ∧
      ch.hasCustomOutLocus = rep.newOutLocus.isSome ∧
      ch.closed = rep.shouldClose) ∧
    res.2.2 = cid + 1 := by
  rcases adp with ⟨oIn, sIn, cIn, oOut, sP, sS, cOut, m, d⟩
  dsimp only [openAutoInStep, traceAdapter]
  cases h : oIn w
      { channelId := cid, measureId := p.measure
      , entryIndex := chs.length, entryCount := entryCount
      , topologyBandwidth := p.topoB, inLocus := initLoc, sourceTag := srcTag } with
  | mk w1 rep =>
    dsimp only
    refine ⟨?_, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩, rfl⟩
    · cases rep.bandwidth with
      | infinite =>
        cases rep.newOutLocus <;> cases rep.shouldClose <;> simp [List.append_assoc]
      | finite b =>
        by_cases hneg : b < 0 <;> cases rep.newOutLocus <;> cases rep.shouldClose <;>
          simp [hneg, List.append_assoc]
    · cases rep.newOutLocus <;> rfl
    · cases rep.newOutLocus <;> rfl

/-- Stepping an open `IN` channel at any duration $\Delta\tau \ge 0$ (including $\Delta\tau = 0$)
emits one `inChannelStep` callback carrying its `inLocus`, `outLocus`, and bandwidth-sliced `budget`
($0$ when $\Delta\tau = 0$, else $B_{\text{eff}} \cdot \Delta\tau$ or $+\infty$ when unbounded). It
then emits `SUPPLIED_CLAMPED` via `diagnostic` if and only if reported supply falls outside
$[0, \text{budget}]$ (or is negative when unbounded), and `inChannelClose(BY_WORLD)` if and only if
closure is requested. The measure's cumulative inflow increments by the clamped supply, while every
channel's `inLocus` stays unchanged. -/
@[ogmr_prop lifecycle_ledger 65 "Stage-1 IN Step Trace and Clamping"]
theorem engine_stepInChOne_exact_trace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (dt : Rat)
    (cur : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
    (cid : ChannelId) (ch : InChState nM nCV Locus)
    (hfind : cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) = some ch) :
    let dtPos := clampNonneg dt
    let budget : Bandwidth Rat :=
      if dtPos ≤ 0 then .finite 0
      else match clampBandwidth ch.bandwidth with
        | .infinite => .infinite
        | .finite b => .finite (b * dtPos)
    let stepInfo : InChannelStepInfo nM Locus :=
      { channelId := ch.channelId, measureId := ch.measureId
      , dTau := dtPos, budget := budget
      , inLocus := ch.inLocus, outLocus := ch.effOutLocus
      , sourceTag := cur.run.sourceTag }
    let rep := (adp.inChannelStep cur.world.1 stepInfo).2
    let supplied : Rat := match budget with
      | .infinite => clampNonneg rep.supply
      | .finite cap => fclamp rep.supply 0 cap
    let emitLoc := rep.newOutLocus.getD ch.effOutLocus
    let diagEvs : List (CallbackEvent nM nC Locus) :=
      match budget with
      | .infinite =>
        if rep.supply < 0 then
          [.diag { code := .suppliedClamped, channelId := ch.channelId
                 , reported := rep.supply, clamped := 0, sourceTag := cur.run.sourceTag }]
        else []
      | .finite cap =>
        if decide (rep.supply < 0) || decide (rep.supply > cap) then
          [.diag { code := .suppliedClamped, channelId := ch.channelId
                 , reported := rep.supply, clamped := fclamp rep.supply 0 cap, sourceTag := cur.run.sourceTag }]
        else []
    let closeEvs : List (CallbackEvent nM nC Locus) :=
      if rep.shouldClose then
        [.inChannelClose { channelId := ch.channelId, measureId := ch.measureId
                         , reason := .byWorld
                         , inLocus := ch.inLocus, outLocus := emitLoc, sourceTag := cur.run.sourceTag }]
      else []
    let res := stepInChOne (traceAdapter adp) dt cur cid
    res.world.2 = cur.world.2 ++ ([.inChannelStep stepInfo] ++ diagEvs ++ closeEvs) ∧
    (res.run.ledger ch.measureId).inflow = (cur.run.ledger ch.measureId).inflow + supplied ∧
    res.run.inChannels.map InChState.inLocus = cur.run.inChannels.map InChState.inLocus := by
  have hInLocus : (stepInChOne (traceAdapter adp) dt cur cid).run.inChannels.map InChState.inLocus =
      cur.run.inChannels.map InChState.inLocus := by
    unfold stepInChOne
    rw [hfind]
    have hite : ∀ (p : Prop) [Decidable p] (c2 : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
        (sup : Rat) (loc : Locus) (ic : Bool) (rdt : Rat) (hfn : p → (0 : Rat) ≤ sup),
        (if h : p then vrInflow c2 ch.targetNode ch.measureId sup loc ic (.inCh ch.channelId) rdt (hfn h) else c2).run.inChannels =
          c2.run.inChannels := fun _ _ _ _ _ _ _ _ => by split <;> rfl
    dsimp only
    rw [hite]
    dsimp only
    rw [List.map_map]
    apply List.map_congr_left
    intro c _; dsimp only [Function.comp]; split <;> rfl
  have hbudget_nn : ∀ cap,
      (if clampNonneg dt ≤ 0 then Bandwidth.finite 0
       else match clampBandwidth ch.bandwidth with
         | .infinite => .infinite
         | .finite b => .finite (b * clampNonneg dt)) = .finite cap → (0 : Rat) ≤ cap := by
    intro cap hcap
    by_cases hdt0 : clampNonneg dt ≤ 0
    · simp only [hdt0, ↓reduceIte] at hcap
      cases hcap; exact Rat.le_refl
    · simp only [hdt0, ↓reduceIte] at hcap
      cases hbw : ch.bandwidth with
      | infinite => simp [hbw, clampBandwidth] at hcap
      | finite b =>
        simp [hbw, clampBandwidth] at hcap
        rw [← hcap]
        exact Rat.mul_nonneg (clampNonneg_nonneg b) (clampNonneg_nonneg dt)
  dsimp only
  refine ⟨?_, ?_, hInLocus⟩
  · have hite_w : ∀ (p : Prop) [Decidable p] (c2 : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
        (sup : Rat) (loc : Locus) (ic : Bool) (rdt : Rat) (hfn : p → (0 : Rat) ≤ sup),
        (if h : p then vrInflow c2 ch.targetNode ch.measureId sup loc ic (.inCh ch.channelId) rdt (hfn h) else c2).world =
          c2.world := fun _ _ _ _ _ _ _ _ => by split <;> rfl
    unfold stepInChOne
    rw [hfind]
    dsimp only
    rw [hite_w]
    dsimp only
    let dtPos := clampNonneg dt
    let budget : Bandwidth Rat :=
      if dtPos ≤ 0 then .finite 0
      else match clampBandwidth ch.bandwidth with
        | .infinite => .infinite
        | .finite b => .finite (b * dtPos)
    let stepInfo : InChannelStepInfo nM Locus :=
      { channelId := ch.channelId, measureId := ch.measureId
      , dTau := dtPos, budget := budget
      , inLocus := ch.inLocus, outLocus := ch.effOutLocus
      , sourceTag := cur.run.sourceTag }
    have haux : ∀ (bud : Bandwidth Rat) (wRaw : W) (rep : InStepReply Locus),
        let info : InChannelStepInfo nM Locus :=
          { channelId := ch.channelId, measureId := ch.measureId
          , dTau := dtPos, budget := bud
          , inLocus := ch.inLocus, outLocus := ch.effOutLocus
          , sourceTag := cur.run.sourceTag }
        let st0 : W × List (CallbackEvent nM nC Locus) := (wRaw, cur.world.2 ++ [.inChannelStep info])
        let w1 : W × List (CallbackEvent nM nC Locus) :=
          (match bud with
           | .infinite =>
             let s := clampNonneg rep.supply
             let w' := if rep.supply < 0 then
                 (traceAdapter adp).onDiagnostic st0
                   { code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := 0, sourceTag := cur.run.sourceTag }
               else st0
             (s, w')
           | .finite cap =>
             let s := fclamp rep.supply 0 cap
             let w' := if decide (rep.supply < 0) || decide (rep.supply > cap) then
                 (traceAdapter adp).onDiagnostic st0
                   { code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := s, sourceTag := cur.run.sourceTag }
               else st0
             (s, w')).2
        let emitLoc :=
          let p := match rep.newOutLocus with | some ol => (ol, true) | none => (ch.outLocus, ch.hasCustomOutLocus)
          if p.2 then p.1 else ch.inLocus
        (if rep.shouldClose then
          (traceAdapter adp).inChannelClose w1
            { channelId := ch.channelId, measureId := ch.measureId
            , reason := .byWorld
            , inLocus := ch.inLocus, outLocus := emitLoc, sourceTag := cur.run.sourceTag }
        else w1).2 =
        cur.world.2 ++ ([.inChannelStep info] ++
          (match bud with
           | .infinite =>
             if rep.supply < 0 then
               [.diag { code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := 0, sourceTag := cur.run.sourceTag }]
             else []
           | .finite cap =>
             if decide (rep.supply < 0) || decide (rep.supply > cap) then
               [.diag { code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := fclamp rep.supply 0 cap, sourceTag := cur.run.sourceTag }]
             else []) ++
          (if rep.shouldClose then
            [.inChannelClose { channelId := ch.channelId, measureId := ch.measureId
                             , reason := .byWorld
                             , inLocus := ch.inLocus, outLocus := rep.newOutLocus.getD ch.effOutLocus
                             , sourceTag := cur.run.sourceTag }]
           else [])) := by
      intro bud wRaw rep; dsimp only [traceAdapter]
      cases bud with
      | infinite =>
        cases rep.newOutLocus with
        | none =>
          by_cases hneg : rep.supply < 0 <;> cases rep.shouldClose <;>
            simp [hneg, InChState.effOutLocus, List.append_assoc]
        | some ol =>
          by_cases hneg : rep.supply < 0 <;> cases rep.shouldClose <;>
            simp [hneg, List.append_assoc]
      | finite cap =>
        cases rep.newOutLocus with
        | none =>
          by_cases hcl : (decide (rep.supply < 0) || decide (rep.supply > cap)) = true <;> cases rep.shouldClose <;>
            simp [hcl, InChState.effOutLocus, List.append_assoc]
        | some ol =>
          by_cases hcl : (decide (rep.supply < 0) || decide (rep.supply > cap)) = true <;> cases rep.shouldClose <;>
            simp [hcl, List.append_assoc]
    exact haux budget (adp.inChannelStep cur.world.1 stepInfo).1 (adp.inChannelStep cur.world.1 stepInfo).2
  · have hite_inflow : ∀ (c2 : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
        (sup : Rat) (hnn : (0 : Rat) ≤ sup) (loc : Locus) (ic : Bool) (rdt : Rat),
        ((if h : sup > 0 then vrInflow c2 ch.targetNode ch.measureId sup loc ic (.inCh ch.channelId) rdt (Rat.le_of_lt h) else c2).run.ledger ch.measureId).inflow =
          (c2.run.ledger ch.measureId).inflow + sup := fun c2 sup hnn loc ic rdt => by
      by_cases h : sup > 0
      · simp [h, vrInflow, ledgerInflow]; rfl
      · simp only [h, ↓reduceDIte]
        have h0 : sup = 0 := Rat.le_antisymm (Rat.not_lt.mp h) hnn
        rw [h0, Rat.add_zero]
    unfold stepInChOne
    rw [hfind]
    dsimp only
    cases hbud : (if clampNonneg dt ≤ 0 then Bandwidth.finite 0
        else match clampBandwidth ch.bandwidth with
          | .infinite => .infinite
          | .finite b => .finite (b * clampNonneg dt)) with
    | infinite =>
      dsimp only
      exact hite_inflow _ _ (clampNonneg_nonneg _) _ _ _
    | finite cap =>
      dsimp only
      exact hite_inflow _ _ (r_fclamp_bounds (hbudget_nn cap hbud)).1 _ _ _

/-! ## 4. Routing Helpers & Stage-2 Control-Volume `vrSettleOutChAt` Trace -/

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

private theorem routeMatchList_world {nM nC nCV : Nat} {W L : Type}
    (adp : Adapter nM nC W L) (w : W) (originChId : ChannelId)
    (m0 : Fin nM) (isCont : Bool) (sk : StreamKey) (remDt : Rat)
    (matchEdges : List (CoreEdge nCV)) (items : List (MatchReport L × Rat))
    (bufs : List (IntBuf nM nCV L)) (toks : List (Token nM nCV L))
    (slotIdx nextZeroHops : Nat) (refScale : Rat) (spanDt : Option Rat)
    (visits : List (ZeroVisit nCV L)) :
    (routeMatchList adp w originChId m0 isCont sk remDt matchEdges items bufs toks slotIdx nextZeroHops refScale spanDt visits).1 = w := by
  induction items generalizing w bufs toks slotIdx with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨rep, mu⟩
    unfold routeMatchList; dsimp only
    rw [ih, routeAllocated_world]

private theorem traceAdapter_emitUnhandled_unh_only {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (nid : ChannelId) (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dt amt : Rat) (loc : Locus) (pk : Option UnhandledKey) (tag : Nat) :
    ∃ suf, (emitUnhandled (traceAdapter adp) (w, tr) nid chs m dt amt loc pk tag).1.2 = tr ++ suf ∧
           ∀ ev ∈ suf, ev.isUnhEvent = true ∧ ev.isConceptStep = false := by
  unfold emitUnhandled
  by_cases hamt : amt ≤ 0
  · simp only [hamt, ↓reduceIte]; exact ⟨[], by simp, fun _ h => by cases h⟩
  · simp only [hamt, ↓reduceIte]
    cases pk with
    | none =>
      let sI : OutChannelPulseInfo nM nC Locus :=
        { channelId := nid, measureId := m, conceptId := none
        , params := [], budget := amt
        , inLocus := loc, outLocus := loc, sourceTag := tag }
      refine ⟨[.outChannelPulse sI], ?_, ?_⟩
      · simp [traceAdapter_stepPulse, sI]
      · intro ev hev; rw [List.mem_singleton] at hev; rw [hev]; exact ⟨rfl, rfl⟩
    | some key =>
      dsimp only
      split
      · rename_i ex _
        by_cases hp : ex.pendingAmt > 0
        · simp only [hp, ↓reduceIte]
          exact ⟨[.mergeLoci [(ex.inLocus, ex.pendingAmt), (loc, amt)]], rfl,
                 fun ev hev => by rw [List.mem_singleton] at hev; rw [hev]; exact ⟨rfl, rfl⟩⟩
        · simp only [hp, ↓reduceIte]
          exact ⟨[], by simp, fun _ h => by cases h⟩
      · exact ⟨[], by simp, fun _ h => by cases h⟩

theorem traceAdapter_emitUnhandled_no_conceptStep {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (nid : ChannelId) (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dt amt : Rat) (loc : Locus) (pk : Option UnhandledKey) (tag : Nat) :
    ∃ suf, (emitUnhandled (traceAdapter adp) (w, tr) nid chs m dt amt loc pk tag).1.2 = tr ++ suf ∧
           ∀ ev ∈ suf, ev.isConceptStep = false := by
  rcases traceAdapter_emitUnhandled_unh_only adp w tr nid chs m dt amt loc pk tag with ⟨suf, heq, hok⟩
  exact ⟨suf, heq, fun ev hev => (hok ev hev).2⟩

/-- Ordered diagnostic callback events emitted by `vrCallOutStep`. -/
def outStepDiagEvents {nM nC : Nat} {Locus : Type}
    (cid : ChannelId) (budget : Rat) (srcTag : Nat) (rep : OutStepReply Locus) :
    List (CallbackEvent nM nC Locus) :=
  let c' := fclamp rep.consumed 0 budget
  let dCons : List (CallbackEvent nM nC Locus) :=
    if decide (rep.consumed < 0) || decide (rep.consumed > budget) then
      [.diag { code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag }]
    else []
  let matchHasNeg := rep.matchList.any (fun r => decide (r.gain < 0))
  let matchPosSum := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
  let dMatch : List (CallbackEvent nM nC Locus) :=
    if matchHasNeg || decide (matchPosSum > 1) then
      [.diag { code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag }]
    else []
  dCons ++ dMatch

private theorem outStepDiagEvents_all_diag {nM nC : Nat} {Locus : Type}
    (cid : ChannelId) (budget : Rat) (srcTag : Nat) (rep : OutStepReply Locus) :
    ∀ ev ∈ outStepDiagEvents (nM := nM) (nC := nC) cid budget srcTag rep, ev.isDiagnostic = true := by
  intro ev hev
  unfold outStepDiagEvents at hev
  dsimp only at hev
  simp only [List.mem_append] at hev
  rcases hev with h1 | h2
  · split at h1
    · rw [List.mem_singleton] at h1; rw [h1]; rfl
    · cases h1
  · split at h2
    · rw [List.mem_singleton] at h2; rw [h2]; rfl
    · cases h2

private theorem traceAdapter_vrCallOutStep {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (isPulse : Bool) (cid : ChannelId) (m0 : Fin nM) (cId : Fin nC) (params : List Rat)
    (dt budget : Rat) (inLoc outLoc : Locus) (srcTag : Nat) :
    let stepEv : CallbackEvent nM nC Locus :=
      if isPulse then
        .outChannelPulse { channelId := cid, measureId := m0, conceptId := some cId
                         , params := params, budget := budget
                         , inLocus := inLoc, outLocus := outLoc, sourceTag := srcTag }
      else
        .outChannelStream { channelId := cid, measureId := m0, conceptId := some cId
                          , params := params, dTau := dt, budget := budget
                          , inLocus := inLoc, outLocus := outLoc, sourceTag := srcTag }
    let rep : OutStepReply Locus :=
      if isPulse then
        (adp.outChannelPulse w { channelId := cid, measureId := m0, conceptId := some cId
                               , params := params, budget := budget
                               , inLocus := inLoc, outLocus := outLoc, sourceTag := srcTag }).2
      else
        (adp.outChannelStream w { channelId := cid, measureId := m0, conceptId := some cId
                                , params := params, dTau := dt, budget := budget
                                , inLocus := inLoc, outLocus := outLoc, sourceTag := srcTag }).2
    let res := vrCallOutStep (traceAdapter adp) (w, tr) isPulse cid m0 cId params dt budget inLoc outLoc srcTag
    res.1.2 = tr ++ [stepEv] ++ outStepDiagEvents (nM := nM) (nC := nC) cid budget srcTag rep ∧
    res.2 = rep := by
  have haux : ∀ (stepEv : CallbackEvent nM nC Locus) (wRaw : W) (rep : OutStepReply Locus),
      let st0 : W × List (CallbackEvent nM nC Locus) := (wRaw, tr ++ [stepEv])
      let c' := fclamp rep.consumed 0 budget
      let w1b : W × List (CallbackEvent nM nC Locus) :=
        if decide (rep.consumed < 0) || decide (rep.consumed > budget) then
          (adp.onDiagnostic st0.1 { code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag },
           st0.2 ++ [.diag { code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag }])
        else st0
      let matchHasNeg := rep.matchList.any (fun r => decide (r.gain < 0))
      let matchPosSum := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
      let w1 : W × List (CallbackEvent nM nC Locus) :=
        if matchHasNeg || decide (matchPosSum > 1) then
          (adp.onDiagnostic w1b.1 { code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag },
           w1b.2 ++ [.diag { code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag }])
        else w1b
      w1.2 = tr ++ [stepEv] ++ outStepDiagEvents (nM := nM) (nC := nC) cid budget srcTag rep := by
    intro stepEv wRaw rep; dsimp only [outStepDiagEvents]
    let c' := fclamp rep.consumed 0 budget
    let matchHasNeg := rep.matchList.any (fun r => decide (r.gain < 0))
    let matchPosSum := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
    let dCons : List (CallbackEvent nM nC Locus) :=
      if decide (rep.consumed < 0) || decide (rep.consumed > budget) then
        [.diag { code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag }] else []
    let dMatch : List (CallbackEvent nM nC Locus) :=
      if matchHasNeg || decide (matchPosSum > 1) then
        [.diag { code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag }] else []
    have hstep1 :
        (if decide (rep.consumed < 0) || decide (rep.consumed > budget) then
          (adp.onDiagnostic wRaw { code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag },
           tr ++ [stepEv] ++ [.diag { code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag }])
        else (wRaw, tr ++ [stepEv])).2 = (tr ++ [stepEv]) ++ dCons := by
      by_cases h : (decide (rep.consumed < 0) || decide (rep.consumed > budget)) = true <;> simp [h, dCons]
    have hstep2 : ∀ (st : W × List (CallbackEvent nM nC Locus)),
        (if matchHasNeg || decide (matchPosSum > 1) then
          (adp.onDiagnostic st.1 { code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag },
           st.2 ++ [.diag { code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag }])
        else st).2 = st.2 ++ dMatch := fun st => by
      by_cases h : (matchHasNeg || decide (matchPosSum > 1)) = true <;> simp [h, dMatch]
    rw [hstep2, hstep1]
    simp only [dCons, dMatch, c', matchHasNeg, matchPosSum, List.append_assoc]
  cases isPulse with
  | false =>
    dsimp only [vrCallOutStep, traceAdapter, Bool.false_eq_true, ↓reduceIte]
    exact ⟨haux _ _ _, rfl⟩
  | true =>
    dsimp only [vrCallOutStep, traceAdapter, ↓reduceIte]
    exact ⟨haux _ _ _, rfl⟩

private theorem vrSettleOutChAt_some {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) (cid : ChannelId) (dTau : Rat)
    (pre suf : List (OutChState nM nC nCV Locus)) (ch : OutChState nM nC nCV Locus)
    (hsp : splitActiveOutCh cid vr.run.outChannels = some (pre, ch, suf)) :
    (vrSettleOutChAt adp vr cid dTau).world = (vrSettleOutChWorldRun adp vr pre ch suf dTau).1 ∧
    (vrSettleOutChAt adp vr cid dTau).run = (vrSettleOutChWorldRun adp vr pre ch suf dTau).2 := by
  unfold vrSettleOutChAt; split
  · rename_i hnone; rw [hsp] at hnone; cases hnone
  · rename_i pre' ch' suf' hsp'
    rw [hsp] at hsp'; injection hsp' with hp; injection hp with h1 hp2; injection hp2 with h2 h3
    subst h1 h2 h3; exact ⟨rfl, rfl⟩

/-- Settling an active `OUT(concept)` channel over its available window
$t_{\text{avail}} \in [0, \Delta\tau]$ with earlier current-tick discharge $D$ slices $\Delta q$ according to
the channel's effective bandwidth $B_{\text{eff}}$ (with zero additional finite-bandwidth debit
while current available-window capacity is exhausted, $D > 0$ and
$D \ge B_{\text{eff}} \cdot t_{\text{avail}}$, though a subsequent arrival with larger remaining
time can extend $t_{\text{avail}}$ on an unheld drained channel), pre-splits `FLOW` internally, and
emits one concept step callback carrying only the post-`FLOW` `budget`, `inLocus`, and `outLocus`
(exposing no downstream exit weights): `outChannelPulse` for an instantaneous `PULSE` channel with
$B_{\text{eff}} = +\infty$ (without a duration parameter), or `outChannelStream` otherwise (passing
$t_{\text{avail}}$). In order, this is followed by any clamping notifications via `diagnostic`
(`CONSUMED_CLAMPED`, `MATCH_GAIN_CLAMPED`, carrying `sourceTag`), any terminal `OUT(NONE)` spill
callbacks (with no nested concept steps), and `outChannelClose` when closing (always `DEPLETED` for
`outChannelPulse`, or `BY_WORLD` for `outChannelStream` if and only if closure is requested). The
channel's `inLocus` stays unchanged, its output fiber updates to `newOutLocus` when provided,
cumulative absorbed measure increments by the clamped `consumed` amount, and its per-tick discharge
counter $D$ increments by $\Delta q$. -/
@[ogmr_prop lifecycle_cancel_wake 20 "Stage-2 Control-Volume OUT Settlement Trace"]
theorem engine_settleOutChAt_exact_trace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
    (targetChId : ChannelId) (dTau : Rat)
    (pre : List (OutChState nM nC nCV Locus)) (ch : OutChState nM nC nCV Locus)
    (suf : List (OutChState nM nC nCV Locus))
    (hsp : splitActiveOutCh targetChId vr.run.outChannels = some (pre, ch, suf)) :
    let p := mkSettleOutPre cg ch dTau
    let stepEv : CallbackEvent nM nC Locus :=
      if p.isPulse then
        .outChannelPulse { channelId := ch.channelId, measureId := ch.measureId
                         , conceptId := some ch.conceptId, params := ch.params
                         , budget := p.budget
                         , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }
      else
        .outChannelStream { channelId := ch.channelId, measureId := ch.measureId
                          , conceptId := some ch.conceptId, params := ch.params
                          , dTau := p.dt, budget := p.budget
                          , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }
    let rep : OutStepReply Locus :=
      if p.isPulse then
        (adp.outChannelPulse vr.world.1
          { channelId := ch.channelId, measureId := ch.measureId
          , conceptId := some ch.conceptId, params := ch.params
          , budget := p.budget
          , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }).2
      else
        (adp.outChannelStream vr.world.1
          { channelId := ch.channelId, measureId := ch.measureId
          , conceptId := some ch.conceptId, params := ch.params
          , dTau := p.dt, budget := p.budget
          , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }).2
    let q := mkSettleOutPost ch p rep
    let emitLoc := rep.newOutLocus.getD ch.effOutLocus
    let closeEvs : List (CallbackEvent nM nC Locus) :=
      if p.isPulse || rep.shouldClose then
        [.outChannelClose { channelId := ch.channelId, measureId := ch.measureId
                          , conceptId := ch.conceptId
                          , reason := if p.isPulse then .depleted else .byWorld
                          , params := ch.params
                          , inLocus := ch.inLocus, outLocus := emitLoc, sourceTag := vr.run.sourceTag }]
      else []
    let res := vrSettleOutChAt (traceAdapter adp) vr targetChId dTau
    (∃ sUnh,
      res.world.2 = vr.world.2 ++ [stepEv] ++ outStepDiagEvents (nM := nM) (nC := nC) ch.channelId p.budget vr.run.sourceTag rep ++ sUnh ++ closeEvs ∧
      (∀ ev ∈ outStepDiagEvents (nM := nM) (nC := nC) ch.channelId p.budget vr.run.sourceTag rep, ev.isDiagnostic = true) ∧
      (∀ ev ∈ sUnh, ev.isUnhEvent = true ∧ ev.isConceptStep = false)) ∧
    res.run.outChannels = pre ++ (q.chNext :: suf) ∧
    q.chNext.inLocus = ch.inLocus ∧
    q.chNext.effOutLocus = emitLoc ∧
    q.chNext.closed = (p.isPulse || rep.shouldClose) ∧
    (res.run.ledger ch.measureId).absorbed = (vr.run.ledger ch.measureId).absorbed + q.consumed := by
  have hEmitEq : ∀ (opt : Option Locus),
      (let pair := match opt with | some ol => (ol, true) | none => (ch.outLocus, ch.hasCustomOutLocus)
       if pair.2 then pair.1 else ch.inLocus) = opt.getD ch.effOutLocus := by
    intro opt; cases opt <;> rfl
  have hFoldUnh : ∀ (items : List (Nat × (Locus × Rat))) (v : Fin nCV) (m0 : Fin nM)
      (matchCont : Bool) (sk : StreamKey) (spillDt : Rat) (tag : Nat)
      (w0 : W) (tr0 : List (CallbackEvent nM nC Locus)) (nid0 : ChannelId) (chs0 : List (UnhandledChState nM Locus)),
      ∃ s, (items.foldl (fun (acc : (W × List (CallbackEvent nM nC Locus)) × ChannelId × List (UnhandledChState nM Locus)) ip =>
              let mpk := if matchCont then some (.matchSpill v.val ip.1 sk) else none
              emitUnhandled (traceAdapter adp) acc.1 acc.2.1 acc.2.2 m0 spillDt ip.2.2 ip.2.1 mpk tag)
            ((w0, tr0), nid0, chs0)).1.2 = tr0 ++ s ∧
           ∀ ev ∈ s, ev.isUnhEvent = true ∧ ev.isConceptStep = false := by
    intro items v m0 matchCont sk spillDt tag
    induction items with
    | nil => intro w0 tr0 nid0 chs0; exact ⟨[], by simp, fun _ h => by cases h⟩
    | cons ip rest ih =>
      intro w0 tr0 nid0 chs0
      simp only [List.foldl_cons]
      have h1 := traceAdapter_emitUnhandled_unh_only adp w0 tr0 nid0 chs0 m0 spillDt ip.2.2 ip.2.1
        (if matchCont then some (.matchSpill v.val ip.1 sk) else none) tag
      cases he1 : emitUnhandled (traceAdapter adp) (w0, tr0) nid0 chs0 m0 spillDt ip.2.2 ip.2.1
          (if matchCont then some (.matchSpill v.val ip.1 sk) else none) tag with
      | mk st1 rest1 =>
        rcases st1 with ⟨w1, tr1⟩
        rcases rest1 with ⟨nid1, chs1⟩
        rw [he1] at h1; rcases h1 with ⟨s1, htr1, hs1⟩
        dsimp only at htr1
        rcases ih w1 tr1 nid1 chs1 with ⟨s2, htr2, hs2⟩
        refine ⟨s1 ++ s2, by rw [htr2, htr1, List.append_assoc], fun ev hev => ?_⟩
        rw [List.mem_append] at hev
        cases hev with
        | inl h => exact hs1 ev h
        | inr h => exact hs2 ev h
  have hSettleEq := vrSettleOutChAt_some (traceAdapter adp) vr targetChId dTau pre suf ch hsp
  dsimp only
  rw [hSettleEq.1, hSettleEq.2]
  dsimp only [vrSettleOutChWorldRun, letIn]
  let p := mkSettleOutPre cg ch dTau
  let stepEv : CallbackEvent nM nC Locus :=
    if p.isPulse then
      .outChannelPulse { channelId := ch.channelId, measureId := ch.measureId
                       , conceptId := some ch.conceptId, params := ch.params
                       , budget := p.budget
                       , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }
    else
      .outChannelStream { channelId := ch.channelId, measureId := ch.measureId
                        , conceptId := some ch.conceptId, params := ch.params
                        , dTau := p.dt, budget := p.budget
                        , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }
  let rep : OutStepReply Locus :=
    if p.isPulse then
      (adp.outChannelPulse vr.world.1
        { channelId := ch.channelId, measureId := ch.measureId
        , conceptId := some ch.conceptId, params := ch.params
        , budget := p.budget
        , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }).2
    else
      (adp.outChannelStream vr.world.1
        { channelId := ch.channelId, measureId := ch.measureId
        , conceptId := some ch.conceptId, params := ch.params
        , dTau := p.dt, budget := p.budget
        , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }).2
  let outCall := vrCallOutStep (traceAdapter adp) vr.world p.isPulse ch.channelId ch.measureId ch.conceptId
    ch.params p.dt p.budget ch.inLocus ch.effOutLocus vr.run.sourceTag
  have hcall := traceAdapter_vrCallOutStep adp vr.world.1 vr.world.2 p.isPulse ch.channelId ch.measureId ch.conceptId
    ch.params p.dt p.budget ch.inLocus ch.effOutLocus vr.run.sourceTag
  have hcallTr : outCall.1.2 = vr.world.2 ++ [stepEv] ++
      outStepDiagEvents (nM := nM) (nC := nC) ch.channelId p.budget vr.run.sourceTag rep :=
    hcall.1
  have hrepEq : outCall.2 = rep := hcall.2
  let q := mkSettleOutPost ch p outCall.2
  let rt1 := routeAllocated (traceAdapter adp) outCall.1 ch.measureId q.emitLoc q.flowCont
    ch.flowStreamKey p.dt q.flowAllocs vr.run.intBufs vr.run.pendingTokens q.exitZeroHops q.outRef
    q.exitZeroRej (if q.flowCont then some q.exitSpan else none) q.exitZeroRej.isEmpty
  have hrt1w : rt1.1 = outCall.1 := routeAllocated_world ..
  let rm2 := routeMatchList (traceAdapter adp) rt1.1 ch.channelId ch.measureId q.matchCont
    ch.flowStreamKey q.exitRemDt p.matchEdges q.matchPairs rt1.2.1 rt1.2.2 0 q.exitZeroHops q.outRef
    (if q.matchCont then some q.exitSpan else none) q.visits
  have hrm2w : rm2.1 = rt1.1 := routeMatchList_world ..
  let rt3 := routeAllocated (traceAdapter adp) rm2.1 ch.measureId q.emitLoc q.matchCont
    ch.flowStreamKey q.exitRemDt q.restAllocs rm2.2.1 rm2.2.2.1 q.exitZeroHops q.outRef
    q.exitZeroRej (if q.matchCont then some q.exitSpan else none) q.exitZeroRej.isEmpty
  have hrt3w : rt3.1 = rm2.1 := routeAllocated_world ..
  have hrt3_eq : rt3.1 = outCall.1 := hrt3w.trans (hrm2w.trans hrt1w)
  have hfold := hFoldUnh (indexFrom 0 rm2.2.2.2.1) ch.nodeId ch.measureId q.matchCont
    ch.flowStreamKey q.spillDt vr.run.sourceTag outCall.1.1 outCall.1.2 vr.run.nextChannelId vr.run.unhandledChs
  let eu2 := (indexFrom 0 rm2.2.2.2.1).foldl (fun (acc : (W × List (CallbackEvent nM nC Locus)) × ChannelId × List (UnhandledChState nM Locus)) ip =>
    let mpk := if q.matchCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
    emitUnhandled (traceAdapter adp) acc.1 acc.2.1 acc.2.2 ch.measureId q.spillDt ip.2.2 ip.2.1 mpk vr.run.sourceTag)
    (rt3.1, vr.run.nextChannelId, vr.run.unhandledChs)
  have hEu2 : ∃ sEu2, eu2.1.2 = outCall.1.2 ++ sEu2 ∧ ∀ ev ∈ sEu2, ev.isUnhEvent = true ∧ ev.isConceptStep = false := by
    simpa only [eu2, hrt3_eq] using hfold
  rcases hEu2 with ⟨sEu2, hEu2Tr, hEu2Ok⟩
  have hEu3 := traceAdapter_emitUnhandled_unh_only adp eu2.1.1 eu2.1.2 eu2.2.1 eu2.2.2
    ch.measureId q.spillDt q.restRem q.emitLoc
    (if q.matchCont then some (.restSpill ch.nodeId.val ch.flowStreamKey) else none) vr.run.sourceTag
  rcases hEu3 with ⟨sEu3, hEu3Tr, hEu3Ok⟩
  let eu3 := emitUnhandled (traceAdapter adp) eu2.1 eu2.2.1 eu2.2.2 ch.measureId q.spillDt q.restRem q.emitLoc
    (if q.matchCont then some (.restSpill ch.nodeId.val ch.flowStreamKey) else none) vr.run.sourceTag
  have hEu3Tr' : eu3.1.2 = outCall.1.2 ++ (sEu2 ++ sEu3) := by
    change eu3.1.2 = _; rw [hEu3Tr, hEu2Tr, List.append_assoc]
  have hqEmit : q.emitLoc = rep.newOutLocus.getD ch.effOutLocus := by
    change (let pair := match outCall.2.newOutLocus with | some ol => (ol, true) | none => (ch.outLocus, ch.hasCustomOutLocus)
            if pair.2 then pair.1 else ch.inLocus) = _
    rw [hrepEq, hEmitEq]
  refine ⟨?_, ?_, rfl, ?_, rfl, ?_⟩
  · refine ⟨sEu2 ++ sEu3, ?_, outStepDiagEvents_all_diag _ _ _ _, ?_⟩
    · change (if q.closing then
          (traceAdapter adp).outChannelClose eu3.1
            { channelId := ch.channelId, measureId := ch.measureId
            , conceptId := ch.conceptId, reason := q.closeReason, params := ch.params
            , inLocus := ch.inLocus, outLocus := q.emitLoc, sourceTag := vr.run.sourceTag }
        else eu3.1).2 = _
      have hqcl : q.closing = (p.isPulse || rep.shouldClose) := by
        change (p.isPulse || outCall.2.shouldClose) = _; rw [hrepEq]
      have hqrs : q.closeReason = (if p.isPulse then .depleted else .byWorld) := rfl
      rw [hqcl, hqrs, hqEmit]
      cases (p.isPulse || rep.shouldClose)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [hEu3Tr', hcallTr]
      · simp only [↓reduceIte]
        let cInfo : OutChannelCloseInfo nM nC Locus :=
          { channelId := ch.channelId, measureId := ch.measureId
          , conceptId := ch.conceptId
          , reason := if p.isPulse then .depleted else .byWorld
          , params := ch.params
          , inLocus := ch.inLocus, outLocus := rep.newOutLocus.getD ch.effOutLocus
          , sourceTag := vr.run.sourceTag }
        have hclPair : ((traceAdapter adp).outChannelClose eu3.1 cInfo).2 = eu3.1.2 ++ [.outChannelClose cInfo] := rfl
        rw [hclPair, hEu3Tr', hcallTr]
    · intro ev hev
      rw [List.mem_append] at hev
      cases hev with
      | inl h => exact hEu2Ok ev h
      | inr h => exact hEu3Ok ev h
  · change pre ++ q.chNext :: suf = pre ++ (mkSettleOutPost ch p rep).chNext :: suf
    dsimp only [q]; rw [hrepEq]
  · exact hEmitEq _
  · change (ledgerWorldSettle vr.run.ledger ch.measureId q.consumed (rm2.2.2.2.2 + q.restRem) ch.measureId).absorbed = _
    dsimp only [q, ledgerWorldSettle]; simp only [↓reduceIte, hrepEq]; rfl

/-! ## 5. Unrefusable `OUT(NONE)` Delivery & Per-Tick Coalesced Trace -/

/-- Delivering a positive discrete unhandled spill emits one logical discrete dissipation event
(`outChannelPulse`) for the positive spill amount with a fresh logical `ChannelId` (conceptless
`OUT(NONE)`), without calling `outChannelOpen` or `outChannelClose`. It advances the logical
`ChannelId` counter by $1$ and leaves persistent `OUT(NONE)` sinks untouched. -/
@[ogmr_prop lifecycle_firewall 20 "Discrete Unhandled Sink Trace"]
theorem engine_emitUnhandled_discrete_exact_trace {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (nextId : ChannelId) (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dTau amt : Rat) (hpos : (0 : Rat) < amt) (locus : Locus)
    (srcTag : Nat) :
    let eu := emitUnhandled (traceAdapter adp) (w, tr) nextId chs m dTau amt locus none srcTag
    eu.1.2 = tr ++
      [ .outChannelPulse { channelId := nextId, measureId := m, conceptId := none
                         , params := [], budget := amt
                         , inLocus := locus, outLocus := locus, sourceTag := srcTag } ] ∧
    eu.2.1 = nextId + 1 ∧
    eu.2.2 = chs := by
  have hnotle : ¬ (amt ≤ 0) := Rat.not_le.mpr hpos
  unfold emitUnhandled
  simp [hnotle, traceAdapter_stepPulse]

def flushUnhandledStepEvents {nM nC : Nat} {Locus : Type} (sourceTag : Nat)
    (us : List (UnhandledChState nM Locus)) : List (CallbackEvent nM nC Locus) :=
  us.filterMap (fun u =>
    if !u.closed && decide (u.pendingAmt > (0 : Rat)) then
      some (.outChannelStream { channelId := u.channelId, measureId := u.measureId
                              , conceptId := none, params := [], dTau := u.pendingDt
                              , budget := u.pendingAmt
                              , inLocus := u.inLocus, outLocus := u.inLocus, sourceTag := sourceTag })
    else none)

private theorem foldl_flushUnhandled_trace {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (us : List (UnhandledChState nM Locus)) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (acc : List (UnhandledChState nM Locus)) :
    (us.foldl (flushUnhandledStep (traceAdapter adp) sourceTag) ((w, tr), acc)).1.2 =
      tr ++ flushUnhandledStepEvents sourceTag us :=
  foldl_snoc_trace _ _ (fun w tr acc u => by
    dsimp only [flushUnhandledStep, traceAdapter]
    cases hc : (!u.closed && decide (u.pendingAmt > (0 : Rat)))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩
    · simp only [↓reduceIte]; exact ⟨_, _, rfl⟩) us w tr acc

private theorem foldl_flushUnhandled_ignore_reply {nM nC : Nat} {W1 W2 Locus : Type}
    (adp1 : Adapter nM nC W1 Locus) (adp2 : Adapter nM nC W2 Locus)
    (sourceTag : Nat) (us : List (UnhandledChState nM Locus))
    (w1 : W1) (w2 : W2) (acc : List (UnhandledChState nM Locus)) :
    (us.foldl (flushUnhandledStep adp1 sourceTag) (w1, acc)).2 =
    (us.foldl (flushUnhandledStep adp2 sourceTag) (w2, acc)).2 := by
  induction us generalizing w1 w2 acc with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons, flushUnhandledStep]
    cases hc : (!u.closed && decide (u.pendingAmt > (0 : Rat)))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih w1 w2 (acc ++ [u])
    · simp only [↓reduceIte]; exact ih _ _ _

/-- Flushing persistent continuous `OUT(NONE)` sinks produces the same Execution state regardless of
what reply values an Adapter returns (including negative numbers, locus changes, match reports, or
closure requests). Each open persistent `OUT(NONE)` sink with positive pending measure performs one
logical coalesced `outChannelStream` flush per stream origin per tick, with no `outChannelOpen`,
`outChannelClose`, `mergeLoci`, or `diagnostic` callbacks. -/
@[ogmr_prop lifecycle_firewall 30 "Persistent Sink Flush Independence and Trace"]
theorem engine_flushPersistentUnhandled_firewall_and_trace {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W1 W2 Locus : Type}
    (adp1 : Adapter nM nC W1 Locus) (vr1 : VerifiedRun cg W1 Locus)
    (adp2 : Adapter nM nC W2 Locus) (vr2 : VerifiedRun cg W2 Locus)
    (hSame : vr1.run = vr2.run)
    (adpT : Adapter nM nC W1 Locus)
    (vrT : VerifiedRun cg (W1 × List (CallbackEvent nM nC Locus)) Locus) :
    (vrFlushPersistentUnhandled adp1 vr1).run = (vrFlushPersistentUnhandled adp2 vr2).run ∧
    (vrFlushPersistentUnhandled (traceAdapter adpT) vrT).world.2 =
      vrT.world.2 ++ flushUnhandledStepEvents (nC := nC) vrT.run.sourceTag vrT.run.unhandledChs ∧
    (∀ ev ∈ flushUnhandledStepEvents (nC := nC) vrT.run.sourceTag vrT.run.unhandledChs,
      ev.isStep = true ∧ ev.isOpen = false ∧ ev.isClose = false ∧ ev.isConceptStep = false) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold vrFlushPersistentUnhandled
    dsimp only
    rw [hSame]
    congr 1
    exact foldl_flushUnhandled_ignore_reply adp1 adp2 vr2.run.sourceTag vr2.run.unhandledChs vr1.world vr2.world []
  · unfold vrFlushPersistentUnhandled
    exact foldl_flushUnhandled_trace adpT vrT.run.sourceTag vrT.run.unhandledChs vrT.world.1 vrT.world.2 []
  · intro ev hev
    unfold flushUnhandledStepEvents at hev
    rw [List.mem_filterMap] at hev
    rcases hev with ⟨u, _, hu⟩
    split at hu <;> cases hu
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Trace and persistent-sink update produced by a single `emitUnhandled` call. -/
def UnhandledEmitTrace {nM nC : Nat} {Locus : Type}
    (chs : List (UnhandledChState nM Locus)) (nid : ChannelId) (tag : Nat)
    (m : Fin nM) (loc : Locus) (rem contSpan : Rat) (continuous : Bool)
    (key : UnhandledKey) (events : List (CallbackEvent nM nC Locus))
    (nextId : ChannelId) (after : List (UnhandledChState nM Locus)) : Prop :=
  if rem ≤ 0 then events = [] ∧ nextId = nid ∧ after = chs
  else if continuous then
    match chs.find? (fun c => !c.closed ∧ c.key = key ∧ c.measureId = m) with
    | none =>
      events = [] ∧ nextId = nid + 1 ∧
      after = chs ++ [{ channelId := nid, key := key, measureId := m, inLocus := loc
                        fedThisTick := true, closed := false, pendingAmt := rem
                        pendingDt := clampNonneg contSpan }]
    | some old =>
      events = (if old.pendingAmt > 0 then
        [.mergeLoci [(old.inLocus, old.pendingAmt), (loc, rem)]] else []) ∧
      nextId = nid ∧
      ∃ merged, after = chs.map (fun c =>
        if c.channelId = old.channelId then
          { c with inLocus := if old.pendingAmt > 0 then merged else loc
                   fedThisTick := true, pendingAmt := c.pendingAmt + rem
                   pendingDt := fmax old.pendingDt (clampNonneg contSpan) }
        else c)
  else
    events = [.outChannelPulse { channelId := nid, measureId := m, conceptId := none
                               , params := [], budget := rem
                               , inLocus := loc, outLocus := loc, sourceTag := tag }] ∧
    nextId = nid + 1 ∧ after = chs

private theorem unhandledEmitTrace_exact {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (st : W × List (CallbackEvent nM nC Locus))
    (chs : List (UnhandledChState nM Locus)) (nid : ChannelId) (tag : Nat)
    (m : Fin nM) (loc : Locus) (rem avail0 contSpan : Rat) (continuous : Bool)
    (key : UnhandledKey) :
    let eu := emitUnhandled (traceAdapter adp) st nid chs m
      (if continuous then contSpan else avail0) rem loc (if continuous then some key else none) tag
    ∃ events, eu.1.2 = st.2 ++ events ∧
      UnhandledEmitTrace chs nid tag m loc rem contSpan continuous key events eu.2.1 eu.2.2 := by
  dsimp only [emitUnhandled, UnhandledEmitTrace]
  by_cases h : rem ≤ 0
  · simp [h]
  simp only [h, ↓reduceIte]
  cases continuous with
  | false => simp [traceAdapter]
  | true =>
    simp only [↓reduceIte]
    cases hf : chs.find? (fun c => !c.closed ∧ c.key = key ∧ c.measureId = m) with
    | none => exact ⟨[], by simp, rfl, rfl, rfl⟩
    | some old =>
      by_cases hp : old.pendingAmt > 0
      · simp only [hp, ↓reduceIte]
        exact ⟨_, rfl, rfl, trivial, (adp.mergeLoci st.1 [(old.inLocus, old.pendingAmt), (loc, rem)]).2, rfl⟩
      · simp only [hp, ↓reduceIte]
        exact ⟨[], by simp, rfl, trivial, loc, trivial⟩

/-- Terminal effects of one token, including the trace if the resulting
    persistent streams are flushed now. Reuse takes the maximum pending span. -/
def TokenTerminalTrace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W L : Type}
    (adp : Adapter nM nC W L)
    (vr res : VerifiedRun cg (W × List (CallbackEvent nM nC L)) L)
    (t : Token nM nCV L) (avail amount : Rat) (key : UnhandledKey) : Prop :=
  let dt := clampNonneg avail
  (∃ events, res.world.2 = vr.world.2 ++ events ∧
    UnhandledEmitTrace vr.run.unhandledChs vr.run.nextChannelId
      vr.run.sourceTag t.measureId t.locus amount (fmin t.effSpan dt) t.isContinuous key
      events res.run.nextChannelId res.run.unhandledChs) ∧
  (vrFlushPersistentUnhandled (traceAdapter adp) res).world.2 =
    res.world.2 ++ flushUnhandledStepEvents res.run.sourceTag res.run.unhandledChs

private theorem terminal_trace {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W L : Type}
    (adp : Adapter nM nC W L)
    (vr res : VerifiedRun cg (W × List (CallbackEvent nM nC L)) L)
    (t : Token nM nCV L) (avail amount : Rat) (key : UnhandledKey)
    (he : (res.world, res.run.nextChannelId, res.run.unhandledChs) =
      emitUnhandled (traceAdapter adp) vr.world vr.run.nextChannelId vr.run.unhandledChs
        t.measureId (t.terminalDt avail) amount t.locus (if t.isContinuous then some key else none)
        vr.run.sourceTag) :
    TokenTerminalTrace adp vr res t avail amount key := by
  refine ⟨?_, (engine_flushPersistentUnhandled_firewall_and_trace
    adp ⟨vr.world.1, vr.run, vr.inv⟩ (traceAdapter adp) vr rfl adp res).2.1⟩
  have h := unhandledEmitTrace_exact adp vr.world vr.run.unhandledChs vr.run.nextChannelId
    vr.run.sourceTag t.measureId t.locus amount
    (clampNonneg avail) (fmin t.effSpan (clampNonneg avail)) t.isContinuous key
  dsimp only [Token.terminalDt] at he
  rw [← he] at h
  exact h

/-- Each measure conversion hop routes its own conversion loss to a terminal `OUT(NONE)` sink. For
continuous flows, the persistent stream records the smaller of the token's active span and the
available window without calling `outChannelOpen`, and its end-of-tick flush reports the longest pending
span contributed to that stream via `outChannelStream`. -/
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

/-- A stateless router sends its unallocated weight deficit, or the full token when the cycle dust
cutoff triggers, to the stream's terminal `OUT(NONE)` sink. Continuous feeds contribute their
active span clipped to the available window toward the duration reported at end-of-tick
`outChannelStream` flush. -/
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

/-- When a token arrives at a world-action node already recorded in its zero-time rejection
history, it is consumed without invoking a concept callback. Positive continuous measure allocates
or reuses that stream's persistent `OUT(NONE)` `REST` sink with its clipped active span without
calling `outChannelOpen`, while a positive impulse emits one logical discrete dissipation event
(`outChannelPulse`) for the positive spill amount with a fresh logical `ChannelId`, without calling
`outChannelOpen` or `outChannelClose`. -/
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

/-- After ready-token promotion and parallel-edge coalescing, a blocked `OUT` token takes priority
over the cycle dust cutoff and produces the same terminal `OUT(NONE)` trace as direct blocked
feeding. It removes the token without opening or stepping any concept channel. -/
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
  have hd : isCascadeTokenDeferred cg cfg defer tick vp.run t = false := by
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

/-- Both LIF decay leakage and dropping an unhandled or cycle-cutoff token increment the measure's
cumulative `unhandled` ledger column by the dissipated amount. -/
@[ogmr_prop lifecycle_firewall 40 "Unhandled Accounting on Leak and Drop"]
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

/-! ## 6. `resolvePoolLocus` `mergeLoci` Call Count (`0` vs `1`) -/

/-- Buffering inflows into a finite-bandwidth internal pipe appends raw weighted loci without
invoking any Adapter callback. A pipe with zero discharge invokes no merge callback. On a positive
discharge ($\Delta q > 0$), as well as on any pooled locus merge, zero or one positive-weight
entry requires no callback, whereas two or more positive-weight entries invoke `mergeLoci` once
with the list of positive weighted entries. -/
@[ogmr_prop adapter_locus 30 "N-ary mergeLoci Invocation Count"]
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
