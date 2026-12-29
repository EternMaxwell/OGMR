import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems
import OGMR.Runtime.Engine.TraceTheorems
import OGMR.Runtime.Engine.GlobalTheorems
import OGMR.Spec.Attr

/-!
  # OGMR.Runtime.Engine.UniversalLaws — Example-Independent Universal Runtime Semantics (v1.0.0)

  Proves universal runtime laws under the Control-Volume semantics of OGMR v1.0.0:
  1. `dt ≤ 0` continuous channel preservation (`vrCloseDrainedChannels` closes only empty discrete
     `OUT(concept)` channels via `outChannelClose(DEPLETED)`, preserves open continuous `OUT(concept)`
     channels, retires drained `OUT(NONE)` streams internally with zero callbacks when no active
     source remains, and preserves `OUT(NONE)` streams whenever any active source exists);
  2. `StreamKey` continuous channel reuse (zero reopen, `outLocus`/`hasCustomOutLocus` fiber
     preservation) and `matchSlot`/`matchSpill` isolation;
  3. `EXACT_SUBSTEP` head-token splitting and parallel-edge coalescing (`coalesceHeadTokens`);
  4. Stage-2 internal Skorokhod pipe piecewise discharge (`stepOneIntBufList`) and tick reset;
  5. Stage-3 keep-alive (including fuel-truncation keep-alive), dead-state flush, trickle
     protection, clean-charge accounting, and final decay dust removal;
  6. Contractive-cycle `quantumEpsilon` cutoff vs acyclic DAG tiny-slice preservation;
  7. `normalizeMatches` pairwise-ratio invariance, Stage-1 `IN` bandwidth-budget supply clamping
     and inflow accounting, and `LedgerMono` monotonicity.
-/

namespace OGMR
open scoped FieldOps

/-! ## 1. `dt = 0` Continuous Channel Preservation -/

private theorem closeUnhandledStep_timeFalse {nM : Nat} {W Locus : Type}
    (anyActive trunc : Bool)
    (us : List (UnhandledChState nM Locus)) (w : W) (acc : List (UnhandledChState nM Locus)) :
    us.foldl (closeUnhandledStep anyActive false trunc) (w, acc) =
      (w, acc ++ us.map (fun u =>
        if !u.closed && decide (u.pendingAmt = 0) && !anyActive then { u with closed := true } else u)) := by
  induction us generalizing acc with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldl_cons, List.map_cons, closeUnhandledStep, Bool.false_and, Bool.or_false]
    by_cases hcond : (!u.closed && decide (u.pendingAmt = 0) && !anyActive) = true
    · simp only [hcond, ↓reduceIte, ih, List.append_assoc, List.singleton_append]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ih, List.append_assoc, List.singleton_append]

private theorem closeDrainedOutStep_timeFalse_list {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat) (canFeedMore trunc : Bool)
    (cs : List (OutChState nM nC nCV Locus)) (w : W) (acc : List (OutChState nM nC nCV Locus)) :
    (cs.foldl (closeDrainedOutStep adp sourceTag canFeedMore false trunc) (w, acc)).2 =
      acc ++ cs.map (fun c =>
        if !c.closed && decide (c.q = 0) && c.streamKey.isNone then { c with closed := true } else c) := by
  induction cs generalizing w acc with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.map_cons, closeDrainedOutStep, Bool.false_and, Bool.or_false]
    by_cases hcond : (!c.closed && decide (c.q = 0) && c.streamKey.isNone) = true
    · simp only [hcond, ↓reduceIte, ih, List.append_assoc, List.singleton_append]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ih, List.append_assoc, List.singleton_append]

private theorem closeDrainedOutStep_timeFalse_trace {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat) (canFeedMore trunc : Bool)
    (cs : List (OutChState nM nC nCV Locus)) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (acc : List (OutChState nM nC nCV Locus)) :
    (cs.foldl (closeDrainedOutStep (traceAdapter adp) sourceTag canFeedMore false trunc) ((w, tr), acc)).1.2 =
      tr ++ cs.filterMap (fun c =>
        if !c.closed && decide (c.q = 0) && c.streamKey.isNone then
          some (.outChannelClose { channelId := c.channelId, measureId := c.measureId
                                 , conceptId := c.conceptId, reason := .depleted, params := c.params
                                 , inLocus := c.inLocus, outLocus := c.effOutLocus, sourceTag := sourceTag })
        else none) := by
  induction cs generalizing w tr acc with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    have hstep : closeDrainedOutStep (traceAdapter adp) sourceTag canFeedMore false trunc ((w, tr), acc) c =
        if !c.closed && decide (c.q = 0) && c.streamKey.isNone then
          let info : OutChannelCloseInfo nM nC Locus :=
            { channelId := c.channelId, measureId := c.measureId
            , conceptId := c.conceptId, reason := .depleted, params := c.params
            , inLocus := c.inLocus, outLocus := c.effOutLocus, sourceTag := sourceTag }
          ((adp.outChannelClose w info, tr ++ [.outChannelClose info]), acc ++ [{ c with closed := true }])
        else ((w, tr), acc ++ [c]) := by
      unfold closeDrainedOutStep
      simp only [Bool.false_and, Bool.or_false]
      split <;> rfl
    rw [hstep]
    by_cases hcond : (!c.closed && decide (c.q = 0) && c.streamKey.isNone) = true
    · simp only [hcond, ↓reduceIte]
      rw [ih]; simp [List.append_assoc]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih w tr (acc ++ [c])

private theorem closeDrainedOutStep_timeFalse_noop {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat) (canFeedMore trunc : Bool)
    (cs : List (OutChState nM nC nCV Locus))
    (hno : ∀ c ∈ cs, c.closed = false → c.streamKey.isSome = true ∨ c.q ≠ 0)
    (w : W) (acc : List (OutChState nM nC nCV Locus)) :
    cs.foldl (closeDrainedOutStep adp sourceTag canFeedMore false trunc) (w, acc) = (w, acc ++ cs) := by
  induction cs generalizing acc with
  | nil => simp
  | cons c rest ih =>
    have hc : (!c.closed && decide (c.q = 0) && c.streamKey.isNone) = false := by
      cases hcl : c.closed
      · rcases hno c (List.Mem.head _) hcl with hsome | hqne
        · cases hsk : c.streamKey with
          | none => rw [hsk] at hsome; cases hsome
          | some _ => simp
        · simp [hqne]
      · simp
    simp only [List.foldl_cons, closeDrainedOutStep, Bool.false_and, Bool.or_false,
               hc, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun x hx => hno x (List.Mem.tail _ hx)) (acc ++ [c]), List.append_assoc]; rfl

/-- On a zero-duration step ($\Delta\tau = 0$), Stage 3 closes only empty discrete `OUT(concept)`
channels via `outChannelClose(DEPLETED)`, protecting drained continuous `OUT(concept)` channels
from ordinary depletion closure so every open continuous `OUT(concept)` channel remains open and
unchanged. Empty persistent `OUT(NONE)` sinks emit no callbacks during Stage 3, remain preserved
whenever any active source exists (an open `IN` channel, a remaining open `OUT(concept)` channel
after discrete depletion closure, a non-empty internal pipe, activation fuel truncation, pending
tokens, a ready LIF node, or a charged leaking LIF accumulator), and retire internally when no
active source remains. If no open discrete
`OUT(concept)` channel is empty and an active source exists, Stage 3 closure is a no-op emitting no
callbacks. -/
@[ogmr_prop lifecycle_tick 30 "Zero-Duration Continuous Channel Preservation"]
theorem engine_dt_zero_preserves_channels {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (dt : Rat) (hdt : dt ≤ 0) (hitLimit : Bool) :
    let res := vrCloseDrainedChannels adp vr dt hitLimit
    let outAfter := vr.run.outChannels.map (fun c =>
      if !c.closed && decide (c.q = 0) && c.streamKey.isNone then { c with closed := true } else c)
    let anyActiveSource :=
      vr.run.inChannels.any (fun c => !c.closed) ||
      outAfter.any (fun c => !c.closed) ||
      vr.run.intBufs.any (fun b => b.q > 0) ||
      (hitLimit || !vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run) ||
      (List.finRange nCV).any (fun v =>
        match cg.nodes v with
        | .lif _ _ gamma => decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
        | _ => false)
    res.run.outChannels = outAfter ∧
    (∀ c ∈ vr.run.outChannels, c.streamKey.isSome = true → c ∈ res.run.outChannels) ∧
    res.run.unhandledChs = vr.run.unhandledChs.map (fun u =>
      if !u.closed && decide (u.pendingAmt = 0) && !anyActiveSource then { u with closed := true } else u) ∧
    (anyActiveSource = true → res.run.unhandledChs = vr.run.unhandledChs) ∧
    (let vrT : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus :=
       { world := (vr.world, []), run := vr.run, inv := vr.inv }
     (vrCloseDrainedChannels (traceAdapter adp) vrT dt hitLimit).world.2 =
       vr.run.outChannels.filterMap (fun c =>
         if !c.closed && decide (c.q = 0) && c.streamKey.isNone then
           some (.outChannelClose { channelId := c.channelId, measureId := c.measureId
                                  , conceptId := c.conceptId, reason := .depleted, params := c.params
                                  , inLocus := c.inLocus, outLocus := c.effOutLocus, sourceTag := vr.run.sourceTag })
         else none)) ∧
    ((∀ c ∈ vr.run.outChannels, c.closed = false → c.streamKey.isSome = true ∨ c.q ≠ 0) →
      anyActiveSource = true → res = vr) := by
  have hnotgt : ¬ (dt > 0) := Rat.not_lt.mpr hdt
  have hdecF : decide (dt > 0) = false := decide_eq_false hnotgt
  have hout : (vrCloseDrainedChannels adp vr dt hitLimit).run.outChannels =
      vr.run.outChannels.map (fun c =>
        if !c.closed && decide (c.q = 0) && c.streamKey.isNone then { c with closed := true } else c) := by
    unfold vrCloseDrainedChannels
    dsimp only
    rw [hdecF, closeDrainedOutStep_timeFalse_list]
    simp
  have hunh : (vrCloseDrainedChannels adp vr dt hitLimit).run.unhandledChs =
      vr.run.unhandledChs.map (fun (u : UnhandledChState nM Locus) =>
        if !u.closed && decide (u.pendingAmt = 0) &&
           !(vr.run.inChannels.any (fun c => !c.closed) ||
             (vr.run.outChannels.map (fun c =>
               if !c.closed && decide (c.q = 0) && c.streamKey.isNone then { c with closed := true } else c)).any (fun c => !c.closed) ||
             vr.run.intBufs.any (fun b => b.q > 0) ||
             (hitLimit || !vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run) ||
             (List.finRange nCV).any (fun v =>
               match cg.nodes v with
               | .lif _ _ gamma => decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
               | _ => false))
        then { u with closed := true } else u) := by
    unfold vrCloseDrainedChannels
    dsimp only
    rw [hdecF, closeUnhandledStep_timeFalse, closeDrainedOutStep_timeFalse_list]
    simp only [List.nil_append]
    rfl
  have hunh_act :
      (vr.run.inChannels.any (fun c => !c.closed) ||
       (vr.run.outChannels.map (fun c =>
         if !c.closed && decide (c.q = 0) && c.streamKey.isNone then { c with closed := true } else c)).any (fun c => !c.closed) ||
       vr.run.intBufs.any (fun b => b.q > 0) ||
       (hitLimit || !vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run) ||
       (List.finRange nCV).any (fun v =>
         match cg.nodes v with
         | .lif _ _ gamma => decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
         | _ => false)) = true →
      (vrCloseDrainedChannels adp vr dt hitLimit).run.unhandledChs = vr.run.unhandledChs := by
    intro hact
    rw [hunh, hact]
    simp
  dsimp only
  refine ⟨hout, ?_, hunh, hunh_act, ?_, ?_⟩
  · intro c hc hsome
    rw [hout, List.mem_map]
    refine ⟨c, hc, ?_⟩
    cases hsk : c.streamKey with
    | none => rw [hsk] at hsome; cases hsome
    | some _ => simp
  · unfold vrCloseDrainedChannels
    dsimp only
    rw [hdecF, closeUnhandledStep_timeFalse]
    simpa using closeDrainedOutStep_timeFalse_trace adp vr.run.sourceTag _ _ vr.run.outChannels vr.world [] []
  · intro hno hact
    have hunh_eq : (vrCloseDrainedChannels adp vr dt hitLimit).run.unhandledChs = vr.run.unhandledChs :=
      hunh_act hact
    have hout_eq : (vrCloseDrainedChannels adp vr dt hitLimit).run.outChannels = vr.run.outChannels := by
      unfold vrCloseDrainedChannels
      dsimp only
      rw [hdecF, closeDrainedOutStep_timeFalse_noop adp _ _ _ _ hno]
      simp
    apply VerifiedRun.ext
    · unfold vrCloseDrainedChannels
      dsimp only
      rw [hdecF, closeUnhandledStep_timeFalse, closeDrainedOutStep_timeFalse_noop adp _ _ _ _ hno]
    · have hrun : (vrCloseDrainedChannels adp vr dt hitLimit).run =
          { vr.run with
            outChannels := (vrCloseDrainedChannels adp vr dt hitLimit).run.outChannels
          , unhandledChs := (vrCloseDrainedChannels adp vr dt hitLimit).run.unhandledChs } := by
        unfold vrCloseDrainedChannels
        rfl
      rw [hrun, hout_eq, hunh_eq]

/-! ## 2. `StreamKey` Continuous Channel Reuse & `matchSlot` Isolation -/

/-- Continuous deliveries matching an open `OUT(concept)` channel's node, measure, and stream key
reuse that channel without emitting another `outChannelOpen` callback, adding to its buffer while
preserving its world-owned `outLocus`. Closed channels and channels with a different stream key
are never reused for another stream. Distinct match-slot indices ($i \ne j$) always produce
distinct downstream stream keys and terminal spill keys. -/
@[ogmr_prop adapter_channel_handle 20 "StreamKey Channel Reuse and Match-Slot Isolation"]
theorem engine_streamKey_reuse_and_matchSlot_isolation {nM nC nCV : Nat}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) :
    -- (1) Matching open continuous channel is reused with 0 `outChannelOpen` callbacks and preserved `outLocus`
    (∀ (w : W) (tr : List (CallbackEvent nM nC Locus)) (t : Token nM nCV Locus) (tickDt : Rat)
       (c : OutChState nM nC nCV Locus) (cs : List (OutChState nM nC nCV Locus)),
      t.isContinuous = true → c.closed = false →
      c.nodeId = t.targetNode → c.measureId = t.measureId → c.streamKey = some t.streamKey →
      ∃ w' tr' suf c',
        refillOutCh (traceAdapter adp) (w, tr) t tickDt (c :: cs) = some ((w', tr'), c' :: cs, c.channelId) ∧
        tr' = tr ++ suf ∧
        (∀ ev ∈ suf, ev.isOpen = false ∧ ev.isStep = false ∧ ev.isClose = false) ∧
        c'.channelId = c.channelId ∧ c'.q = c.q + t.amount ∧ c'.fedThisTick = true ∧ c'.closed = false ∧
        c'.outLocus = c.outLocus ∧ c'.hasCustomOutLocus = c.hasCustomOutLocus ∧
        (c.hasCustomOutLocus = true → c'.effOutLocus = c.effOutLocus)) ∧
    -- (2) Closed or mismatched-key head channel is skipped (cannot hijack a stream)
    (∀ (w : W) (t : Token nM nCV Locus) (tickDt : Rat)
       (c : OutChState nM nC nCV Locus) (cs : List (OutChState nM nC nCV Locus)),
      (c.closed = true ∨ c.streamKey ≠ some t.streamKey) →
      refillOutCh adp w t tickDt (c :: cs) =
        (refillOutCh adp w t tickDt cs).map (fun p => (p.1, c :: p.2.1, p.2.2))) ∧
    -- (3) Distinct match indices produce distinct `StreamKey.matchSlot` and `UnhandledKey.matchSpill`
    (∀ (cid : ChannelId) (v i j : Nat) (sk : StreamKey), i ≠ j →
      StreamKey.matchSlot cid sk i ≠ StreamKey.matchSlot cid sk j ∧
      UnhandledKey.matchSpill v i sk ≠ UnhandledKey.matchSpill v j sk) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w tr t tickDt c cs hcont hopen hnd hm hsk
    unfold refillOutCh
    have hcond : t.isContinuous = true ∧ (!c.closed) = true ∧ c.nodeId = t.targetNode ∧
                 c.measureId = t.measureId ∧ c.streamKey = some t.streamKey :=
      ⟨hcont, by simp [hopen], hnd, hm, hsk⟩
    rw [ite_eq_left hcond]
    let hadQ := decide (c.q > 0)
    let fb := if hadQ then c.inLocus else t.locus
    let exOpt := if hadQ then some (c.inLocus, c.q) else none
    have hpool : ∃ suf, (resolvePoolLocus (traceAdapter adp) (w, tr) fb exOpt (tokenWeightedLoci t 1)).1.2 = tr ++ suf ∧
        ∀ ev ∈ suf, ev.isOpen = false ∧ ev.isStep = false ∧ ev.isClose = false := by
      unfold resolvePoolLocus; dsimp only
      split
      · exact ⟨[], by simp, fun _ h => by cases h⟩
      · exact ⟨[], by simp, fun _ h => by cases h⟩
      · exact ⟨[.mergeLoci _], rfl, fun ev hev => by rw [List.mem_singleton] at hev; rw [hev]; exact ⟨rfl, rfl, rfl⟩⟩
    rcases hpool with ⟨suf, hsuf_eq, hsuf_ok⟩
    let pLoc := resolvePoolLocus (traceAdapter adp) (w, tr) fb exOpt (tokenWeightedLoci t 1)
    let availCand := clampNonneg (fmin t.remDt tickDt)
    let span := fmin t.effSpan availCand
    let c' : OutChState nM nC nCV Locus :=
      { c with q := c.q + t.amount
             , refScale := if c.q > 0 then fmax c.refScale t.refScale else t.refScale
             , inLocus := pLoc.2
             , fedThisTick := true
             , arrivals := recordArrival t.locus t.amount availCand span c.arrivals
             , availDt := fmax c.availDt availCand
             , activeSpan := if c.q > 0 then fmax c.activeSpan span else span
             , zeroHops := if c.q > 0 then max c.zeroHops t.zeroHops else t.zeroHops
             , zeroRejected := refillRejections c.q t.amount c.zeroRejected t.zeroRejected }
    refine ⟨pLoc.1.1, pLoc.1.2, suf, c', rfl, hsuf_eq, hsuf_ok, rfl, rfl, rfl, hopen, rfl, rfl,
            fun hcust => by simp [c', OutChState.effOutLocus, hcust]⟩
  · intro w t tickDt c cs hbad
    have hnot : ¬ (t.isContinuous = true ∧ (!c.closed) = true ∧ c.nodeId = t.targetNode ∧
                   c.measureId = t.measureId ∧ c.streamKey = some t.streamKey) := by
      intro h
      cases hbad with
      | inl hcl => rw [hcl] at h; simp at h
      | inr hne => exact hne h.2.2.2.2
    conv => lhs; unfold refillOutCh
    rw [ite_eq_right hnot]
  · intro cid v i j sk hne
    exact ⟨fun h => hne (by cases h; rfl), fun h => hne (by cases h; rfl)⟩

/-! ## 3. `EXACT_SUBSTEP` Parallel-Edge Coalescing & Head-Token Split Exactness -/

/-- Splitting a pending token into a leading slice of size $a_1 \in [0, a]$ assigns amount $a_1$
and remaining duration $\tau_0$ to the first piece (with continuous span $\tau_0$, or $0$ for an
impulse). When $a_1 = a$ no trailing remainder is emitted; otherwise the trailing piece carries
the remainder $a - a_1$ and unconsumed continuous active duration, conserving total measure. -/
@[ogmr_prop lifecycle_pipeline 40 "Substep Head-Token Splitting"]
theorem engine_splitHeadToken_exact {nM nCV : Nat} {Locus : Type}
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (amt1 tau0 remDt2 : Rat) (h0 : (0 : Rat) ≤ amt1) (hle : amt1 ≤ t.amount) :
    let t1 := splitHeadTokenFirst t amt1 tau0
    let tail := splitHeadTokenTail t ts amt1 remDt2
    t1.amount = amt1 ∧ t1.remDt = tau0 ∧ t1.spanDt = (if t.isContinuous then tau0 else 0) ∧
    (amt1 = t.amount → tail = ts) ∧
    (amt1 < t.amount →
      ∃ t2, tail = t2 :: ts ∧ t2.amount = t.amount - amt1 ∧ t2.remDt = remDt2 ∧
        t2.spanDt = t.tailSpan remDt2 ∧ t1.amount + t2.amount = t.amount) := by
  have hcl : fclamp amt1 0 t.amount = amt1 := by
    unfold fclamp
    rw [fmax_eq_right (α := Rat) h0, fmin_eq_right (α := Rat) hle]
  dsimp only [splitHeadTokenFirst, splitHeadTokenTail]
  rw [hcl]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro heq; subst heq
    have hz : t.amount - t.amount = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    simp [hz]
  · intro hlt
    have hpos : (0 : Rat) < t.amount - amt1 := by
      have h1 := (Rat.add_lt_add_left (c := -amt1)).mpr hlt
      rw [Rat.add_comm (-amt1), Rat.add_neg_cancel, Rat.add_comm (-amt1), ← Rat.sub_eq_add_neg] at h1
      exact h1
    have hnz : t.amount - amt1 ≠ 0 := Rat.ne_of_gt hpos
    simp only [hnz, ↓reduceIte]
    refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
    rw [Rat.add_comm amt1, r_sub_add_cancel]

/-- Coalescing compatible parallel-edge pending tokens preserves target node, measure, and
continuous-versus-impulse kind, sums all merged amounts, and takes the maximum remaining time and
active span across the merged tokens. Continuous LIF inputs coalesce only when they share both
active-window endpoints and agree on whether their rejection histories are empty. -/
@[ogmr_prop lifecycle_pipeline 50 "Parallel-Edge Token Coalescing"]
theorem engine_coalesceHeadTokens_exact {nM nC nCV : Nat} {Locus : Type} [DecidableEq Locus]
    (cg : CoreGraph nM nC nCV) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) :
    let res := coalesceHeadTokens cg t ts
    let matched := (splitCoalesce (canCoalesceToken cg t) ts).1
    res.1.targetNode = t.targetNode ∧
    res.1.measureId = t.measureId ∧
    res.1.isContinuous = t.isContinuous ∧
    res.1.amount = t.amount + matched.foldl (fun acc x => acc + x.amount) 0 ∧
    res.1.remDt = matched.foldl (fun a x => fmax a x.remDt) t.remDt ∧
    res.1.spanDt = matched.foldl (fun a x => fmax a x.spanDt) t.spanDt := by
  dsimp only [coalesceHeadTokens]
  cases hm : (splitCoalesce (canCoalesceToken cg t) ts).1 with
  | nil => simp [Rat.add_zero]
  | cons m1 ms1 => simp

private theorem splitCoalesce_matched {nM nCV : Nat} {Locus : Type}
    (pred : Token nM nCV Locus → Bool) (ts : List (Token nM nCV Locus)) :
    (splitCoalesce pred ts).1 = ts.filter pred := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    simp only [splitCoalesce, List.filter_cons]
    cases pred x <;> simp [ih]

/-- At a world-action node, parallel tokens coalesce only when they lie on the same side of the
cycle hop-count threshold ($\ge |V|$), keeping acyclic tokens exempt from the cycle dust cutoff.
The merged token takes the maximum reference scale over all coalesced entries, leaving the
reference scale unchanged whenever parallel shares carry the same scale. -/
@[ogmr_prop lifecycle_pipeline 51 "OUT Coalescing Cycle Boundary and Scale"]
theorem engine_worldOut_coalesce_dust {nM nC nCV : Nat} {Locus : Type} [DecidableEq Locus]
    (cg : CoreGraph nM nC nCV) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (hout : (cg.nodes t.targetNode).isWorldOut = true) :
    let head := (coalesceHeadTokens cg t ts).1
    let matched := ts.filter (canCoalesceToken cg t)
    (∀ x ∈ matched, x.zeroHops < nCV ↔ t.zeroHops < nCV) ∧
    (t.zeroHops < nCV → head.zeroHops < nCV) ∧
    head.refScale = matched.foldl (fun a x => fmax a x.refScale) t.refScale ∧
    (∀ r : Rat, t.refScale = r → (∀ x ∈ matched, x.refScale = r) → head.refScale = r) := by
  let matched := ts.filter (canCoalesceToken cg t)
  have hfields :
      (coalesceHeadTokens cg t ts).1.zeroHops = matched.foldl (fun a x => max a x.zeroHops) t.zeroHops ∧
      (coalesceHeadTokens cg t ts).1.refScale = matched.foldl (fun a x => fmax a x.refScale) t.refScale := by
    dsimp only [coalesceHeadTokens, matched]
    rw [splitCoalesce_matched]
    cases ts.filter (canCoalesceToken cg t) <;> exact ⟨rfl, rfl⟩
  have hside : ∀ x ∈ matched, x.zeroHops < nCV ↔ t.zeroHops < nCV := by
    intro x hx
    have hcan := (List.mem_filter.mp hx).2
    cases hnode : cg.nodes t.targetNode with
    | router | lif => simp [hnode, CoreNode.isWorldOut] at hout
    | worldOut =>
      simp only [canCoalesceToken, hnode, Bool.and_eq_true, decide_eq_true_eq] at hcan
      obtain ⟨_, _, _, _, _, _, _, hcut⟩ := hcan
      simp only [← Nat.not_le, ← decide_eq_false_iff_not, hcut]
  refine ⟨hside, ?_, hfields.2, ?_⟩
  · intro ht
    rw [hfields.1]
    refine List.foldlRecOn (motive := fun z => z < nCV) matched _ ht ?_
    intro a ha x hx
    exact Nat.max_lt.mpr ⟨ha, (hside x hx).mpr ht⟩
  · intro r ht hm
    rw [hfields.2]
    refine List.foldlRecOn (motive := fun a => a = r) matched _ ht ?_
    intro a ha x hx
    rw [ha, hm x hx]
    exact fmax_eq_right (α := Rat) Rat.le_refl

/-! ## 4. Stage-2 Internal Pipe Law -/

/-- Each finite-bandwidth internal pipe integrates carried backlog and new arrivals over successive
constant-rate intervals (exact Skorokhod refill-then-slice), splitting discharge at any backlog
drain boundary. On positive discharge it resolves its pooled locus once, emits the scheduled
pieces, debits the pipe buffer, and clears the tick's arrival list; on tick reset, only pipes with
prior positive backlog receive a full-tick drain window. -/
@[ogmr_prop lifecycle_pipeline 20 "Stage-2 Internal Pipe Slicing Law"]
theorem engine_stepOneIntBuf_exact_law {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (b : IntBuf nM nCV Locus) (rest : List (IntBuf nM nCV Locus))
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) :
    let dq := b.q * pipeVolume (pipeSchedule b)
    let q' := b.q - dq
    let res := stepOneIntBufList adp w b.edgeId (b :: rest)
    let rawPool := if b.pendingLoci.isEmpty then [(b.locus, b.q)] else b.pendingLoci
    let posPool := rawPool.filter (fun p => decide (p.2 > 0))
    let pLoc := resolvePoolLocus adp w b.locus none posPool
    (dq = 0 → res = (w, { b with q := q', arrivals := [], availDt := 0 } :: rest, [])) ∧
    (dq ≠ 0 →
      res = (pLoc.1,
             { b with q := q', locus := pLoc.2, pendingLoci := if q' > 0 then [(pLoc.2, q')] else [],
                      arrivals := [], availDt := 0 } :: rest,
             (pipeSchedule b).map (pipeToken b pLoc.2))) ∧
    (∀ ib ∈ (vrResetTickFlags vr tickDt).run.intBufs,
      (ib.q ≤ 0 → ib.availDt = 0) ∧ (ib.q > 0 → ib.availDt = tickDt)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; unfold stepOneIntBufList; simp [h]
  · intro h; unfold stepOneIntBufList; simp [h, resolvePoolLocus, List.filter_filter]
  · intro ib hib
    unfold vrResetTickFlags at hib; dsimp only at hib
    rw [List.mem_map] at hib
    rcases hib with ⟨b0, _, rfl⟩
    refine ⟨?_, ?_⟩
    · intro hle
      have hnot : ¬ (b0.q > 0) := Rat.not_lt.mpr hle
      simp [hnot]
    · intro hgt
      simp [hgt]

/-! ## 5. Stage-3 Keep-Alive (Fuel-Truncation Safe), Dead-State Flush & Trickle Protection -/

/-- During the final Stage 3 liveness check (after drained channel closure and empty `OUT(NONE)`
sink retirement), whenever any keep-alive condition holds (an already-cancelled status, any open
channel, non-empty internal pipe, leaking charged accumulator, or pending tokens and ready LIF
nodes left after `ACTIVATION_LIMIT_HIT` fuel truncation), the liveness check makes no further state
changes (keeping an active Execution active). Once all keep-alive conditions clear on an active
Execution, this final check flushes any remaining non-leaking dead-state accumulators to
`OUT(NONE)` and transitions to `FINISHED` with all channels closed, all accumulators at zero, and
`held = 0`. -/
@[ogmr_prop lifecycle_termination 10 "Stage-3 Keep-Alive and Dead-State Flush"]
theorem engine_stage3_keepAlive_and_flush {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    let isCancelled := decide (vr.run.status = .cancelled)
    let hasOpenIn := vr.run.inChannels.any (fun c => !c.closed)
    let hasOpenOut := vr.run.outChannels.any (fun c => !c.closed)
    let hasOpenUnh := vr.run.unhandledChs.any (fun c => !c.closed)
    let hasIntBuf := vr.run.intBufs.any (fun b => b.q > 0)
    let hasPending := !vr.run.pendingTokens.isEmpty
    let hasReadyLif := hasReadyLifNode cg vr.run
    let hasLeaking := (List.finRange nCV).any (fun v =>
      match cg.nodes v with
      | .lif _ _ gamma => decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
      | _ => false)
    let keepAlive := isCancelled || hasOpenIn || hasOpenOut || hasOpenUnh || hasIntBuf || hasPending || hasReadyLif || hasLeaking
    (keepAlive = true → vrCheckTerminationAndFlush adp vr = vr) ∧
    (vr.run.status = .active → keepAlive = false →
      let res := vrCheckTerminationAndFlush adp vr
      res.run.status = .finished ∧
      AllBoundaryClosed res.run ∧
      (∀ m : Fin nM, physicalHeld cg res.run m = 0) ∧
      (∀ v : Fin nCV, res.run.nodeAcc v = 0)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hk
    unfold vrCheckTerminationAndFlush; dsimp only
    split
    · rfl
    · rename_i hnot; exact False.elim (hnot hk)
  · intro hact hnk
    have hfin : (vrCheckTerminationAndFlush adp vr).run.status = .finished := by
      unfold vrCheckTerminationAndFlush; dsimp only
      split
      · rename_i hyes; exact False.elim (by cases (hnk.symm.trans hyes))
      · rfl
    have hcl := engine_finished_all_closed adp vr hact hfin
    have hzero := engine_finished_zero_held adp vr hact hfin
    refine ⟨hfin, hcl, fun m => (hzero m).1, ?_⟩
    intro v
    have hheld0 := (hzero (cg.nodes v).measure).1
    have hnn := (vrCheckTerminationAndFlush adp vr).inv.2.1
    have hsum0 : sumNodesAcc cg (vrCheckTerminationAndFlush adp vr).run.nodeAcc (cg.nodes v).measure = 0 := by
      unfold physicalHeld at hheld0
      have hN : (0 : Rat) ≤ sumNodesAcc cg (vrCheckTerminationAndFlush adp vr).run.nodeAcc (cg.nodes v).measure :=
        foldl_ite_nonneg _ _ _ (fun u _ => (hnn.1 u).1)
      have hI : (0 : Rat) ≤ sumIntBufs (vrCheckTerminationAndFlush adp vr).run.intBufs (cg.nodes v).measure :=
        foldl_ite_nonneg _ _ _ hnn.2.1
      have hO : (0 : Rat) ≤ sumOutBufs (vrCheckTerminationAndFlush adp vr).run.outChannels (cg.nodes v).measure :=
        foldl_ite_nonneg _ _ _ hnn.2.2.1
      have hT : (0 : Rat) ≤ sumTokens (vrCheckTerminationAndFlush adp vr).run.pendingTokens (cg.nodes v).measure :=
        foldl_ite_nonneg _ _ _ hnn.2.2.2.1
      have hRest : (0 : Rat) ≤ sumIntBufs (vrCheckTerminationAndFlush adp vr).run.intBufs (cg.nodes v).measure +
                               sumOutBufs (vrCheckTerminationAndFlush adp vr).run.outChannels (cg.nodes v).measure +
                               sumTokens (vrCheckTerminationAndFlush adp vr).run.pendingTokens (cg.nodes v).measure :=
        r_add_nonneg (r_add_nonneg hI hO) hT
      have hNle : sumNodesAcc cg (vrCheckTerminationAndFlush adp vr).run.nodeAcc (cg.nodes v).measure ≤ 0 := by
        have hsum_eq : sumNodesAcc cg (vrCheckTerminationAndFlush adp vr).run.nodeAcc (cg.nodes v).measure +
                       (sumIntBufs (vrCheckTerminationAndFlush adp vr).run.intBufs (cg.nodes v).measure +
                        sumOutBufs (vrCheckTerminationAndFlush adp vr).run.outChannels (cg.nodes v).measure +
                        sumTokens (vrCheckTerminationAndFlush adp vr).run.pendingTokens (cg.nodes v).measure) = 0 := by
          have hre : ∀ a b c d : Rat, a + (b + c + d) = ((a + b) + c) + d := fun a b c d => by
            rw [Rat.add_assoc a b c, Rat.add_assoc a (b + c) d]
          rw [hre]
          exact hheld0
        have h1 := (Rat.add_le_add_left (c := sumNodesAcc cg (vrCheckTerminationAndFlush adp vr).run.nodeAcc (cg.nodes v).measure)).mpr hRest
        rw [Rat.add_zero, hsum_eq] at h1
        exact h1
      exact Rat.le_antisymm hNle hN
    have hv_le : (vrCheckTerminationAndFlush adp vr).run.nodeAcc v ≤
        sumNodesAcc cg (vrCheckTerminationAndFlush adp vr).run.nodeAcc (cg.nodes v).measure := by
      unfold sumNodesAcc
      have hmem_le : ∀ (ls : List (Fin nCV)), v ∈ ls →
          (vrCheckTerminationAndFlush adp vr).run.nodeAcc v ≤
          ls.foldl (fun acc u => if (cg.nodes u).measure = (cg.nodes v).measure then acc + (vrCheckTerminationAndFlush adp vr).run.nodeAcc u else acc) 0 := by
        intro ls; induction ls with
        | nil => intro h; cases h
        | cons u us ih =>
          intro hm
          simp only [List.foldl_cons]
          rw [foldl_ite_add_shift]
          have hrest0 : (0 : Rat) ≤ us.foldl (fun acc x => if (cg.nodes x).measure = (cg.nodes v).measure then acc + (vrCheckTerminationAndFlush adp vr).run.nodeAcc x else acc) 0 :=
            foldl_ite_nonneg _ _ _ (fun x _ => (hnn.1 x).1)
          cases hm with
          | head =>
            simp only [↓reduceIte, Rat.zero_add]
            have h1 := (Rat.add_le_add_left (c := (vrCheckTerminationAndFlush adp vr).run.nodeAcc v)).mpr hrest0
            rwa [Rat.add_zero] at h1
          | tail _ hmt =>
            have hih := ih hmt
            have hhead0 : (0 : Rat) ≤ (if (cg.nodes u).measure = (cg.nodes v).measure then (0 : Rat) + (vrCheckTerminationAndFlush adp vr).run.nodeAcc u else 0) := by
              split
              · rw [Rat.zero_add]; exact (hnn.1 u).1
              · exact Rat.le_refl
            have h1 := add_le_add (α := Rat) hhead0 hih
            change (0 : Rat) + (vrCheckTerminationAndFlush adp vr).run.nodeAcc v ≤
                   (if (cg.nodes u).measure = (cg.nodes v).measure then (0 : Rat) + (vrCheckTerminationAndFlush adp vr).run.nodeAcc u else 0) +
                   us.foldl (fun acc x => if (cg.nodes x).measure = (cg.nodes v).measure then acc + (vrCheckTerminationAndFlush adp vr).run.nodeAcc x else acc) 0 at h1
            rwa [Rat.zero_add] at h1
      exact hmem_le (List.finRange nCV) (List.mem_finRange v)
    rw [hsum0] at hv_le
    exact Rat.le_antisymm hv_le ((hnn.1 v).1)

/-- Across a positive decay interval, a subthreshold leaky LIF accumulator with live upstream
supply applies the decay-model loss even when its charge lies below the relative dust cutoff. When
no live upstream supply remains and a positive relative cutoff is configured, any decayed
remainder below the cutoff flushes to zero, updating the node's decay clock in both cases. -/
@[ogmr_prop lifecycle_termination 20 "Sub-Epsilon LIF Protection Under Live Upstream"]
theorem engine_lif_trickle_protection_exact {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (dTau : Rat) (useRemaining : Bool) (cur : VerifiedRun cg W Locus) (v : Fin nCV)
    (m : Fin nM) (theta gamma : Rat) (hnode : cg.nodes v = .lif m theta gamma)
    (hactive : gamma > 0 ∧ cur.run.nodeAcc v > 0 ∧ cur.run.nodeAcc v < theta)
    (hdt : 0 < (if useRemaining then clampNonneg (dTau - cur.run.nodeDecayedDt v) else dTau)) :
    let effDt := if useRemaining then clampNonneg (dTau - cur.run.nodeDecayedDt v) else dTau
    let curA := cur.run.nodeAcc v
    let rawDelta := (1 - fclamp (cfg.decayModel.eval gamma effDt).1 0 1) * curA
    let qEps := clampNonneg cfg.quantumEpsilon
    let afterLeak := fun delta =>
      let leaked := vrLeakNode adp cur v delta effDt true
      vrSetNodeDecayedDt leaked (fun u => if u = v then dTau else leaked.run.nodeDecayedDt u)
    (upstreamLiveFor cg cur.run v = true →
      decayVisit adp cfg dTau useRemaining cur v = afterLeak rawDelta) ∧
    (upstreamLiveFor cg cur.run v = false → qEps > 0 → curA - rawDelta < qEps * theta →
      decayVisit adp cfg dTau useRemaining cur v = afterLeak curA) := by
  dsimp only
  unfold decayVisit
  simp only [Rat.not_le.mpr hdt, hnode, hactive, ↓reduceIte]
  constructor
  · intro hlive
    simp [hlive]
  · intro hdead hq hrem
    simp [hdead, hq, hrem]

/-- Every positive LIF firing strictly decreases a positive clean-charge balance at the firing node
(clamping to zero when the pulse exceeds that balance). -/
@[ogmr_prop lifecycle_termination 34 "Local Clean Charge at the Firing Node"]
theorem engine_clean_firing_progress {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} (adp : Adapter nM nC W L) (vr : VerifiedRun cg W L)
    (v : Fin nCV) (amt dt : Rat) (loc : L) (es : List (CoreEdge nCV))
    (ha : 0 < amt) (hle : amt ≤ vr.run.nodeAcc v) (hc : 0 < vr.run.nodeCleanAcc v) :
    (vrFireFromNode adp vr v amt dt loc es ⟨Rat.le_of_lt ha, hle⟩).run.nodeCleanAcc v <
      vr.run.nodeCleanAcc v := by
  simp only [vrFireFromNode, ↓reduceIte]
  by_cases hp : 0 ≤ vr.run.nodeCleanAcc v - amt
  · rw [clampNonneg_of_nonneg hp, r_sub_eq_add_neg]
    have hneg := Rat.neg_lt_neg ha
    simpa only [Rat.neg_zero, Rat.add_zero] using
      (Rat.add_lt_add_left (c := vr.run.nodeCleanAcc v)).mpr hneg
  · rw [clampNonneg_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hp))]
    exact hc

/-- Clean charge held by all LIF accumulators and eligible pending tokens of one measure. -/
def totalCleanCharge {nM nC nCV : Nat} {L : Type} (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV L) (m : Fin nM) : Rat :=
  sumNodesAcc cg r.nodeCleanAcc m +
    sumTokens (r.pendingTokens.filter (fun t => t.cleanCredit && t.zeroRejected.isEmpty)) m

private def cleanTokens {nM nCV : Nat} {L : Type} (ts : List (Token nM nCV L)) (m : Fin nM) :=
  sumTokens (ts.filter (fun t => t.cleanCredit && t.zeroRejected.isEmpty)) m

private theorem cleanTokens_cons {nM nCV : Nat} {L : Type}
    (t : Token nM nCV L) (ts : List (Token nM nCV L)) (m : Fin nM) :
    cleanTokens (t :: ts) m = cleanTokens ts m +
      (if (t.cleanCredit && t.zeroRejected.isEmpty) ∧ t.measureId = m then t.amount else 0) := by
  unfold cleanTokens
  rw [List.filter_cons]
  by_cases h : (t.cleanCredit && t.zeroRejected.isEmpty) = true <;>
    simp [h, sumTokens_cons, Rat.zero_add, Rat.add_comm]

private theorem routeAllocated_clean {nM nC nCV : Nat} {W L : Type}
    (adp : Adapter nM nC W L) (w : W) (m0 : Fin nM) (loc : L) (ic : Bool)
    (sk : StreamKey) (dt : Rat) (al : List (CoreEdge nCV × Rat))
    (bs : List (IntBuf nM nCV L)) (ts : List (Token nM nCV L))
    (zh : Nat) (ref : Rat) (zr : List (ZeroVisit nCV L)) (span : Option Rat) (credit : Bool)
    (hn : ∀ p ∈ al, (0 : Rat) ≤ p.2) :
    let out := (routeAllocated adp w m0 loc ic sk dt al bs ts zh ref zr span credit).2.2
    (∃ added, out = added ++ ts ∧ ∀ t ∈ added, t.cleanCredit = (credit && zr.isEmpty)) ∧
    ∀ m, cleanTokens out m ≤ cleanTokens ts m +
      (if credit ∧ m0 = m then al.foldl (fun a p => a + p.2) 0 else 0) := by
  induction al generalizing w bs ts with
  | nil => exact ⟨⟨[], rfl, by simp⟩, fun m => by simp [routeAllocated, Rat.add_zero]⟩
  | cons p ps ih =>
    obtain ⟨e, s⟩ := p
    have hs : 0 ≤ s := hn _ (.head _)
    have hp : ∀ p ∈ ps, (0 : Rat) ≤ p.2 := fun p h => hn p (.tail _ h)
    simp only [routeAllocated, List.foldl_cons, Rat.zero_add]
    rw [foldl_add_shift (fun p : CoreEdge nCV × Rat => p.2) ps s]
    split
    · rename_i h
      rw [h, Rat.zero_add]
      exact ih w bs ts hp
    cases e.bandwidth with
    | finite b =>
      have skip (w' : W) (bs' : List (IntBuf nM nCV L)) :=
        (ih w' bs' ts hp)
      cases addToIntBuf adp w e.edgeId m0 s loc dt (arrivalSpan ic dt span) bs with
      | none | some _ =>
        refine ⟨(skip _ _).1, fun m => Rat.le_trans ((skip _ _).2 m) ?_⟩
        split <;> grind
    | infinite =>
      let x : Token nM nCV L :=
        { targetNode := e.toNode, measureId := m0, amount := s, refScale := ref, locus := loc
          isContinuous := ic, streamKey := sk, remDt := dt, spanDt := span.getD (continuousSpan ic dt)
          zeroHops := zh, zeroRejected := zr, cleanCredit := credit && zr.isEmpty }
      obtain ⟨⟨added, heq, hall⟩, hbound⟩ := ih w bs (x :: ts) hp
      refine ⟨⟨added ++ [x], heq.trans (by simp), ?_⟩, fun m => Rat.le_trans (hbound m) ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact hall t h
        · rw [List.mem_singleton.mp h]
      · rw [cleanTokens_cons]
        dsimp only [x]
        grind

private theorem allocate_clean_bound {nM nC nCV : Nat} {W L : Type}
    (adp : Adapter nM nC W L) (w : W) (m0 : Fin nM) (loc : L) (ic : Bool)
    (sk : StreamKey) (dt : Rat) (es : List (CoreEdge nCV)) (amt : Rat)
    (bs : List (IntBuf nM nCV L)) (ts : List (Token nM nCV L))
    (zh : Nat) (ref : Rat) (zr : List (ZeroVisit nCV L)) (span : Option Rat) (credit : Bool)
    (hn : 0 ≤ amt) :
    let out := (routeAllocated adp w m0 loc ic sk dt (allocateEdges es amt).1 bs ts zh ref zr span credit).2.2
    (∃ added, out = added ++ ts ∧ ∀ t ∈ added, t.cleanCredit = (credit && zr.isEmpty)) ∧
    ∀ m, cleanTokens out m ≤ cleanTokens ts m + (if credit ∧ m0 = m then amt else 0) := by
  have hal := allocateEdges_nonneg es hn
  obtain ⟨hprefix, hbound⟩ := routeAllocated_clean adp w m0 loc ic sk dt _ bs ts zh ref zr span credit hal.1
  refine ⟨hprefix, fun m => Rat.le_trans (hbound m) (Rat.add_le_add_left.mpr ?_)⟩
  split
  · have h := allocateEdges_sum es amt
    have hrem := hal.2
    grind
  · exact Rat.le_refl

private theorem clean_debit {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    (acc : Fin nCV → Rat) (v : Fin nCV) (amt : Rat) (m : Fin nM) :
    sumNodesAcc cg (fun u => if u = v then clampNonneg (acc u - amt) else acc u) m =
      sumNodesAcc cg acc m + (if (cg.nodes v).measure = m then clampNonneg (acc v - amt) - acc v else 0) := by
  rw [← sumNodesAcc_update]
  congr 1
  funext u
  split
  · subst u; rw [Rat.add_comm, r_sub_add_cancel]
  · rfl

/-- LIF firing never increases total clean charge on any measure, strips clean credit from emitted
tokens whenever the pulse exceeds the node's clean balance, and strictly decreases total clean
charge on mixed fresh-and-rejected pulses. -/
@[ogmr_prop lifecycle_termination 38 "Global Clean Charge Across LIF Firing"]
theorem engine_fire_totalCleanCharge {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} (adp : Adapter nM nC W L) (vr : VerifiedRun cg W L)
    (v : Fin nCV) (amt dt : Rat) (loc : L) (es : List (CoreEdge nCV))
    (ha : 0 ≤ amt ∧ amt ≤ vr.run.nodeAcc v) :
    let r := (vrFireFromNode adp vr v amt dt loc es ha).run
    let m0 := (cg.nodes v).measure
    (∀ m, totalCleanCharge cg r m ≤ totalCleanCharge cg vr.run m) ∧
    (0 < vr.run.nodeCleanAcc v → vr.run.nodeCleanAcc v < amt →
      totalCleanCharge cg r m0 < totalCleanCharge cg vr.run m0) ∧
    (vr.run.nodeCleanAcc v < amt → ∃ added, r.pendingTokens = added ++ vr.run.pendingTokens ∧
      ∀ t ∈ added, t.cleanCredit = false) := by
  let zr := if vr.run.nodeCleanAcc v > 0 then [] else vr.run.nodeZeroRejected v
  let credit := decide (vr.run.nodeCleanAcc v ≥ amt) && zr.isEmpty
  obtain ⟨⟨added, heq, hall⟩, hbound⟩ := allocate_clean_bound adp vr.world (cg.nodes v).measure
    loc false (.lifPulse v.val) dt es amt vr.run.intBufs vr.run.pendingTokens 0 amt zr none credit ha.1
  have hc := (vr.inv.2.1.1 v).2.1
  have short (h : vr.run.nodeCleanAcc v < amt) : credit = false := by
    simp [credit, show ¬ vr.run.nodeCleanAcc v ≥ amt from Rat.not_le.mpr h]
  dsimp only [totalCleanCharge, vrFireFromNode]
  refine ⟨?_, ?_, ?_⟩
  · intro m
    rw [clean_debit]
    apply Rat.le_trans (Rat.add_le_add_left.mpr (hbound m))
    change _ ≤ _ + cleanTokens vr.run.pendingTokens m
    by_cases h : amt ≤ vr.run.nodeCleanAcc v
    · rw [clampNonneg_of_nonneg (r_sub_nonneg h)]
      grind
    · have hneg : vr.run.nodeCleanAcc v - amt ≤ 0 := by grind
      rw [clampNonneg_of_nonpos hneg, short (Rat.not_le.mp h)]
      grind
  · intro hp h
    have hneg : vr.run.nodeCleanAcc v - amt ≤ 0 := by grind
    rw [clean_debit, clampNonneg_of_nonpos hneg]
    have hb := hbound (cg.nodes v).measure
    rw [short h] at hb
    change _ + cleanTokens _ _ < _ + cleanTokens vr.run.pendingTokens _
    grind
  · intro h
    exact ⟨added, heq, fun t ht => by rw [hall t ht, short h]; rfl⟩

/-- Routing a token through a stateless router never increases total clean charge on any measure
across edge splits, finite-bandwidth pipes, or cycle dust cutoffs. -/
@[ogmr_prop lifecycle_termination 39 "Clean Charge Through Routers"]
theorem engine_route_totalCleanCharge {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} (adp : Adapter nM nC W L) (vr : VerifiedRun cg W L)
    (dt eps : Rat) (ht : ∃ t ts, vr.run.pendingTokens = t :: ts) (m : Fin nM) :
    totalCleanCharge cg (vrRouteHeadInternal adp vr dt eps ht).run m ≤
      totalCleanCharge cg vr.run m := by
  unfold vrRouteHeadInternal
  split
  · rename_i h; obtain ⟨_, _, he⟩ := ht; rw [he] at h; cases h
  · rename_i t ts h
    have hn := vr.inv.2.1.2.2.2.1 t (by rw [h]; exact .head _)
    have hinput := congrArg (fun xs => cleanTokens xs m) h
    rw [cleanTokens_cons] at hinput
    dsimp only
    split
    · change _ + cleanTokens ts m ≤ _ + cleanTokens vr.run.pendingTokens m
      rw [hinput]
      apply Rat.add_le_add_left.mpr
      split <;> grind
    · change _ + cleanTokens _ m ≤ _ + cleanTokens vr.run.pendingTokens m
      rw [hinput]
      exact Rat.add_le_add_left.mpr ((allocate_clean_bound adp vr.world t.measureId t.locus
        t.isContinuous t.streamKey dt (coreOutEdges cg t.targetNode) t.amount vr.run.intBufs
        ts (t.zeroHops + 1) t.refScale t.zeroRejected (some (fmin t.spanDt dt))
        (t.cleanCredit && t.zeroRejected.isEmpty) hn).2 m)

/-- Integrating a token into a LIF accumulator never increases total clean charge on any measure,
and a token without clean credit leaves all clean balances unchanged. -/
@[ogmr_prop lifecycle_termination 40 "Clean Charge Through LIF Integration"]
theorem engine_accumulate_totalCleanCharge {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} [DecidableEq L] (adp : Adapter nM nC W L) (decay : DecayModel)
    (vr : VerifiedRun cg W L) (gamma : Rat) (t : Token nM nCV L) (ts : List (Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (hm : t.measureId = (cg.nodes t.targetNode).measure) :
    let r := (vrAccumulateHeadToNode adp decay vr gamma ⟨t, ts, ht, hm⟩).run
    (∀ m, totalCleanCharge cg r m ≤ totalCleanCharge cg vr.run m) ∧
    (t.cleanCredit = false → r.nodeCleanAcc = vr.run.nodeCleanAcc) := by
  unfold vrAccumulateHeadToNode
  split
  · rename_i h; rw [ht] at h; cases h
  · rename_i t' ts' h; rw [ht] at h; cases h
    dsimp only
    refine ⟨fun m => ?_, ?_⟩
    · let beta := if t.isContinuous && decide (gamma > 0) && decide (t.effSpan > 0) then
          fclamp (decay.eval gamma t.effSpan).2 0 1 else 1
      have hb : beta ≤ 1 := by
        unfold beta; split
        · exact (r_fclamp_bounds (show (0 : Rat) ≤ 1 by decide +kernel)).2
        · exact Rat.le_refl
      have hn := vr.inv.2.1.2.2.2.1 t (by rw [ht]; exact .head _)
      have hk : beta * t.amount ≤ 1 * t.amount := mul_le_mul_of_nonneg_right (α := Rat) hb hn
      rw [Rat.one_mul] at hk
      change sumNodesAcc cg (fun u => if u = t.targetNode ∧ (t.cleanCredit && t.zeroRejected.isEmpty)
        then vr.run.nodeCleanAcc u + beta * t.amount else vr.run.nodeCleanAcc u) m + cleanTokens ts m ≤
        sumNodesAcc cg vr.run.nodeCleanAcc m + cleanTokens vr.run.pendingTokens m
      rw [ht, cleanTokens_cons, hm]
      by_cases hc : (t.cleanCredit && t.zeroRejected.isEmpty) = true
      · simp only [hc, and_true, true_and, sumNodesAcc_update]
        split <;> grind
      · simp [hc, Rat.add_zero]
    · intro hc; simp [hc]

/-- When combining two positive inflows into a LIF accumulator, the merged rejection history is the
exact union of both inputs' histories (whereas continuous `OUT` channel refill clears rejection
history whenever either contribution has an empty rejection history, permitting another attempt). -/
@[ogmr_prop lifecycle_termination 36 "Union of Rejection Histories"]
theorem engine_mergeRejections_mem_iff {α : Type} [DecidableEq α]
    (old incoming : List α) (a k : Rat) (ha : 0 < a) (hk : 0 < k) (x : α) :
    x ∈ mergeRejections a k old incoming ↔ x ∈ old ∨ x ∈ incoming := by
  cases incoming <;> simp [mergeRejections, ha, hk, List.mem_eraseDups]

/-- Integrating a previously rejected token into a LIF accumulator with zero clean charge keeps its
clean balance at zero. -/
@[ogmr_prop lifecycle_termination 37 "Rejected Inflow Preserves Zero Clean Charge"]
theorem engine_accumulate_rejected_clean_zero {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} [DecidableEq L] (adp : Adapter nM nC W L) (decay : DecayModel)
    (vr : VerifiedRun cg W L) (gamma : Rat) (t : Token nM nCV L) (ts : List (Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (hm : t.measureId = (cg.nodes t.targetNode).measure)
    (hr : t.zeroRejected.isEmpty = false) (hc : vr.run.nodeCleanAcc t.targetNode = 0) :
    (vrAccumulateHeadToNode adp decay vr gamma ⟨t, ts, ht, hm⟩).run.nodeCleanAcc t.targetNode = 0 := by
  unfold vrAccumulateHeadToNode
  split
  · rename_i h; rw [ht] at h; cases h
  · rename_i t' ts' h; rw [ht] at h; cases h
    simp only [hr, Bool.and_false, Bool.false_eq_true, and_false, ↓reduceIte, hc]

/-- Once a LIF accumulator has no clean charge left, any pulse fired across a unit-weight
infinite-bandwidth bridge inherits its zero-time rejection history, and emptying the accumulator
clears that history. -/
@[ogmr_prop lifecycle_termination 35 "Rejection History Across a Threshold Bridge"]
theorem engine_bridge_rejection_history {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W L : Type} (adp : Adapter nM nC W L) (vr : VerifiedRun cg W L)
    (v : Fin nCV) (amt dt : Rat) (loc : L) (e : CoreEdge nCV)
    (hw : e.weight = 1) (hb : e.bandwidth = .infinite)
    (ha : 0 < amt) (hle : amt ≤ vr.run.nodeAcc v) (hc : vr.run.nodeCleanAcc v = 0) :
    let res := vrFireFromNode adp vr v amt dt loc [e] ⟨Rat.le_of_lt ha, hle⟩
    (∃ t, res.run.pendingTokens = t :: vr.run.pendingTokens ∧ t.targetNode = e.toNode ∧
      t.amount = amt ∧ t.zeroRejected = vr.run.nodeZeroRejected v ∧
      (ZeroVisit.node e.toNode ∈ vr.run.nodeZeroRejected v → ZeroVisit.node t.targetNode ∈ t.zeroRejected)) ∧
    res.run.nodeZeroRejected v =
      if vr.run.nodeAcc v - amt = 0 then [] else vr.run.nodeZeroRejected v := by
  have h1 : clampNonneg 1 = 1 := by decide +kernel
  have hne := (Rat.ne_of_lt ha).symm
  simp only [vrFireFromNode, allocateEdges, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, hw, h1, Rat.zero_add, Rat.le_refl, ↓reduceIte,
    Rat.one_mul, routeAllocated, hne, hb, true_and, hc, Rat.lt_irrefl]
  exact ⟨⟨_, rfl, rfl, rfl, rfl, fun h => h⟩, trivial⟩

private theorem leak_other_dead {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W L : Type}
    (adp : Adapter nM nC W L) (cur : VerifiedRun cg W L) (v u : Fin nCV)
    (hne : v ≠ u) (delta dt : Rat) (hd : upstreamLiveFor cg cur.run v = false) :
    let res := vrLeakNode adp cur u delta dt true
    res.run.nodeAcc v = cur.run.nodeAcc v ∧
    res.run.nodeDecayedDt v = cur.run.nodeDecayedDt v ∧
    upstreamLiveFor cg res.run v = false := by
  simp only [vrLeakNode, ↓reduceIte]
  split
  · exact ⟨rfl, rfl, hd⟩
  · refine ⟨by simp [hne], rfl, ?_⟩
    unfold upstreamLiveFor at hd ⊢
    rw [Bool.or_eq_false_iff] at hd ⊢
    refine ⟨hd.1, List.any_eq_false.mpr ?_⟩
    intro x hx hx'
    apply List.any_eq_false.mp hd.2 x hx
    have hle : (if x = u then cur.run.nodeAcc x + -fclamp delta 0 (cur.run.nodeAcc u)
                else cur.run.nodeAcc x) ≤ cur.run.nodeAcc x := by
      split
      · have h := Rat.neg_le_neg (r_fclamp_bounds (x := delta) (cur.inv.2.1.1 u).1).1
        have ha := (Rat.add_le_add_left (c := cur.run.nodeAcc x)).mpr h
        simpa [Rat.neg_zero, Rat.add_zero] using ha
      · exact Rat.le_refl
    simp only [Bool.and_eq_true] at hx' ⊢
    refine ⟨⟨hx'.1.1, ?_⟩, hx'.2⟩
    cases hg : cg.nodes x with
    | lif m th gm =>
      have ht := hx'.1.2
      rw [hg] at ht
      simp only [decide_eq_true_eq] at ht ⊢
      exact ⟨ht.1, Rat.le_trans ht.2 hle⟩
    | _ => have ht := hx'.1.2; rw [hg] at ht; cases ht

private theorem decay_other_dead {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W L : Type}
    (adp : Adapter nM nC W L) (cfg : RunConfig) (dt : Rat) (cur : VerifiedRun cg W L)
    (v u : Fin nCV) (hne : v ≠ u) (hd : upstreamLiveFor cg cur.run v = false) :
    let res := decayVisit adp cfg dt true cur u
    res.run.nodeAcc v = cur.run.nodeAcc v ∧
    res.run.nodeDecayedDt v = cur.run.nodeDecayedDt v ∧
    upstreamLiveFor cg res.run v = false := by
  simp only [decayVisit, ↓reduceIte]
  cases cg.nodes u with
  | lif m th gm =>
    dsimp only
    split
    · split
      · exact leak_other_dead adp cur v u hne _ _ hd
      · exact ⟨rfl, rfl, hd⟩
    · split
      · simp only [vrSetNodeDecayedDt, hne, ↓reduceIte]
        exact leak_other_dead adp cur v u hne _ _ hd
      · exact ⟨rfl, rfl, hd⟩
  | _ => split <;> exact ⟨rfl, rfl, hd⟩

/-- On a positive `EXACT_SUBSTEP` tick, the final decay pass flushes any leaky subthreshold LIF
accumulator that falls below the relative dust cutoff with no live upstream supply, even if prior
substeps already used the node's full decay allowance. -/
@[ogmr_prop lifecycle_termination 25 "Dead-Upstream Dust Removal After Full Integration"]
theorem engine_final_decay_dust {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W L : Type}
    (adp : Adapter nM nC W L) (cfg : RunConfig) (dt : Rat) (vr : VerifiedRun cg W L)
    (v : Fin nCV) (m : Fin nM) (th gm : Rat) (ht : 0 < dt)
    (hn : cg.nodes v = .lif m th gm) (hg : 0 < gm)
    (ha : 0 < vr.run.nodeAcc v) (hb : vr.run.nodeAcc v < th)
    (hd : upstreamLiveFor cg vr.run v = false) (he : 0 < clampNonneg cfg.quantumEpsilon)
    (hs : vr.run.nodeAcc v < clampNonneg cfg.quantumEpsilon * th)
    (hdt : vr.run.nodeDecayedDt v = dt) :
    (vrDecayAllNodes adp cfg vr dt true).run.nodeAcc v = 0 := by
  let visit := decayVisit (cg := cg) adp cfg dt true
  have other : ∀ (xs : List (Fin nCV)) (cur : VerifiedRun cg W L), v ∉ xs →
      upstreamLiveFor cg cur.run v = false →
      let res := xs.foldl visit cur
      res.run.nodeAcc v = cur.run.nodeAcc v ∧
      res.run.nodeDecayedDt v = cur.run.nodeDecayedDt v ∧
      upstreamLiveFor cg res.run v = false := by
    intro xs
    induction xs with
    | nil => intro cur _ h; exact ⟨rfl, rfl, h⟩
    | cons u us ih =>
      intro cur h hdead
      simp only [List.mem_cons, not_or] at h
      have h1 := decay_other_dead adp cfg dt cur v u h.1 hdead
      have h2 := ih (visit cur u) h.2 h1.2.2
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2⟩
  obtain ⟨xs, ys, heq⟩ := List.mem_iff_append.mp (List.mem_finRange v)
  have nd := List.nodup_finRange nCV
  rw [heq, List.nodup_append, List.nodup_cons] at nd
  have hx : v ∉ xs := fun hx => nd.2.2 v hx v (List.Mem.head _) rfl
  have hpre := other xs vr hx hd
  let cur := xs.foldl visit vr
  have had : cur.run.nodeAcc v = vr.run.nodeAcc v := hpre.1
  have htime : cur.run.nodeDecayedDt v = dt := hpre.2.1.trans hdt
  have hdead : upstreamLiveFor cg cur.run v = false := hpre.2.2
  have hvisit : visit cur v = vrLeakNode adp cur v (cur.run.nodeAcc v) 0 true := by
    have hz : clampNonneg 0 ≤ 0 := by decide +kernel
    simp only [visit, decayVisit, ↓reduceIte, hn, htime, Rat.sub_self, hz, had, hg, ha, hb,
      hdead, Bool.not_false, he, hs, and_self]
  have hzero : (visit cur v).run.nodeAcc v = 0 := by
    rw [hvisit]
    have hcl : fclamp (cur.run.nodeAcc v) 0 (cur.run.nodeAcc v) = cur.run.nodeAcc v :=
      fclamp_eq_self (α := Rat) (cur.inv.2.1.1 v).1 Rat.le_refl
    have hpos : ¬ cur.run.nodeAcc v ≤ 0 := Rat.not_le.mpr (had ▸ ha)
    simp only [vrLeakNode, hcl, hpos, ↓reduceIte, Rat.add_neg_cancel]
  have hpost : upstreamLiveFor cg (visit cur v).run v = false := by
    rw [hvisit]
    simp only [vrLeakNode, ↓reduceIte]
    split
    · exact hdead
    · unfold upstreamLiveFor at hdead ⊢
      rw [Bool.or_eq_false_iff] at hdead ⊢
      refine ⟨hdead.1, List.any_eq_false.mpr ?_⟩
      intro x hx
      by_cases hxv : x = v
      · simp [hxv]
      · simpa only [hxv, ↓reduceIte] using List.any_eq_false.mp hdead.2 x hx
  unfold vrDecayAllNodes
  rw [ite_eq_right (Rat.not_le.mpr ht), heq, List.foldl_append, List.foldl_cons]
  exact (other ys (visit cur v) nd.2.1.1 hpost).1.trans hzero

/-! ## 6. Contractive-Cycle `quantumEpsilon` Cutoff vs Acyclic DAG Tiny-Slice Preservation -/

/-- On acyclic paths (fewer than $|V|$ zero-latency hops), the relative dust cutoff never
triggers, preserving arbitrarily small slices on DAGs. Once a token reaches at least $|V|$
zero-latency hops with positive `quantumEpsilon` ($\varepsilon > 0$) and amount strictly below
$\varepsilon \cdot S_{\text{ref}}$ (relative to its reference scale $S_{\text{ref}}$), the router
flushes the entire token to `OUT(NONE)` and removes it from the queue. -/
@[ogmr_prop lifecycle_termination 30 "Cycle Dust Cutoff vs DAG Preservation"]
theorem engine_quantumEpsilon_cycle_vs_dag {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (ht : vr.run.pendingTokens = t :: ts) (dTau qEps : Rat) :
    -- (1) Acyclic DAG protection (`t.zeroHops < nCV`): dust cutoff NEVER triggers
    (t.zeroHops < nCV →
      let res := vrRouteHeadInternal adp vr dTau qEps ⟨t, ts, ht⟩
      let rem := (allocateEdges (coreOutEdges cg t.targetNode) t.amount).2
      (res.run.ledger t.measureId).unhandled = (vr.run.ledger t.measureId).unhandled + rem) ∧
    -- (2) Contractive cycle cutoff (`t.zeroHops ≥ nCV ∧ qEps > 0 ∧ t.amount < qEps * t.refScale`):
    --     flushes full `t.amount` to `OUT(NONE)` and pops `t`
    (t.zeroHops ≥ nCV → qEps > 0 → t.amount < qEps * t.refScale →
      let res := vrRouteHeadInternal adp vr dTau qEps ⟨t, ts, ht⟩
      res.run.pendingTokens = ts ∧
      (res.run.ledger t.measureId).unhandled = (vr.run.ledger t.measureId).unhandled + t.amount) := by
  refine ⟨?_, ?_⟩
  · intro hlt
    have hnotge : ¬ (t.zeroHops ≥ nCV) := Nat.not_le.mpr hlt
    dsimp only
    unfold vrRouteHeadInternal
    split
    · rename_i hnil; rw [ht] at hnil; cases hnil
    · rename_i t' ts' hcons
      rw [ht] at hcons; injection hcons with h1 h2; subst h1 h2
      simp only [decide_eq_false hnotge, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ledgerUnhandled]
      rfl
  · intro hge hq hlt
    dsimp only
    unfold vrRouteHeadInternal
    split
    · rename_i hnil; rw [ht] at hnil; cases hnil
    · rename_i t' ts' hcons
      rw [ht] at hcons; injection hcons with h1 h2; subst h1 h2
      simp only [decide_eq_true hge, decide_eq_true hq, decide_eq_true hlt, Bool.and_self, ↓reduceIte,
                 vrDropHeadUnhandled, ledgerUnhandled]
      exact ⟨trivial, rfl⟩

/-! ## 7. `normalizeMatches` Pairwise-Ratio Preservation, `IN` Supply Clamping & `LedgerMono` -/

theorem normalizeMatches_length {Locus : Type} (ms : List (MatchReport Locus)) :
    (normalizeMatches ms).length = ms.length := by
  unfold normalizeMatches; dsimp only; split <;> simp

theorem normalizeMatches_getElem_gain {Locus : Type} (ms : List (MatchReport Locus))
    (i : Nat) (hi : i < ms.length) :
    ((normalizeMatches ms)[i]'(by rw [normalizeMatches_length]; exact hi)).gain =
      let tot := sumList (ms.map (fun r => clampNonneg r.gain))
      if tot ≤ 1 then clampNonneg (ms[i]'hi).gain
      else clampNonneg (ms[i]'hi).gain / tot := by
  have hmap_eq : (ms.map (fun r => { r with gain := clampNonneg r.gain })).map (·.gain) =
                 ms.map (fun r => clampNonneg r.gain) := by
    rw [List.map_map]; rfl
  by_cases hle : sumList (ms.map (fun r => clampNonneg r.gain)) ≤ 1
  · have hnm : normalizeMatches ms = ms.map (fun r => { r with gain := clampNonneg r.gain }) := by
      unfold normalizeMatches; dsimp only; rw [hmap_eq]; simp [hle]
    simp only [hnm, hle, ↓reduceIte, List.getElem_map]
  · have hnm : normalizeMatches ms =
        (ms.map (fun r => { r with gain := clampNonneg r.gain })).map
          (fun r => { r with gain := r.gain / sumList (ms.map (fun r => clampNonneg r.gain)) }) := by
      unfold normalizeMatches; dsimp only; rw [hmap_eq]; simp [hle]
    simp only [hnm, hle, ↓reduceIte, List.getElem_map]

/-- Within a single `outChannelPulse` or `outChannelStream` settlement, clamping negative match
gains to $0$ and normalizing preserves entry count and leaves non-negative gains unchanged whenever
their sum is at most $1$. Whenever the positive gains reported in that single settlement sum to
$> 1$, proportional normalization preserves pairwise ratios ($g_i' \cdot g_j = g_j' \cdot g_i$)
across all non-negative entries. -/
@[ogmr_prop lifecycle_firewall 70 "Match-Gain Normalization and Ratio Preservation"]
theorem engine_normalizeMatches_ratio_exact {Locus : Type} (ms : List (MatchReport Locus)) :
    (normalizeMatches ms).length = ms.length ∧
    (sumList (ms.map (fun r => clampNonneg r.gain)) ≤ 1 →
      ∀ i (hi : i < ms.length),
        ((normalizeMatches ms)[i]'(by rw [normalizeMatches_length]; exact hi)).gain = clampNonneg (ms[i]'hi).gain) ∧
    (∀ i j (hi : i < ms.length) (hj : j < ms.length),
      (0 : Rat) ≤ (ms[i]'hi).gain → (0 : Rat) ≤ (ms[j]'hj).gain →
      ((normalizeMatches ms)[i]'(by rw [normalizeMatches_length]; exact hi)).gain * (ms[j]'hj).gain =
      ((normalizeMatches ms)[j]'(by rw [normalizeMatches_length]; exact hj)).gain * (ms[i]'hi).gain) := by
  refine ⟨normalizeMatches_length ms, ?_, ?_⟩
  · intro hle i hi
    rw [normalizeMatches_getElem_gain ms i hi]
    simp [hle]
  · intro i j hi hj hgi hgj
    rw [normalizeMatches_getElem_gain ms i hi, normalizeMatches_getElem_gain ms j hj]
    have hci : clampNonneg (ms[i]'hi).gain = (ms[i]'hi).gain := clampNonneg_of_nonneg hgi
    have hcj : clampNonneg (ms[j]'hj).gain = (ms[j]'hj).gain := clampNonneg_of_nonneg hgj
    by_cases hle : sumList (ms.map (fun r => clampNonneg r.gain)) ≤ 1
    · simp only [hle, ↓reduceIte, hci, hcj]
      exact Rat.mul_comm _ _
    · simp only [hle, ↓reduceIte, hci, hcj]
      let tot := sumList (ms.map (fun r => clampNonneg r.gain))
      change ((ms[i]'hi).gain * tot⁻¹) * (ms[j]'hj).gain = ((ms[j]'hj).gain * tot⁻¹) * (ms[i]'hi).gain
      rw [Rat.mul_assoc, Rat.mul_comm tot⁻¹, ← Rat.mul_assoc,
          Rat.mul_assoc (ms[j]'hj).gain, Rat.mul_comm tot⁻¹, ← Rat.mul_assoc,
          Rat.mul_comm (ms[i]'hi).gain]

private theorem stepInChOne_inflow_mono {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (dt : Rat)
    (cur : VerifiedRun cg W Locus) (cid : ChannelId) (m : Fin nM) :
    (cur.run.ledger m).inflow ≤ ((stepInChOne adp dt cur cid).run.ledger m).inflow := by
  unfold stepInChOne
  cases cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
  | none => exact Rat.le_refl
  | some ch =>
    have hdite : ∀ (c2 : VerifiedRun cg W Locus) (sup : Rat) (loc : Locus) (ic : Bool) (rdt : Rat),
        (c2.run.ledger m).inflow ≤
          ((if hsup : sup > 0 then vrInflow c2 ch.targetNode ch.measureId sup loc ic (.inCh ch.channelId) rdt (Rat.le_of_lt hsup)
            else c2).run.ledger m).inflow := by
      intro c2 sup loc ic rdt
      by_cases hsup : sup > 0
      · rw [dite_eq_left hsup]
        unfold vrInflow ledgerInflow
        by_cases hm : m = ch.measureId
        · simp only [hm, ↓reduceIte]
          have h := (Rat.add_le_add_left (c := (c2.run.ledger ch.measureId).inflow)).mpr (Rat.le_of_lt hsup)
          rwa [Rat.add_zero] at h
        · simp only [hm, ↓reduceIte]; exact Rat.le_refl
      · rw [dite_eq_right hsup]; exact Rat.le_refl
    exact hdite _ _ _ _ _

private theorem vrStepInChannels_foldl_mono {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (dt : Rat) (ids : List ChannelId)
    (cur : VerifiedRun cg W Locus) (m : Fin nM) :
    (cur.run.ledger m).inflow ≤ ((ids.foldl (stepInChOne adp dt) cur).run.ledger m).inflow := by
  induction ids generalizing cur with
  | nil => exact Rat.le_refl
  | cons cid rest ih =>
    simp only [List.foldl_cons]
    exact Rat.le_trans (stepInChOne_inflow_mono adp dt cur cid m) (ih (stepInChOne adp dt cur cid))

/-- Under any Adapter and at any non-negative duration $\Delta\tau \ge 0$, stepping an open `IN`
channel computes its bandwidth-sliced budget ($0$ when $\Delta\tau = 0$, else
$B_{\text{eff}} \cdot \Delta\tau$ or $+\infty$ when unbounded) and clamps `inChannelStep`'s
reported `supply` to $[0, \text{budget}]$ (or $[0, +\infty)$ when unbounded). The measure's
cumulative inflow increments by the clamped supply without altering other measures; a positive
clamped supply injects one `CONTINUOUS` pending token at the channel's effective output locus,
while zero clamped supply injects no token. Across all `IN` channels in an Execution, Stage 1 never
decreases any measure's cumulative inflow. -/
@[ogmr_prop lifecycle_firewall 80 "Stage-1 IN Supply Clamping and Accounting"]
theorem engine_stepInChannel_supply_clamped {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dt : Rat) :
    (∀ (cid : ChannelId) (ch : InChState nM nCV Locus),
      vr.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) = some ch →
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
        , sourceTag := vr.run.sourceTag }
      let rep := (adp.inChannelStep vr.world stepInfo).2
      let supplied : Rat := match budget with
        | .infinite => clampNonneg rep.supply
        | .finite cap => fclamp rep.supply 0 cap
      let res := stepInChOne adp dt vr cid
      (0 : Rat) ≤ supplied ∧
      (∀ cap, budget = .finite cap → supplied ≤ cap) ∧
      (dt ≤ 0 → budget = .finite 0 ∧ supplied = 0) ∧
      (rep.supply ≤ 0 → supplied = 0) ∧
      (supplied = 0 → res.run.pendingTokens = vr.run.pendingTokens) ∧
      (0 < supplied →
        ∃ tok, res.run.pendingTokens = tok :: vr.run.pendingTokens ∧
          tok.targetNode = ch.targetNode ∧ tok.measureId = ch.measureId ∧
          tok.amount = supplied ∧ tok.locus = rep.newOutLocus.getD ch.effOutLocus ∧
          tok.streamKey = .inCh ch.channelId ∧
          tok.isContinuous = true ∧
          tok.remDt = dtPos ∧ tok.spanDt = dtPos) ∧
      (∀ m : Fin nM,
        (res.run.ledger m).inflow =
          (vr.run.ledger m).inflow + if m = ch.measureId then supplied else 0)) ∧
    (∀ m : Fin nM,
      (vr.run.ledger m).inflow ≤ ((vrStepInChannels adp vr dt).run.ledger m).inflow) := by
  refine ⟨?_, fun m => vrStepInChannels_foldl_mono adp (clampNonneg dt) _ vr m⟩
  intro cid ch hfind dtPos budget stepInfo rep supplied res
  have hbudget_nn : ∀ cap, budget = .finite cap → (0 : Rat) ≤ cap := by
    intro cap hcap
    dsimp only [budget] at hcap
    by_cases hdt0 : dtPos ≤ 0
    · simp only [hdt0, ↓reduceIte] at hcap
      cases hcap; exact Rat.le_refl
    · simp only [hdt0, ↓reduceIte] at hcap
      cases hbw : ch.bandwidth with
      | infinite => simp [hbw, clampBandwidth] at hcap
      | finite b =>
        simp [hbw, clampBandwidth] at hcap
        rw [← hcap]
        exact Rat.mul_nonneg (clampNonneg_nonneg b) (clampNonneg_nonneg dt)
  have hsup_nn : (0 : Rat) ≤ supplied := by
    dsimp only [supplied]
    cases hbud : budget with
    | infinite => exact clampNonneg_nonneg rep.supply
    | finite cap => exact (r_fclamp_bounds (hbudget_nn cap hbud)).1
  have hsup_fst : ∀ (bud : Bandwidth Rat) (wRaw : W) (r : InStepReply Locus),
      (match bud with
       | .infinite =>
         let s := clampNonneg r.supply
         let w' := if r.supply < 0 then
             adp.onDiagnostic wRaw
               { code := .suppliedClamped, channelId := ch.channelId, reported := r.supply, clamped := 0, sourceTag := vr.run.sourceTag }
           else wRaw
         (s, w')
       | .finite cap =>
         let s := fclamp r.supply 0 cap
         let w' := if decide (r.supply < 0) || decide (r.supply > cap) then
             adp.onDiagnostic wRaw
               { code := .suppliedClamped, channelId := ch.channelId, reported := r.supply, clamped := s, sourceTag := vr.run.sourceTag }
           else wRaw
         (s, w')).1 =
      (match bud with | .infinite => clampNonneg r.supply | .finite cap => fclamp r.supply 0 cap) := by
    intro bud wRaw r; cases bud <;> rfl
  have hLocEq : ∀ (opt : Option Locus),
      (let p := match opt with | some ol => (ol, true) | none => (ch.outLocus, ch.hasCustomOutLocus)
       if p.2 then p.1 else ch.inLocus) = opt.getD ch.effOutLocus := by
    intro opt; cases opt <;> rfl
  refine ⟨hsup_nn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cap hbud
    dsimp only [supplied]
    rw [hbud]
    exact (r_fclamp_bounds (hbudget_nn cap hbud)).2
  · intro hdt
    have hdt0 : dtPos ≤ 0 := by
      dsimp only [dtPos]
      rw [clampNonneg_of_nonpos hdt]
      exact Rat.le_refl
    have hbud0 : budget = .finite 0 := by dsimp only [budget]; simp [hdt0]
    refine ⟨hbud0, ?_⟩
    have hle : supplied ≤ 0 := by
      dsimp only [supplied]; rw [hbud0]; exact (r_fclamp_bounds Rat.le_refl).2
    exact Rat.le_antisymm hle hsup_nn
  · intro hle
    dsimp only [supplied]
    cases hbud : budget with
    | infinite => exact clampNonneg_of_nonpos hle
    | finite cap =>
      dsimp only
      unfold fclamp
      rw [fmax_eq_left (α := Rat) hle, fmin_eq_right (α := Rat) (hbudget_nn cap hbud)]
  · intro hzero
    dsimp only [res]
    unfold stepInChOne
    rw [hfind]
    have hdite : ∀ (c2 : VerifiedRun cg W Locus) (sup : Rat)
        (loc : Locus) (ic : Bool) (rdt : Rat),
        sup = supplied →
        (if hsup : sup > 0 then vrInflow c2 ch.targetNode ch.measureId sup loc ic (.inCh ch.channelId) rdt (Rat.le_of_lt hsup)
          else c2).run.pendingTokens = c2.run.pendingTokens := fun c2 sup loc ic rdt heq => by
      rw [dite_eq_right (by rw [heq, hzero]; exact Rat.lt_irrefl)]
    exact hdite _ _ _ _ _ (hsup_fst budget (adp.inChannelStep vr.world stepInfo).1 rep)
  · intro hpos
    dsimp only [res]
    unfold stepInChOne
    rw [hfind]
    have hsupEq := hsup_fst budget (adp.inChannelStep vr.world stepInfo).1 rep
    have hdite : ∀ (c2 : VerifiedRun cg W Locus) (sup : Rat)
        (loc : Locus) (ic : Bool) (rdt : Rat),
        c2.run.pendingTokens = vr.run.pendingTokens →
        sup = supplied → loc = rep.newOutLocus.getD ch.effOutLocus →
        ic = true → rdt = dtPos →
        ∃ tok, (if hsup : sup > 0 then vrInflow c2 ch.targetNode ch.measureId sup loc ic (.inCh ch.channelId) rdt (Rat.le_of_lt hsup)
          else c2).run.pendingTokens = tok :: vr.run.pendingTokens ∧
          tok.targetNode = ch.targetNode ∧ tok.measureId = ch.measureId ∧
          tok.amount = supplied ∧ tok.locus = rep.newOutLocus.getD ch.effOutLocus ∧
          tok.streamKey = .inCh ch.channelId ∧
          tok.isContinuous = true ∧
          tok.remDt = dtPos ∧ tok.spanDt = dtPos := by
      intro c2 sup loc ic rdt hpt heq hlocEq hicEq hrdtEq
      rw [dite_eq_left (by rw [heq]; exact hpos)]
      unfold vrInflow
      dsimp only
      refine ⟨_, by rw [hpt], rfl, rfl, heq, hlocEq, rfl, hicEq, hrdtEq, ?_⟩
      simp [hicEq, hrdtEq]
    exact hdite _ _ _ _ _ rfl hsupEq (hLocEq rep.newOutLocus) rfl rfl
  · intro m
    dsimp only [res]
    unfold stepInChOne
    rw [hfind]
    have hsupEq := hsup_fst budget (adp.inChannelStep vr.world stepInfo).1 rep
    have hdite : ∀ (c2 : VerifiedRun cg W Locus) (sup : Rat)
        (loc : Locus) (ic : Bool) (rdt : Rat),
        sup = supplied →
        ((if hsup : sup > 0 then vrInflow c2 ch.targetNode ch.measureId sup loc ic (.inCh ch.channelId) rdt (Rat.le_of_lt hsup)
          else c2).run.ledger m).inflow =
          (c2.run.ledger m).inflow + if m = ch.measureId then supplied else 0 := by
      intro c2 sup loc ic rdt heq
      subst heq
      by_cases hgt : supplied > 0
      · rw [dite_eq_left hgt]
        unfold vrInflow ledgerInflow
        by_cases hm : m = ch.measureId
        · simp only [hm, ↓reduceIte]; rfl
        · simp only [hm, ↓reduceIte, Rat.add_zero]
      · rw [dite_eq_right hgt]
        have h0 : supplied = 0 := Rat.le_antisymm (Rat.not_lt.mp hgt) hsup_nn
        rw [h0]
        by_cases hm : m = ch.measureId <;> simp [hm, Rat.add_zero]
    exact hdite _ _ _ _ _ hsupEq

/-- Pointwise monotonicity predicate on `MeasureLedger`: every cumulative accounting counter is
    monotonically non-decreasing (`inflow`, `absorbed`, `unhandled`, `cancelled`, `convIn`, `convOut`). -/
def LedgerMono (l1 l2 : MeasureLedger Rat) : Prop :=
  l1.inflow ≤ l2.inflow ∧
  l1.absorbed ≤ l2.absorbed ∧
  l1.unhandled ≤ l2.unhandled ∧
  l1.cancelled ≤ l2.cancelled ∧
  l1.convIn ≤ l2.convIn ∧
  l1.convOut ≤ l2.convOut

theorem LedgerMono.refl (l : MeasureLedger Rat) : LedgerMono l l :=
  ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩

theorem LedgerMono.trans {l1 l2 l3 : MeasureLedger Rat}
    (h12 : LedgerMono l1 l2) (h23 : LedgerMono l2 l3) : LedgerMono l1 l3 :=
  ⟨Rat.le_trans h12.1 h23.1, Rat.le_trans h12.2.1 h23.2.1, Rat.le_trans h12.2.2.1 h23.2.2.1,
   Rat.le_trans h12.2.2.2.1 h23.2.2.2.1, Rat.le_trans h12.2.2.2.2.1 h23.2.2.2.2.1,
   Rat.le_trans h12.2.2.2.2.2 h23.2.2.2.2.2⟩

/-- All five atomic ledger transitions (external inflow, terminal unhandled dissipation,
cancellation residual drain, world-action settlement, and measure conversion) are monotonically
non-decreasing across every cumulative counter (`inflow`, `absorbed`, `unhandled`, `cancelled`,
`convIn`, and `convOut`). -/
@[ogmr_prop lifecycle_ledger 30 "Cumulative Ledger Counter Monotonicity"]
theorem ledger_primitives_monotone {nM : Nat} (L : Fin nM → MeasureLedger Rat) (m u v : Fin nM)
    (a b rate loss mu : Rat) (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) ≤ b)
    (hr : (0 : Rat) ≤ rate) (hl0 : (0 : Rat) ≤ loss) (hl1 : loss ≤ 1) (hmu : (0 : Rat) ≤ mu) :
    (∀ k, LedgerMono (L k) (ledgerInflow L m a k)) ∧
    (∀ k, LedgerMono (L k) (ledgerUnhandled L m a k)) ∧
    (∀ k, LedgerMono (L k) (ledgerCancel L m a k)) ∧
    (∀ k, LedgerMono (L k) (ledgerWorldSettle L m a b k)) ∧
    (∀ k, LedgerMono (L k) (ledgerConvertHop L u v rate loss mu k)) := by
  have hle_add : ∀ x d : Rat, (0 : Rat) ≤ d → x ≤ x ⊞ d := fun x d hd => by
    change x ≤ x + d
    have h := (Rat.add_le_add_left (c := x)).mpr hd
    rwa [Rat.add_zero] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; unfold ledgerInflow; by_cases hk : k = m
    · subst hk; simp only [↓reduceIte]; exact ⟨hle_add _ a ha, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
    · simp only [hk, ↓reduceIte]; exact LedgerMono.refl _
  · intro k; unfold ledgerUnhandled; by_cases hk : k = m
    · subst hk; simp only [↓reduceIte]; exact ⟨Rat.le_refl, Rat.le_refl, hle_add _ a ha, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
    · simp only [hk, ↓reduceIte]; exact LedgerMono.refl _
  · intro k; unfold ledgerCancel; by_cases hk : k = m
    · subst hk; simp only [↓reduceIte]; exact ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, hle_add _ a ha, Rat.le_refl, Rat.le_refl⟩
    · simp only [hk, ↓reduceIte]; exact LedgerMono.refl _
  · intro k; unfold ledgerWorldSettle; by_cases hk : k = m
    · subst hk; simp only [↓reduceIte]; exact ⟨Rat.le_refl, hle_add _ a ha, hle_add _ b hb, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
    · simp only [hk, ↓reduceIte]; exact LedgerMono.refl _
  · intro k; unfold ledgerConvertHop
    have h1 : (0 : Rat) ≤ (𝟙 ⊟ loss) ⊠ mu := Rat.mul_nonneg (r_sub_nonneg hl1) hmu
    have h2 : (0 : Rat) ≤ loss ⊠ mu := Rat.mul_nonneg hl0 hmu
    have h3 : (0 : Rat) ≤ rate ⊠ mu := Rat.mul_nonneg hr hmu
    by_cases hku : k = u
    · subst hku
      by_cases huv : k = v
      · subst huv
        simp only [↓reduceIte]
        exact ⟨Rat.le_refl, Rat.le_refl, hle_add (L k).unhandled _ h2, Rat.le_refl, hle_add (L k).convIn _ h3, hle_add (L k).convOut _ h1⟩
      · simp only [huv, ↓reduceIte]
        exact ⟨Rat.le_refl, Rat.le_refl, hle_add (L k).unhandled _ h2, Rat.le_refl, Rat.le_refl, hle_add (L k).convOut _ h1⟩
    · by_cases hkv : k = v
      · subst hkv
        simp only [hku, ↓reduceIte]
        exact ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl, hle_add (L k).convIn _ h3, Rat.le_refl⟩
      · simp only [hku, hkv, ↓reduceIte]
        exact LedgerMono.refl _

end OGMR
