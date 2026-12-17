import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems
import OGMR.Runtime.Engine.TraceTheorems
import OGMR.Runtime.Engine.GlobalTheorems
import OGMR.Spec.Attr

/-!
  # OGMR.Runtime.Engine.UniversalLaws — Example-Independent Universal Runtime Semantics

  Proves the following runtime properties under the hypotheses of each theorem.
  Executable examples also check concrete scheduling and boundary interactions.
  1. `dt = 0` channel preservation (`vrCloseDrainedChannels`, finite `IN` zero supply);
  2. `StreamKey` continuous channel reuse (zero reopen) & `matchSlot`/`matchSpill` isolation;
  3. Dormant `B_eff = 0` `OUT` exclusion from Stage-2 wave & `vrWakeOutChannels` gating;
  4. Early depletion `dtActual = Q / B` & remaining close duration `dtClose = dt - Q / B`;
  5. `EXACT_SUBSTEP` parallel-edge coalescing (`coalesceHeadTokens`) & head-token split;
  6. Stage-2 piecewise discharge, queue accounting and retirement of arrival metadata;
  7. Stage-3 keep-alive (including fuel-truncation keep-alive), dead-state flush, & trickle protection;
  8. Contractive-cycle `quantumEpsilon` cutoff vs acyclic DAG tiny-slice preservation;
  9. `normalizeMatches` pairwise-ratio invariance, `IN` supply clamping cap, & `LedgerMono`.
-/

namespace OGMR
open scoped FieldOps

/-! ## 1. `dt = 0` Channel Preservation & Zero Finite Drain -/

private theorem nodup_find?_unique {nM nCV : Nat} {Locus : Type}
    {cs : List (InChState nM nCV Locus)} (hnd : (cs.map (·.channelId)).Nodup)
    {c1 c2 : InChState nM nCV Locus} (h1 : c1 ∈ cs) (h2 : c2 ∈ cs)
    (hid : c1.channelId = c2.channelId) : c1 = c2 := by
  induction cs with
  | nil => cases h1
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ hm2 =>
        exfalso
        exact hnd.1 (by rw [hid]; exact List.mem_map.mpr ⟨c2, hm2, rfl⟩)
    | tail _ hm1 =>
      cases h2 with
      | head =>
        exfalso
        exact hnd.1 (by rw [← hid]; exact List.mem_map.mpr ⟨c1, hm1, rfl⟩)
      | tail _ hm2 => exact ih hnd.2 hm1 hm2

private theorem inChannels_nodup_of_inv {nM nC nCV : Nat} {Locus : Type}
    {r : RunState nM nC nCV Locus} (hinv : ChannelIdInv r) :
    (r.inChannels.map (·.channelId)).Nodup := by
  have h : (allRunChannelIds r).Nodup := hinv.2.2
  unfold allRunChannelIds at h
  rw [List.nodup_append, List.nodup_append] at h
  exact h.1.1

private theorem list_map_id_of_eq {α : Type} (f : α → α) (l : List α)
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private def stepInChIter {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (dt : Rat) (cur : VerifiedRun cg W Locus) (cid : Nat) :
    VerifiedRun cg W Locus :=
  match cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
  | none => cur
  | some ch =>
    let chHandle := mkCh cur.run.contextId cur.run.runId ch.channelId
    let (w1, supplied, loc1, isClosing) :=
      match ch.effB with
      | .infinite =>
        let (wRaw, rep) := adp.stepChannel cur.world
          { channel := chHandle, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := dt, budget := .infinite
          , locus := ch.locus, sourceTag := cur.run.sourceTag }
        let w' :=
          if rep.amount < 0 then adp.onDiagnostic wRaw { code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := 0 }
          else wRaw
        (w', clampNonneg rep.amount, rep.newLocus.getD ch.locus, rep.shouldClose)
      | .finite b =>
        let cap := b * dt
        if cap > 0 then
          let (wRaw, rep) := adp.stepChannel cur.world
            { channel := chHandle, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := dt, budget := .finite cap
            , locus := ch.locus, sourceTag := cur.run.sourceTag }
          let w' :=
            if rep.amount < 0 ∨ rep.amount > cap then
              adp.onDiagnostic wRaw { code := .suppliedClamped, channel := some chHandle
                                    , reported := rep.amount, clamped := fclamp rep.amount 0 cap }
            else wRaw
          (w', fclamp rep.amount 0 cap, rep.newLocus.getD ch.locus, rep.shouldClose)
        else (cur.world, 0, ch.locus, false)
    let w2 :=
      if isClosing then
        adp.closeChannel w1
          { channel := chHandle, direction := .inp, measureId := ch.measureId
          , conceptId := none, reason := .byWorld, params := [], locus := loc1
          , sourceTag := cur.run.sourceTag }
      else w1
    let r2 : RunState nM nC nCV Locus :=
      { cur.run with inChannels := cur.run.inChannels.map (fun c =>
          if c.channelId = cid then
            { c with locus := loc1, closed := isClosing, woken := false }
          else c) }
    let cur2 : VerifiedRun cg W Locus :=
      { world := w2
      , run := r2
      , inv := ⟨cur.inv.1, cur.inv.2.1, cur.inv.2.2.1,
                channelIdInv_of_same_ids cur.run r2 rfl
                  (by dsimp only [r2]; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl)
                  rfl rfl cur.inv.2.2.2⟩ }
    let isCont : Bool := match ch.effB with
      | .finite b => decide (b > 0)
      | .infinite => !isClosing
    if hsup : supplied > 0 then
      vrInflow cur2 ch.targetNode ch.measureId supplied loc1 isCont (.inCh ch.channelId) dt (Rat.le_of_lt hsup)
    else cur2

private theorem vrStepInChannels_eq_foldl {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dTau : Rat) :
    vrStepInChannels adp vr dTau =
      (vr.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none)).foldl
        (stepInChIter adp (clampNonneg dTau)) vr := rfl

private theorem vrStepInChannels_dt_zero_foldl {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (ids : List Nat)
    (cur : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
    (hfin : ∀ c ∈ cur.run.inChannels, c.closed = false → ∃ b, c.effB = .finite b) :
    let res := ids.foldl (stepInChIter (traceAdapter adp) 0) cur
    res.world = cur.world ∧
    res.run.ledger = cur.run.ledger ∧
    res.run.inChannels = cur.run.inChannels.map (fun c =>
      if c.channelId ∈ ids ∧ !c.closed then { c with woken := false } else c) := by
  have h0 : ¬ ((0 : Rat) > 0) := Rat.lt_irrefl
  induction ids generalizing cur with
  | nil =>
    refine ⟨rfl, rfl, ?_⟩
    symm
    exact list_map_id_of_eq _ cur.run.inChannels (fun c _ => by simp)
  | cons cid rest ih =>
    dsimp only [List.foldl_cons]
    have hstep_one :
        let cur1 := stepInChIter (traceAdapter adp) 0 cur cid
        cur1.world = cur.world ∧
        cur1.run.ledger = cur.run.ledger ∧
        cur1.run.inChannels = cur.run.inChannels.map (fun c =>
          if c.channelId = cid ∧ !c.closed then { c with woken := false } else c) ∧
        (∀ c ∈ cur1.run.inChannels, c.closed = false → ∃ b, c.effB = .finite b) := by
      dsimp only
      unfold stepInChIter
      cases hf : cur.run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true)) with
      | none =>
        refine ⟨rfl, rfl, ?_, hfin⟩
        symm
        apply list_map_id_of_eq
        intro c hc
        have hfalse := List.find?_eq_none.mp hf c hc
        simp only [decide_eq_true_eq] at hfalse
        simp only [hfalse, ↓reduceIte]
      | some ch =>
        have hmem : ch ∈ cur.run.inChannels := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [decide_eq_true_eq] at hpred
        have hopen : ch.closed = false := by cases hc : ch.closed <;> simp [hc] at hpred ⊢
        rcases hfin ch hmem hopen with ⟨b, hb⟩
        simp only [hb, Rat.mul_zero, h0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        have hnd := inChannels_nodup_of_inv cur.inv.2.2.2
        have hinEq : cur.run.inChannels.map (fun c =>
            if c.channelId = cid then { c with locus := ch.locus, closed := false, woken := false } else c) =
            cur.run.inChannels.map (fun c =>
            if c.channelId = cid ∧ (!c.closed) = true then { c with woken := false } else c) := by
          apply List.map_congr_left
          intro c hc
          by_cases heq : c.channelId = cid
          · have hceq : c = ch := nodup_find?_unique hnd hc hmem (heq.trans hpred.1.symm)
            subst hceq
            simp [heq, hopen]
          · simp [heq]
        refine ⟨trivial, trivial, hinEq, ?_⟩
        intro c hc hco
        rw [hinEq, List.mem_map] at hc
        rcases hc with ⟨c0, hc0, rfl⟩
        by_cases hcond : c0.channelId = cid ∧ (!c0.closed) = true
        · simp only [hcond] at hco ⊢
          exact hfin c0 hc0 hco
        · simp only [hcond] at hco ⊢
          exact hfin c0 hc0 hco
    rcases hstep_one with ⟨hw1, hl1, hch1, hfin1⟩
    rcases ih (stepInChIter (traceAdapter adp) 0 cur cid) hfin1 with ⟨hw2, hl2, hch2⟩
    refine ⟨hw2.trans hw1, hl2.trans hl1, ?_⟩
    rw [hch2, hch1, List.map_map]
    apply List.map_congr_left
    intro c _
    dsimp only [Function.comp]
    by_cases hcid : c.channelId = cid
    · by_cases hcl : c.closed = false
      · simp [hcid, hcl]
      · have hct : c.closed = true := by cases hc : c.closed <;> simp [hc] at hcl ⊢
        simp [hcid, hct]
    · simp [hcid]

/-- When $\Delta\tau \le 0$: (1) if `canFeedMore = true`, zero `OUT` channels qualify for Stage-3
drain-closure; (2) if `anyActiveSource = true`, zero `OUT(NONE)` channels close; and (3) for **any**
Run whose open `IN` channels all carry finite bandwidths, `vrStepInChannels` emits 0 callbacks and
0 inflow while preserving every channel's open/closed status and locus and clearing `woken := false` on open channels. -/
@[ogmr_prop lifecycle_pipeline 70 "Zero-Time-Step Channel Preservation and Zero Finite Drain"]
theorem engine_dt_zero_preserves_channels {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (dt : Rat) (hdt : dt ≤ 0) :
    -- (1) When `canFeedMore = true`, zero `OUT` channels qualify for Stage-3 drain-closure
    (∀ (outChs : List (OutChState nM nC nCV Locus)) (truncatedUpstream : Bool),
      outChs.filterMap (fun c =>
        if !c.closed ∧ c.q = 0 ∧ (!true || (decide (dt > 0) && !c.fedThisTick && !truncatedUpstream)) then
          some c.channelId
        else none) = []) ∧
    -- (2) When `anyActiveSource = true`, `closeUnhandledStep` closes zero `OUT(NONE)` channels
    (∀ (ctxId runId sourceTag : Nat) (truncated1 : Bool) (w : W) (acc : List (UnhandledChState nM Locus))
       (u : UnhandledChState nM Locus),
      closeUnhandledStep adp ctxId runId sourceTag true (decide (dt > 0)) truncated1 (w, acc) u =
        (w, acc ++ [u])) ∧
    -- (3) On ANY multi-channel Run whose open `IN` channels have finite bandwidth, `vrStepInChannels` at `dTau ≤ 0`
    --     emits 0 callbacks, 0 inflow, and preserves every channel open/closed state
    ((∀ c ∈ vr.run.inChannels, c.closed = false → ∃ b, c.effB = .finite b) →
      let vrT : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus :=
        { world := (vr.world, []), run := vr.run, inv := vr.inv }
      (vrStepInChannels (traceAdapter adp) vrT dt).world = (vr.world, []) ∧
      (vrStepInChannels (traceAdapter adp) vrT dt).run.ledger = vr.run.ledger ∧
      (vrStepInChannels (traceAdapter adp) vrT dt).run.inChannels =
        vr.run.inChannels.map (fun c => if !c.closed then { c with woken := false } else c)) := by
  have hnotgt : ¬ (dt > 0) := Rat.not_lt.mpr hdt
  have hdecF : decide (dt > 0) = false := decide_eq_false hnotgt
  refine ⟨?_, ?_, ?_⟩
  · intro outChs truncatedUpstream
    induction outChs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.filterMap_cons]
      have hcond : ¬ ((!c.closed) = true ∧ c.q = 0 ∧ (!true || decide (dt > 0) && !c.fedThisTick && !truncatedUpstream) = true) := by
        simp [hdecF]
      simp only [hcond, ↓reduceIte]
      exact ih
  · intro ctxId runId sourceTag truncated1 w acc u
    unfold closeUnhandledStep
    simp [hdecF]
  · intro hfin
    dsimp only
    let vrT : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus :=
      { world := (vr.world, []), run := vr.run, inv := vr.inv }
    have hdt0 : clampNonneg dt = 0 := clampNonneg_of_nonpos hdt
    have hfold := vrStepInChannels_dt_zero_foldl adp
      (vr.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none)) vrT hfin
    rw [vrStepInChannels_eq_foldl, hdt0]
    refine ⟨hfold.1, hfold.2.1, ?_⟩
    rw [hfold.2.2]
    apply List.map_congr_left
    intro c hc
    by_cases hcl : c.closed = false
    · have hmemIds : c.channelId ∈ vr.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none) := by
        rw [List.mem_filterMap]
        exact ⟨c, hc, by simp [hcl]⟩
      rw [ite_eq_left ⟨hmemIds, by simp [hcl]⟩, ite_eq_left (by simp [hcl])]
    · have hct : c.closed = true := by cases h : c.closed <;> simp [h] at hcl ⊢
      simp [hct]

/-! ## 2. `StreamKey` Continuous Channel Reuse & `matchSlot` Isolation -/

/-- Continuous tokens matching `(nodeId, measureId, streamKey)` on an open `OUT` channel reuse
that channel with **zero** `openChannel` callbacks, incrementing `q` and setting `fedThisTick = true`;
closed or mismatched-key channels are never hijacked; and distinct match-slot indices $i \ne j$
produce strictly distinct `StreamKey.matchSlot` and `UnhandledKey.matchSpill` keys. -/
@[ogmr_prop adapter_channel_handle 20 "Continuous StreamKey Channel Reuse and Match-Slot Isolation"]
theorem engine_streamKey_reuse_and_matchSlot_isolation {nM nC nCV : Nat}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) :
    -- (1) Matching open continuous channel is reused with 0 `openCh` callbacks
    (∀ (w : W) (tr : List (CallbackEvent nM nC Locus)) (t : Token nM nCV Locus) (tickDt : Rat)
       (c : OutChState nM nC nCV Locus) (cs : List (OutChState nM nC nCV Locus)),
      t.isContinuous = true → c.closed = false →
      c.nodeId = t.targetNode → c.measureId = t.measureId → c.streamKey = some t.streamKey →
      ∃ w' tr' suf c',
        refillOutCh (traceAdapter adp) (w, tr) t tickDt (c :: cs) = some ((w', tr'), c' :: cs, c.channelId) ∧
        tr' = tr ++ suf ∧
        (∀ ev ∈ suf, ev.isOpen = false ∧ ev.isStep = false ∧ ev.isClose = false) ∧
        c'.channelId = c.channelId ∧ c'.q = c.q + t.amount ∧ c'.fedThisTick = true ∧ c'.closed = false) ∧
    -- (2) Closed or mismatched-key head channel is strictly skipped (cannot hijack a stream)
    (∀ (w : W) (t : Token nM nCV Locus) (tickDt : Rat)
       (c : OutChState nM nC nCV Locus) (cs : List (OutChState nM nC nCV Locus)),
      (c.closed = true ∨ c.streamKey ≠ some t.streamKey) →
      refillOutCh adp w t tickDt (c :: cs) =
        (refillOutCh adp w t tickDt cs).map (fun p => (p.1, c :: p.2.1, p.2.2))) ∧
    -- (3) Distinct match indices produce strictly distinct `StreamKey.matchSlot` and `UnhandledKey.matchSpill`
    (∀ (cid v i j : Nat) (sk : StreamKey), i ≠ j →
      StreamKey.matchSlot cid sk i ≠ StreamKey.matchSlot cid sk j ∧
      UnhandledKey.matchSpill v i sk ≠ UnhandledKey.matchSpill v j sk) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w tr t tickDt c cs hcont hopen hnd hm hsk
    unfold refillOutCh
    have hcond : t.isContinuous = true ∧ (!c.closed) = true ∧ c.nodeId = t.targetNode ∧
                 c.measureId = t.measureId ∧ c.streamKey = some t.streamKey :=
      ⟨hcont, by simp [hopen], hnd, hm, hsk⟩
    rw [ite_eq_left hcond]
    let fb := if c.q > 0 then c.locus else t.locus
    have hpool : ∃ suf, (resolvePoolLocus (traceAdapter adp) (w, tr) fb (some (c.locus, c.q)) (tokenWeightedLoci t 1)).1.2 = tr ++ suf ∧
        ∀ ev ∈ suf, ev.isOpen = false ∧ ev.isStep = false ∧ ev.isClose = false := by
      unfold resolvePoolLocus; dsimp only
      split
      · exact ⟨[], by simp, fun _ h => by cases h⟩
      · exact ⟨[], by simp, fun _ h => by cases h⟩
      · exact ⟨[.mergeLoci _], rfl, fun ev hev => by rw [List.mem_singleton] at hev; rw [hev]; exact ⟨rfl, rfl, rfl⟩⟩
    rcases hpool with ⟨suf, hsuf_eq, hsuf_ok⟩
    let pLoc := resolvePoolLocus (traceAdapter adp) (w, tr) fb (some (c.locus, c.q)) (tokenWeightedLoci t 1)
    let c' : OutChState nM nC nCV Locus :=
      { c with q := c.q + t.amount
             , refScale := if c.q > 0 then fmax c.refScale t.refScale else t.refScale
             , locus := pLoc.2
             , openLocus := if c.q > 0 then c.openLocus else pLoc.2
             , fedThisTick := true, availDt := fmax c.availDt (clampNonneg (fmin t.remDt tickDt))
             , activeSpan := if c.q > 0 then fmax c.activeSpan (fmin t.effSpan (clampNonneg (fmin t.remDt tickDt)))
                             else fmin t.effSpan (clampNonneg (fmin t.remDt tickDt))
             , arrivals := recordArrival t.locus t.amount (clampNonneg (fmin t.remDt tickDt))
                 (fmin t.effSpan (clampNonneg (fmin t.remDt tickDt))) c.arrivals
             , zeroHops := if c.q > 0 then max c.zeroHops t.zeroHops else t.zeroHops
             , zeroRejected := refillRejections c.q t.amount c.zeroRejected t.zeroRejected }
    refine ⟨pLoc.1.1, pLoc.1.2, suf, c', rfl, hsuf_eq, hsuf_ok, rfl, rfl, rfl, hopen⟩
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

/-! ## 3. Dormant `B_eff = 0` `OUT` Exclusion from Stage-2 Wave & `vrWakeOutChannels` Gating -/

/-- Any dormant `OUT` channel with `effB = .finite 0` is strictly excluded from Stage-2
`stage2Candidates` (never stepped passively), and `vrWakeOutChannels` is an exact no-op emitting
zero callbacks whenever no open `OUT` channel has `woken = true`. -/
@[ogmr_prop lifecycle_cancel_wake 30 "Dormant Zero-Bandwidth OUT Exclusion from Stage-2 Wave"]
theorem engine_dormant_zero_bw_out_and_wake {nM nC nCV : Nat}
    (cg : CoreGraph nM nC nCV) {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) :
    -- (1) `effB = .finite 0` `OUT` channels never appear in `stage2Candidates`
    (∀ (r : RunState nM nC nCV Locus) (se : List Nat) (cid : Nat),
      (∀ c ∈ r.outChannels, c.channelId = cid → c.effB = .finite 0) →
      ∀ rk prio, ((rk, prio), Stage2Choice.outCh cid) ∉ stage2Candidates cg r se) ∧
    -- (2) `vrWakeOutChannels` is an exact no-op when no open `OUT` channel has `woken = true`
    (∀ (vr : VerifiedRun cg W Locus) (dt : Rat),
      (∀ c ∈ vr.run.outChannels, c.closed = true ∨ c.woken = false) →
      vrWakeOutChannels adp vr dt = vr) := by
  refine ⟨?_, ?_⟩
  · intro r se cid hzero rk prio hmem
    unfold stage2Candidates at hmem
    rw [List.mem_append] at hmem
    cases hmem with
    | inl h1 =>
      rw [List.mem_filterMap] at h1
      rcases h1 with ⟨b, _, hb⟩
      split at hb <;> cases hb
    | inr h2 =>
      rw [List.mem_filterMap] at h2
      rcases h2 with ⟨c, hc, hce⟩
      split at hce
      · split at hce
        · rename_i hinf
          cases hce
          have hz := hzero c hc rfl
          rw [hz] at hinf; cases hinf
        · split at hce
          · rename_i hne
            cases hce
            have hz := hzero c hc rfl
            simp [hz] at hne
          · cases hce
      · cases hce
  · intro vr dt hno
    unfold vrWakeOutChannels
    have hnil : vr.run.outChannels.filterMap (fun c => if (!c.closed && c.woken) = true then some c.channelId else none) = [] := by
      have hgen : ∀ (cs : List (OutChState nM nC nCV Locus)),
          (∀ c ∈ cs, c.closed = true ∨ c.woken = false) →
          cs.filterMap (fun c => if (!c.closed && c.woken) = true then some c.channelId else none) = [] := by
        intro cs; induction cs with
        | nil => intro _; rfl
        | cons c cs ih =>
          intro h
          have hc := h c (List.Mem.head _)
          simp only [List.filterMap_cons]
          cases hc with
          | inl hcl => simp only [hcl, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih (fun x hx => h x (List.Mem.tail _ hx))
          | inr hwk => simp only [hwk, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact ih (fun x hx => h x (List.Mem.tail _ hx))
      exact hgen vr.run.outChannels hno
    rw [hnil]; rfl

/-! ## 4. Early depletion of impulses and continuous carry -/

private theorem traceAdapter_vrCallOutStep_stepCh {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (ctxId runId cid : Nat) (m0 : Fin nM) (cId : Fin nC) (params : List Rat)
    (dtActual dq budget : Rat) (loc : Locus) (srcTag : Nat)
    (hdq : dq > 0) :
    let stepInfo : ChannelStepInfo nM nC Locus :=
      { channel := mkCh ctxId runId cid, direction := .out, measureId := m0
      , conceptId := some cId, params := params, dTau := dtActual
      , budget := .finite budget, locus := loc, sourceTag := srcTag }
    let res := vrCallOutStep (traceAdapter adp) (w, tr) false ctxId runId cid m0 cId params dtActual dq budget loc srcTag
    res.2 = (adp.stepChannel w stepInfo).2 ∧
    ∃ diagSuf, res.1.2 = tr ++ (.stepCh stepInfo :: diagSuf) := by
  dsimp only
  unfold vrCallOutStep
  simp only [hdq, decide_true, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let stepInfo : ChannelStepInfo nM nC Locus :=
    { channel := mkCh ctxId runId cid, direction := .out, measureId := m0
    , conceptId := some cId, params := params, dTau := dtActual
    , budget := .finite budget, locus := loc, sourceTag := srcTag }
  let w0 := (adp.stepChannel w stepInfo).1
  let rep := (adp.stepChannel w stepInfo).2
  let d1 : List (CallbackEvent nM nC Locus) :=
    if (decide (rep.amount < 0) || decide (rep.amount > budget)) = true then
      [.diag { code := .consumedClamped, channel := some (mkCh ctxId runId cid)
             , reported := rep.amount, clamped := fclamp rep.amount 0 budget }]
    else []
  let d2 : List (CallbackEvent nM nC Locus) :=
    if (rep.matchList.any (fun r => decide (r.gain < 0)) ||
        decide (sumList (rep.matchList.map (fun r => clampNonneg r.gain)) > 1)) = true then
      [.diag { code := .matchGainClamped, channel := some (mkCh ctxId runId cid)
             , reported := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
             , clamped := fclamp (sumList (rep.matchList.map (fun r => clampNonneg r.gain))) 0 1 }]
    else []
  refine ⟨rfl, d1 ++ d2, ?_⟩
  change (if (rep.matchList.any (fun r => decide (r.gain < 0)) ||
            decide (sumList (rep.matchList.map (fun r => clampNonneg r.gain)) > 1)) = true then
            (traceAdapter adp).onDiagnostic
              (if (decide (rep.amount < 0) || decide (rep.amount > budget)) = true then
                (traceAdapter adp).onDiagnostic (w0, tr ++ [.stepCh stepInfo])
                  { code := .consumedClamped, channel := some (mkCh ctxId runId cid)
                  , reported := rep.amount, clamped := fclamp rep.amount 0 budget }
              else (w0, tr ++ [.stepCh stepInfo]))
              { code := .matchGainClamped, channel := some (mkCh ctxId runId cid)
              , reported := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
              , clamped := fclamp (sumList (rep.matchList.map (fun r => clampNonneg r.gain))) 0 1 }
          else
            if (decide (rep.amount < 0) || decide (rep.amount > budget)) = true then
              (traceAdapter adp).onDiagnostic (w0, tr ++ [.stepCh stepInfo])
                { code := .consumedClamped, channel := some (mkCh ctxId runId cid)
                , reported := rep.amount, clamped := fclamp rep.amount 0 budget }
            else (w0, tr ++ [.stepCh stepInfo])).2 = tr ++ (.stepCh stepInfo :: (d1 ++ d2))
  by_cases h1 : (decide (rep.amount < 0) || decide (rep.amount > budget)) = true <;>
    by_cases h2 : (rep.matchList.any (fun r => decide (r.gain < 0)) ||
      decide (sumList (rep.matchList.map (fun r => clampNonneg r.gain)) > 1)) = true <;>
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, d1, d2, traceAdapter, List.append_assoc, List.append_nil, List.cons_append, List.nil_append]

private theorem traceAdapter_routeMatchList_append {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (tr : List (CallbackEvent nM nC Locus))
    (originChId : Nat) (m0 : Fin nM) (ic : Bool) (sk : StreamKey) (rdt : Rat)
    (matchEdges : List (CoreEdge nCV)) (items : List (MatchReport Locus × Rat))
    (bs : List (IntBuf nM nCV Locus)) (ts : List (Token nM nCV Locus))
    (slotIdx zh : Nat) (rs : Rat) :
    ∃ suf, (routeMatchList (traceAdapter adp) (w, tr) originChId m0 ic sk rdt matchEdges items bs ts slotIdx zh rs).1.2 =
      tr ++ suf := by
  induction items generalizing w tr bs ts slotIdx with
  | nil => exact ⟨[], by simp [routeMatchList]⟩
  | cons p rest ih =>
    rcases p with ⟨rep, mu⟩
    unfold routeMatchList
    dsimp only [routeSupported, List.isEmpty_nil]
    rcases traceAdapter_routeAllocated_no_conceptStep adp w tr m0 rep.hitLocus ic (.matchSlot originChId sk slotIdx) rdt
      (allocateEdges matchEdges mu).1 bs [] zh rs with ⟨s1, hs1, _⟩
    let rt := routeAllocated (traceAdapter adp) (w, tr) m0 rep.hitLocus ic (.matchSlot originChId sk slotIdx) rdt
      (allocateEdges matchEdges mu).1 bs [] zh rs
    rcases ih rt.1.1 rt.1.2 rt.2.1 ts (slotIdx + 1) with ⟨s2, hs2⟩
    exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

private theorem traceAdapter_foldl_emitUnhandled_append {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vVal : Nat) (mc : Bool) (sk : StreamKey)
    (m0 : Fin nM) (rdt : Rat) (srcTag ctxId runId : Nat)
    (items : List (Nat × Locus × Rat))
    (w : W) (tr : List (CallbackEvent nM nC Locus)) (nid : Nat) (chs : List (UnhandledChState nM Locus)) :
    ∃ suf, (items.foldl (fun (acc : (W × List (CallbackEvent nM nC Locus)) × Nat × List (UnhandledChState nM Locus)) ip =>
        let mpk : Option UnhandledKey := if mc then some (UnhandledKey.matchSpill vVal ip.1 sk) else none
        emitUnhandled (traceAdapter adp) acc.1 acc.2.1 acc.2.2 m0 rdt ip.2.2 ip.2.1 mpk srcTag ctxId runId)
        ((w, tr), nid, chs)).1.2 = tr ++ suf := by
  induction items generalizing w tr nid chs with
  | nil => exact ⟨[], by simp⟩
  | cons ip rest ih =>
    simp only [List.foldl_cons]
    let mpk : Option UnhandledKey := if mc then some (UnhandledKey.matchSpill vVal ip.1 sk) else none
    rcases traceAdapter_emitUnhandled_no_conceptStep adp w tr nid chs m0 rdt ip.2.2 ip.2.1 mpk srcTag ctxId runId with ⟨s1, hs1, _⟩
    let eu := emitUnhandled (traceAdapter adp) (w, tr) nid chs m0 rdt ip.2.2 ip.2.1 mpk srcTag ctxId runId
    rcases ih eu.1.1 eu.1.2 eu.2.1 eu.2.2 with ⟨s2, hs2⟩
    exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

private theorem mem_allocateFlow_edge {nCV : Nat} (es : List (CoreEdge nCV)) (dq : Rat)
    {p : CoreEdge nCV × Rat} (hp : p ∈ allocateFlow es dq) : p.1 ∈ es := by
  unfold allocateFlow at hp
  dsimp only at hp
  split at hp <;> {
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨e, he, rfl⟩
    exact he
  }

private theorem mem_allocateEdges_edge {nCV : Nat} (es : List (CoreEdge nCV)) (amt : Rat)
    {p : CoreEdge nCV × Rat} (hp : p ∈ (allocateEdges es amt).1) : p.1 ∈ es := by
  unfold allocateEdges at hp
  dsimp only at hp
  split at hp <;> {
    dsimp only at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨e, he, rfl⟩
    exact he
  }

private theorem routeAllocated_tokens_provenance {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (m0 : Fin nM) (loc : Locus) (ic : Bool)
    (sk : StreamKey) (rdt : Rat) (al : List (CoreEdge nCV × Rat))
    (bs : List (IntBuf nM nCV Locus)) (ts : List (Token nM nCV Locus)) (zh : Nat) (rs : Rat)
    (zr : List (ZeroVisit nCV Locus) := []) (spanDt : Option Rat := none) (credit : Bool := true) :
    ∃ added, (routeAllocated adp w m0 loc ic sk rdt al bs ts zh rs zr spanDt credit).2.2 = added ++ ts ∧
      ∀ t ∈ added, t.remDt = rdt ∧ t.spanDt = spanDt.getD (continuousSpan ic rdt) ∧ t.streamKey = sk ∧ ∃ p ∈ al, t.targetNode = p.1.toNode := by
  induction al generalizing w bs ts with
  | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
    rcases p with ⟨e, sh⟩
    unfold routeAllocated
    by_cases hsh : sh = 0
    · simp only [hsh, ↓reduceIte]
      rcases ih w bs ts with ⟨added, hEq, hProp⟩
      exact ⟨added, hEq, fun t ht => by
        rcases hProp t ht with ⟨hr, hspan, hsk, q, hq, htgt⟩
        exact ⟨hr, hspan, hsk, q, List.Mem.tail _ hq, htgt⟩⟩
    · simp only [hsh, ↓reduceIte]
      cases e.bandwidth with
      | infinite =>
        let tok : Token nM nCV Locus :=
          { targetNode := e.toNode, measureId := m0, amount := sh, refScale := rs
          , locus := loc, isContinuous := ic, streamKey := sk, remDt := rdt, spanDt := spanDt.getD (continuousSpan ic rdt)
          , zeroHops := zh, zeroRejected := zr, cleanCredit := credit && zr.isEmpty }
        rcases ih w bs (tok :: ts) with ⟨added, hEq, hProp⟩
        refine ⟨added ++ [tok], by rw [hEq, List.append_assoc]; rfl, fun t ht => ?_⟩
        rw [List.mem_append, List.mem_singleton] at ht
        cases ht with
        | inl hm =>
          rcases hProp t hm with ⟨hr, hspan, hsk, q, hq, htgt⟩
          exact ⟨hr, hspan, hsk, q, List.Mem.tail _ hq, htgt⟩
        | inr htok =>
          subst htok
          exact ⟨rfl, rfl, rfl, (e, sh), List.Mem.head _, rfl⟩
      | finite b =>
        cases addToIntBuf adp w e.edgeId m0 sh loc rdt (arrivalSpan ic rdt spanDt) bs with
        | none =>
          rcases ih w _ ts with ⟨added, hEq, hProp⟩
          exact ⟨added, hEq, fun t ht => by
            rcases hProp t ht with ⟨hr, hspan, hsk, q, hq, htgt⟩
            exact ⟨hr, hspan, hsk, q, List.Mem.tail _ hq, htgt⟩⟩
        | some q =>
          rcases ih q.1 q.2 ts with ⟨added, hEq, hProp⟩
          exact ⟨added, hEq, fun t ht => by
            rcases hProp t ht with ⟨hr, hspan, hsk, r, hr', htgt⟩
            exact ⟨hr, hspan, hsk, r, List.Mem.tail _ hr', htgt⟩⟩

private theorem routeMatchList_tokens_provenance {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (originChId : Nat) (m0 : Fin nM) (ic : Bool)
    (sk : StreamKey) (rdt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat)) (bs : List (IntBuf nM nCV Locus))
    (ts : List (Token nM nCV Locus)) (slotIdx zh : Nat) (rs : Rat) :
    ∃ added, (routeMatchList adp w originChId m0 ic sk rdt matchEdges items bs ts slotIdx zh rs).2.2.1 = added ++ ts ∧
      ∀ t ∈ added, t.remDt = rdt ∧
        (∃ k, t.streamKey = StreamKey.matchSlot originChId sk k) ∧
        (∃ e ∈ matchEdges, t.targetNode = e.toNode) := by
  induction items generalizing w bs ts slotIdx with
  | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
    rcases p with ⟨rep, mu⟩
    unfold routeMatchList; dsimp only [routeSupported, List.isEmpty_nil]
    rcases routeAllocated_tokens_provenance adp w m0 rep.hitLocus ic (.matchSlot originChId sk slotIdx) rdt
      (allocateEdges matchEdges mu).1 bs [] zh rs with ⟨a1, hEq1, hProp1⟩
    let rt := routeAllocated adp w m0 rep.hitLocus ic (.matchSlot originChId sk slotIdx) rdt
      (allocateEdges matchEdges mu).1 bs [] zh rs
    rcases ih rt.1 rt.2.1 ts (slotIdx + 1) with ⟨a2, hEq2, hProp2⟩
    refine ⟨a1 ++ a2, ?_, fun t ht => ?_⟩
    · change rt.2.2 ++ _ = (a1 ++ a2) ++ ts
      have hrtEq : rt.2.2 = a1 := by simpa using hEq1
      rw [hrtEq, hEq2, List.append_assoc]
    · rw [List.mem_append] at ht
      cases ht with
      | inl hm1 =>
        rcases hProp1 t hm1 with ⟨hr, _, hsk, q, hq, htgt⟩
        exact ⟨hr, ⟨slotIdx, hsk⟩, q.1, mem_allocateEdges_edge matchEdges mu hq, htgt⟩
      | inr hm2 => exact hProp2 t hm2

private theorem pred_letIn_fst {W R α : Type} (P : W → Prop) (x : α) (f : α → W × R)
    (h : ∀ a, a = x → P (f a).1) : P (letIn x f).1 :=
  h x rfl

private theorem pred_letIn_both {W R α : Type} (P : W × R → Prop) (x : α) (f : α → W × R)
    (h : ∀ a, a = x → P (f a)) : P (letIn x f) :=
  h x rfl

/-- An impulse opens a finite-bandwidth `OUT(concept)` channel with `streamKey = none`.
When $b > 0$ and $0 < Q < b \cdot \Delta\tau$, `vrSettleOutChAt`
(1) computes exact active duration $\Delta\tau_{\text{actual}} = Q / b \in (0, \Delta\tau)$, exact
slice $\Delta q = Q$ ($q_{\text{after}} = 0$), and exact strictly positive remaining window
$\Delta\tau_{\text{close}} = \Delta\tau - Q / b > 0$;
(2) invokes `adp.stepChannel` with exact `dTau = Q / b` and `budget = (1 - W_flow) * Q`, and emits
`closeChannel` (`BY_WORLD` if `shouldClose`, else `DEPLETED`);
(3) updates the settled channel in `outChannels` to `q = 0`, `locus = finalLoc`, `closed = true`, `steppedThisTick = true`, `woken = false`; and
(4) decomposes `res.run.pendingTokens` positionally as `restToks ++ matchToks ++ flowToks ++ vr.run.pendingTokens`,
where every `FLOW` token targets a `.flow` exit with `remDt = dt`, `spanDt = dtActual` and `streamKey = ch.flowStreamKey`,
every `MATCH` token targets a `.match_` exit with `remDt = dtClose` and `StreamKey.matchSlot ch.channelId ch.flowStreamKey k`, and
every `REST` token targets a `.rest` exit with `remDt = dtClose` and `streamKey = ch.flowStreamKey`. -/
@[ogmr_prop lifecycle_pipeline 60 "Early Depletion Exact Duration (Q / B) and Remaining Close Window"]
theorem engine_out_early_depletion_exact_time {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg (W × List (CallbackEvent nM nC Locus)) Locus)
    (targetChId : Nat) (pre : List (OutChState nM nC nCV Locus))
    (ch : OutChState nM nC nCV Locus) (suf : List (OutChState nM nC nCV Locus))
    (b dTau : Rat) (forceCloseIfEmpty : Bool)
    (hsp : splitActiveOutCh targetChId vr.run.outChannels = some (pre, ch, suf))
    (hb_eq : ch.effB = .finite b) (hb : (0 : Rat) < b)
    (hQpos : (0 : Rat) < ch.q) (hlt : ch.q < b * clampNonneg dTau)
    (himpulse : ch.streamKey = none) :
    let dt := clampNonneg dTau
    let dtActual := ch.q / b
    let dq := sliceQty ch.q dtActual (.finite b)
    let dtClose := clampNonneg (dt - dtActual)
    let W_flow : Rat := fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1
    let stepInfo : ChannelStepInfo nM nC Locus :=
      { channel := mkCh vr.run.contextId vr.run.runId ch.channelId, direction := .out, measureId := ch.measureId
      , conceptId := some ch.conceptId, params := ch.params, dTau := dtActual
      , budget := .finite ((1 - W_flow) * ch.q), locus := ch.locus, sourceTag := vr.run.sourceTag }
    let stepRep := (adp.stepChannel vr.world.1 stepInfo).2
    let finalLoc := stepRep.newLocus.getD ch.locus
    let closeInfo : ChannelCloseInfo nM nC Locus :=
      { channel := mkCh vr.run.contextId vr.run.runId ch.channelId, direction := .out, measureId := ch.measureId
      , conceptId := some ch.conceptId
      , reason := if stepRep.shouldClose then .byWorld else .depleted
      , params := ch.params, locus := finalLoc, sourceTag := vr.run.sourceTag }
    let res := vrSettleOutChAt (traceAdapter adp) vr targetChId dTau forceCloseIfEmpty false
    (0 : Rat) < dtActual ∧
    dtActual < dt ∧
    dq = ch.q ∧
    ch.q - dq = 0 ∧
    dtClose = dt - dtActual ∧
    (0 : Rat) < dtClose ∧
    (∃ sufTr, res.world.2 = vr.world.2 ++ sufTr ∧
              CallbackEvent.stepCh stepInfo ∈ sufTr ∧
              CallbackEvent.closeCh closeInfo ∈ sufTr) ∧
    res.run.outChannels = pre ++ ({ ch with q := 0, locus := finalLoc, closed := true, steppedThisTick := true, woken := false, zeroRejected := [], arrivals := [] } :: suf) ∧
    (∃ restToks matchToks flowToks,
      res.run.pendingTokens = restToks ++ matchToks ++ flowToks ++ vr.run.pendingTokens ∧
      (∀ t ∈ flowToks, t.remDt = dt ∧ t.spanDt = dtActual ∧ t.streamKey = ch.flowStreamKey ∧
        ∃ e ∈ coreExitEdges cg ch.nodeId .flow, t.targetNode = e.toNode) ∧
      (∀ t ∈ matchToks, t.remDt = dtClose ∧
        (∃ k, t.streamKey = StreamKey.matchSlot ch.channelId ch.flowStreamKey k) ∧
        ∃ e ∈ coreExitEdges cg ch.nodeId .match_, t.targetNode = e.toNode) ∧
      (∀ t ∈ restToks, t.remDt = dtClose ∧ t.streamKey = ch.flowStreamKey ∧
        ∃ e ∈ coreExitEdges cg ch.nodeId .rest, t.targetNode = e.toNode)) := by
  dsimp only
  have hbne : b ≠ 0 := Rat.ne_of_gt hb
  have hbinv_pos : (0 : Rat) < b⁻¹ := by
    have hp := OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩
    exact Rat.lt_iff_le_and_ne.mpr ⟨hp.1, hp.2⟩
  have hdtAct_pos : (0 : Rat) < ch.q / b := by
    rw [Rat.div_def]
    have hm := OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt hQpos, Rat.ne_of_lt hQpos⟩ ⟨Rat.le_of_lt hbinv_pos, Rat.ne_of_lt hbinv_pos⟩
    exact Rat.lt_iff_le_and_ne.mpr ⟨hm.1, hm.2⟩
  have hdtAct_lt : ch.q / b < clampNonneg dTau := by
    have hmul := OGMR.mul_lt_mul_of_pos_right (α := Rat)
      ⟨Rat.le_of_lt hlt, Rat.ne_of_lt hlt⟩ ⟨Rat.le_of_lt hbinv_pos, Rat.ne_of_lt hbinv_pos⟩
    change ch.q * b⁻¹ ≺ (b * clampNonneg dTau) * b⁻¹ at hmul
    rw [Rat.mul_comm b (clampNonneg dTau), Rat.mul_assoc, Rat.mul_inv_cancel b hbne, Rat.mul_one, ← Rat.div_def] at hmul
    exact Rat.lt_iff_le_and_ne.mpr ⟨hmul.1, hmul.2⟩
  have hdt_pos : (0 : Rat) < clampNonneg dTau :=
    Rat.lt_iff_le_and_ne.mpr ⟨Rat.le_trans (Rat.le_of_lt hdtAct_pos) (Rat.le_of_lt hdtAct_lt), fun h => by
      rw [← h] at hdtAct_lt; exact Rat.not_lt.mpr (Rat.le_of_lt hdtAct_pos) hdtAct_lt⟩
  have hbdt : b * (ch.q / b) = ch.q := by
    rw [Rat.div_def, Rat.mul_comm ch.q b⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel b hbne, Rat.one_mul]
  have hdq : sliceQty ch.q (ch.q / b) (.finite b) = ch.q := by
    change fmin ch.q (b * (ch.q / b)) = ch.q
    rw [hbdt]; exact fmin_eq_left (α := Rat) Rat.le_refl
  have hqself : ch.q - ch.q = 0 := by
    rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
  have hqafter0 : ch.q - sliceQty ch.q (ch.q / b) (.finite b) = 0 := by
    rw [hdq]; exact hqself
  have hdiff_pos : (0 : Rat) < clampNonneg dTau - ch.q / b := by
    have h1 := (Rat.add_lt_add_left (c := -(ch.q / b))).mpr hdtAct_lt
    rw [Rat.add_comm (-(ch.q / b)), Rat.add_neg_cancel, Rat.add_comm (-(ch.q / b)), ← Rat.sub_eq_add_neg] at h1
    exact h1
  have hdtClose : clampNonneg (clampNonneg dTau - ch.q / b) = clampNonneg dTau - ch.q / b :=
    clampNonneg_of_nonneg (Rat.le_of_lt hdiff_pos)
  have hcb : clampBandwidth (.finite b) = .finite b := by
    unfold clampBandwidth
    change Bandwidth.finite (clampNonneg b) = Bandwidth.finite b
    rw [clampNonneg_of_nonneg (Rat.le_of_lt hb)]
  have hsupport : outSupport ch (clampNonneg dTau) (.finite b) = [] := by
    simp [outSupport, himpulse]
  have hcanEarly : (ch.streamKey.isNone || !ch.fedThisTick) = true := by simp [himpulse]
  have hcanCloseDt : (forceCloseIfEmpty || ch.streamKey.isNone ||
      (!ch.fedThisTick && decide (clampNonneg dTau > 0) && !(!vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run))) = true := by
    simp [himpulse]
  have hneInf : ch.effB ≠ .infinite := by rw [hb_eq]; intro h; cases h
  have hUnfold :
      (vrSettleOutChAt (traceAdapter adp) vr targetChId dTau forceCloseIfEmpty false).world =
        (vrSettleOutChWorldRun (traceAdapter adp) vr pre ch suf dTau forceCloseIfEmpty false dTau).1 ∧
      (vrSettleOutChAt (traceAdapter adp) vr targetChId dTau forceCloseIfEmpty false).run =
        (vrSettleOutChWorldRun (traceAdapter adp) vr pre ch suf dTau forceCloseIfEmpty false dTau).2 := by
    unfold vrSettleOutChAt
    split
    · rename_i hnone; rw [hsp] at hnone; cases hnone
    · rename_i pre' ch' suf' hsome
      rw [hsp] at hsome; injection hsome with hp; injection hp with h1 hp2; injection hp2 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨rfl, rfl⟩
  let W_flow : Rat := fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1
  let stepInfo : ChannelStepInfo nM nC Locus :=
    { channel := mkCh vr.run.contextId vr.run.runId ch.channelId, direction := .out, measureId := ch.measureId
    , conceptId := some ch.conceptId, params := ch.params, dTau := ch.q / b
    , budget := .finite ((1 - W_flow) * ch.q), locus := ch.locus, sourceTag := vr.run.sourceTag }
  let stepRep := (adp.stepChannel vr.world.1 stepInfo).2
  let finalLoc := stepRep.newLocus.getD ch.locus
  let closeInfo : ChannelCloseInfo nM nC Locus :=
    { channel := mkCh vr.run.contextId vr.run.runId ch.channelId, direction := .out, measureId := ch.measureId
    , conceptId := some ch.conceptId
    , reason := if stepRep.shouldClose then .byWorld else .depleted
    , params := ch.params, locus := finalLoc, sourceTag := vr.run.sourceTag }
  let P : (W × List (CallbackEvent nM nC Locus)) × RunState nM nC nCV Locus → Prop := fun wr =>
      (∃ sufTr, wr.1.2 = vr.world.2 ++ sufTr ∧
                CallbackEvent.stepCh stepInfo ∈ sufTr ∧
                CallbackEvent.closeCh closeInfo ∈ sufTr) ∧
      wr.2.outChannels = pre ++ ({ ch with q := 0, locus := finalLoc, closed := true, steppedThisTick := true, woken := false, zeroRejected := [], arrivals := [] } :: suf) ∧
      (∃ restToks matchToks flowToks,
        wr.2.pendingTokens = restToks ++ matchToks ++ flowToks ++ vr.run.pendingTokens ∧
        (∀ t ∈ flowToks, t.remDt = clampNonneg dTau ∧ t.spanDt = ch.q / b ∧ t.streamKey = ch.flowStreamKey ∧
          ∃ e ∈ coreExitEdges cg ch.nodeId .flow, t.targetNode = e.toNode) ∧
        (∀ t ∈ matchToks, t.remDt = clampNonneg (clampNonneg dTau - ch.q / b) ∧
          (∃ k, t.streamKey = StreamKey.matchSlot ch.channelId ch.flowStreamKey k) ∧
          ∃ e ∈ coreExitEdges cg ch.nodeId .match_, t.targetNode = e.toNode) ∧
        (∀ t ∈ restToks, t.remDt = clampNonneg (clampNonneg dTau - ch.q / b) ∧ t.streamKey = ch.flowStreamKey ∧
          ∃ e ∈ coreExitEdges cg ch.nodeId .rest, t.targetNode = e.toNode))
  have hexec : P (vrSettleOutChWorldRun (traceAdapter adp) vr pre ch suf dTau forceCloseIfEmpty false dTau) := by
    unfold vrSettleOutChWorldRun
    dsimp only
    apply pred_letIn_both P; intro outCall houtCall
    apply pred_letIn_both P; intro rt1 hrt1
    apply pred_letIn_both P; intro rm2 hrm2
    apply pred_letIn_both P; intro rt3 hrt3
    apply pred_letIn_both P; intro eu2 heu2
    apply pred_letIn_both P; intro eu3 heu3
    dsimp only [P]
    simp only [hsupport, lastEndRem, List.getLast?_nil, activeDuration, serviceDuration, List.isEmpty_nil, routeSupported, outDuration, hdtAct_pos, Bool.not_true, Bool.false_and, ite_self, Bool.false_eq_true, ↓reduceIte, hb_eq, hcb, hb, decide_true, Bool.true_and, hcanEarly, hlt,
               hdq, hqself, Bool.not_false, hcanCloseDt, Bool.and_true, Bool.or_true] at houtCall hrt1 hrm2 hrt3 ⊢
    have hcall := traceAdapter_vrCallOutStep_stepCh adp vr.world.1 vr.world.2 vr.run.contextId vr.run.runId ch.channelId
      ch.measureId ch.conceptId ch.params (ch.q / b) ch.q ((1 - W_flow) * ch.q) ch.locus vr.run.sourceTag hQpos
    rw [← houtCall] at hcall
    rcases hcall with ⟨hrep_eq, diagSuf, htr1⟩
    refine ⟨?_, ?_, ?_⟩
    · -- Trace contains both exact stepCh and closeCh
      rcases traceAdapter_routeAllocated_no_conceptStep adp outCall.1.1 outCall.1.2 _ _ _ _ _ _ _ _ _ _ _ _ _ with ⟨sRt1, hsRt1, _⟩
      rw [← hrt1] at hsRt1
      rcases traceAdapter_routeMatchList_append adp rt1.1.1 rt1.1.2 _ _ _ _ _ _ _ _ _ _ _ _ with ⟨sRm2, hsRm2⟩
      rw [← hrm2] at hsRm2
      rcases traceAdapter_routeAllocated_no_conceptStep adp rm2.1.1 rm2.1.2 _ _ _ _ _ _ _ _ _ _ _ _ _ with ⟨sRt3, hsRt3, _⟩
      rw [← hrt3] at hsRt3
      rcases traceAdapter_foldl_emitUnhandled_append adp _ _ _ _ _ _ _ _ _ rt3.1.1 rt3.1.2 _ _ with ⟨sEu2, hsEu2⟩
      rw [← heu2] at hsEu2
      rcases traceAdapter_emitUnhandled_no_conceptStep adp eu2.1.1 eu2.1.2 _ _ _ _ _ _ _ _ _ _ with ⟨sEu3, hsEu3, _⟩
      rw [← heu3] at hsEu3
      refine ⟨(.stepCh stepInfo :: diagSuf) ++ sRt1 ++ sRm2 ++ sRt3 ++ sEu2 ++ sEu3 ++ [.closeCh closeInfo], ?_, ?_, ?_⟩
      · change eu3.1.2 ++ [.closeCh { channel := mkCh vr.run.contextId vr.run.runId ch.channelId, direction := .out, measureId := ch.measureId
                                    , conceptId := some ch.conceptId
                                    , reason := if outCall.2.shouldClose then .byWorld else .depleted
                                    , params := ch.params, locus := outCall.2.newLocus.getD ch.locus
                                    , sourceTag := vr.run.sourceTag }] = _
        rw [hrep_eq, hsEu3, hsEu2, hsRt3, hsRm2, hsRt1, htr1]
        simp [closeInfo, finalLoc, stepRep, stepInfo, List.append_assoc]
      · simp
      · simp
    · -- Settled outChannels entry
      have hneInf' : Bandwidth.finite b ≠ Bandwidth.infinite := by intro h; cases h
      simp [hneInf', hrep_eq, finalLoc, stepRep, stepInfo, channelStep]; rfl
    · -- Positional and per-exit provenance-preserving downstream token handoff
      rcases routeAllocated_tokens_provenance (traceAdapter adp) outCall.1 ch.measureId
        (outCall.2.newLocus.getD ch.locus) _ ch.flowStreamKey (clampNonneg dTau)
        (allocateFlow (coreExitEdges cg ch.nodeId .flow) ch.q) vr.run.intBufs vr.run.pendingTokens
        _ _ _ (some (continuousSpan true (ch.q / b))) _ with ⟨flowToks, hFlowEq, hFlowProp⟩
      rw [← hrt1] at hFlowEq
      rcases routeMatchList_tokens_provenance (traceAdapter adp) rt1.1 ch.channelId ch.measureId
        _ ch.flowStreamKey (clampNonneg (clampNonneg dTau - ch.q / b))
        (coreExitEdges cg ch.nodeId .match_) _ rt1.2.1 rt1.2.2 0 _ _ with ⟨matchToks, hMatchEq, hMatchProp⟩
      rw [← hrm2] at hMatchEq
      rcases routeAllocated_tokens_provenance (traceAdapter adp) rm2.1 ch.measureId
        (outCall.2.newLocus.getD ch.locus) _ ch.flowStreamKey (clampNonneg (clampNonneg dTau - ch.q / b))
        (allocateEdges (coreExitEdges cg ch.nodeId .rest) _).1 rm2.2.1 rm2.2.2.1 _ _ _ _ _ with ⟨restToks, hRestEq, hRestProp⟩
      rw [← hrt3] at hRestEq
      refine ⟨restToks, matchToks, flowToks, ?_, ?_, hMatchProp, ?_⟩
      · change rt3.2.2 = restToks ++ matchToks ++ flowToks ++ vr.run.pendingTokens
        rw [hRestEq, hMatchEq, hFlowEq, List.append_assoc, List.append_assoc]
      · intro t ht
        rcases hFlowProp t ht with ⟨hr, hspan, hsk, q, hq, htgt⟩
        exact ⟨hr, hspan, hsk, q.1, mem_allocateFlow_edge _ _ hq, htgt⟩
      · intro t ht
        rcases hRestProp t ht with ⟨hr, _, hsk, q, hq, htgt⟩
        exact ⟨hr, hsk, q.1, mem_allocateEdges_edge _ _ hq, htgt⟩
  exact ⟨hdtAct_pos, hdtAct_lt, hdq, hqafter0, hdtClose, by rw [hdtClose]; exact hdiff_pos,
         by rw [hUnfold.1]; exact hexec.1,
         by rw [hUnfold.2]; exact hexec.2.1,
         by rw [hUnfold.2]; exact hexec.2.2⟩

private theorem carryTimes (dt : Rat) :
    (kernelSort [dt, dt] (fun a b => decide (b ≤ a))).eraseReps = [dt] := by
  have hs : kernelSort [dt, dt] (fun a b => decide (b ≤ a)) = [dt, dt] := by
    generalize (fun (a b : Rat) => decide (b ≤ a)) = cmp
    cbv
    split <;> rfl
  rw [hs]
  simp [List.eraseReps, List.eraseRepsBy, List.eraseRepsBy.loop]

/-- For a stream with no new arrivals and $0 < Q < b \cdot dt$, the finite relay
serves the whole balance in one interval $[0, Q/b]$. Its normalized amount is one.
The active duration and the service time both equal $Q/b$. The remaining time
$dt - Q/b$ marks the end of service. FLOW, MATCH and REST use the same interval
when the stream drains completely. -/
@[ogmr_prop lifecycle_pipeline 65 "Early Depletion of Continuous OUT Carry"]
theorem engine_out_stream_carry_early_depletion {nM nC nCV : Nat} {L : Type}
    (ch : OutChState nM nC nCV L) (sk : StreamKey) (b dt : Rat)
    (hstream : ch.streamKey = some sk) (harr : ch.arrivals = [])
    (hb : 0 < b) (hq : 0 < ch.q) (hlt : ch.q < b * dt) :
    let pieces := outSupport ch dt (.finite b)
    let active := activeDuration pieces dt
    let service := serviceDuration pieces (.finite b) ch.q active
    pieces = [⟨dt, ch.q / b, 1⟩] ∧ active = ch.q / b ∧ service = ch.q / b ∧
      sliceQty ch.q service (.finite b) = ch.q ∧ lastEndRem pieces dt = dt - ch.q / b := by
  have hspan := rat_div_pos hq hb
  have hend : ch.q / b < dt := (Rat.div_lt_iff hb).mpr (by rw [Rat.mul_comm]; exact hlt)
  have hdt : 0 < dt := Rat.lt_iff_le_and_ne.mpr
    ⟨Rat.le_trans (Rat.le_of_lt hspan) (Rat.le_of_lt hend), fun h => by
      rw [← h] at hend; exact Rat.not_lt.mpr (Rat.le_of_lt hspan) hend⟩
  have hrate := rat_div_pos hb hq
  have hcap : 1 < (b / ch.q) * dt := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ch.q⁻¹ dt, ← Rat.mul_assoc, ← Rat.div_def, Rat.lt_div_iff hq, Rat.one_mul]
    exact hlt
  have hdq : sliceQty ch.q dt (.finite b) = ch.q :=
    fmin_eq_left (α := Rat) (Rat.le_of_lt hlt)
  have hunit : ch.q / ch.q = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt hq)]
  have htime : 1 / (b / ch.q) = ch.q / b := by
    rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, ← Rat.div_def]
  have h1 : (0 : Rat) < 1 := by decide +kernel
  have hc1 := clampNonneg_of_nonneg (Rat.le_of_lt h1)
  have hz (x : Rat) : x - 0 = x := by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  have hs : outSupport ch dt (.finite b) = [⟨dt, ch.q / b, 1⟩] := by
    simp only [outSupport, hstream, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      outPipeSchedule, hdq, hunit, hc1, pipeSchedule, harr, List.map_nil, pipeVolume, hz,
      List.filter_cons, h1, List.filter_nil, decide_true, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, clampNonneg_of_nonneg (Rat.le_of_lt hdt), hdt, carryTimes, hq,
      clampNonneg_of_nonneg (Rat.le_of_lt hrate)]
    have hmin : fmin 1 (b / ch.q * dt) = (1 : Rat) :=
      fmin_eq_left (α := Rat) (Rat.le_of_lt hcap)
    have hstop : fmin dt (ch.q / b) = ch.q / b := fmin_eq_right (α := Rat) (Rat.le_of_lt hend)
    have hclamp : fclamp (1 : Rat) 0 1 = 1 :=
      fclamp_eq_self (α := Rat) (Rat.le_of_lt h1) Rat.le_refl
    simp only [List.nil_append, pipeWalk, hz, List.foldl_cons, List.foldl_nil,
      and_self, ↓reduceIte, Rat.zero_add, Rat.add_zero, Rat.lt_irrefl, false_and,
      hmin, Rat.not_le.mpr h1, hcap, hrate, htime, hstop,
      List.append_nil, joinPipePieces, List.foldr_cons, List.foldr_nil,
      boundPipe, hclamp, Rat.ne_of_gt h1]
  have hrem : 0 ≤ dt - ch.q / b := r_sub_nonneg (Rat.le_of_lt hend)
  have hd : sliceQty ch.q (ch.q / b) (.finite b) = ch.q := by
    change fmin ch.q (b * (ch.q / b)) = ch.q
    rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hb)]
    exact fmin_eq_left (α := Rat) Rat.le_refl
  dsimp only
  rw [hs]
  have hsum : sumList [ch.q / b] = ch.q / b := Rat.add_zero _
  simp [activeDuration, serviceDuration, pipeVolume, hsum, lastEndRem, Rat.add_zero,
    Rat.mul_one, clampNonneg_of_nonneg (Rat.le_of_lt hspan),
    clampNonneg_of_nonneg hrem, hd]

/-! ## 5. `EXACT_SUBSTEP` Parallel-Edge Coalescing & Head-Token Split Exactness -/

/-- Splitting a head token $t$ at any $0 \le \text{amt}_1 \le t.\text{amount}$ assigns exact
`amount = amt1` and `remDt = tau0` to the first piece. Its continuous span is `tau0`.
The split omits any zero residual when $\text{amt}_1 = t.\text{amount}$,
and otherwise preserves exact sum `t1.amount + t2.amount = t.amount` with `t2.remDt = remDt2`.
A continuous suffix retains only the unconsumed active duration. Impulses have zero span. -/
@[ogmr_prop lifecycle_pipeline 40 "Exact Substep Head-Token Splitting"]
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

/-- Coalescing compatible parallel-edge head tokens preserves `targetNode`, `measureId`, and
`isContinuous`, sums all matched amounts into the head token, and takes the maxima of `remDt` and `spanDt`
across the head and all matched tokens. Continuous LIF inputs must share both endpoints and agree on whether their histories are empty. -/
@[ogmr_prop lifecycle_pipeline 50 "Parallel-Edge Token Coalescing Exactness"]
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

/-- At a `.worldOut` node, only tokens on the same side of the `zeroHops ≥ nCV` boundary
can coalesce. A head with `zeroHops < nCV` stays exempt from the cycle dust cutoff.
The combined `refScale` is the maximum over the head and all matching tokens. Splitting
a share across parallel edges that carry the same reference scale leaves it unchanged. -/
@[ogmr_prop lifecycle_pipeline 51 "World OUT Coalescing Preserves the Cycle Boundary and Reference Scale"]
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
      obtain ⟨_, _, _, _, _, _, _, _, _, hcut⟩ := hcan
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

/-! ## 6. Stage-2 Internal Pipe Law -/

/-- Each finite pipe integrates carry and arrivals over successive constant-rate intervals.
Discharge can split at a backlog drain time. The pipe resolves its pooled locus once for
nonzero output, emits the scheduled pieces, debits their volume and retires the tick's
arrival list. Reset grants a full window only to prior backlog. -/
@[ogmr_prop lifecycle_pipeline 20 "Stage-2 Internal Queue Exact Slicing Law"]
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

/-! ## 7. Stage-3 Keep-Alive (Fuel-Truncation Safe), Dead-State Flush & Trickle Protection -/

/-- Stage-3 termination and keep-alive law: whenever any keep-alive condition holds (including
unprocessed `pendingTokens` or ready LIF nodes left by `ACTIVATION_LIMIT_HIT` fuel truncation),
`vrCheckTerminationAndFlush` is an exact no-op; once all keep-alive conditions are false on an
active Run, it flushes all non-leaking dead-state accumulators to `OUT(NONE)` and finishes with
`AllBoundaryClosed`, `physicalHeld = 0`, and `∀ v, nodeAcc v = 0`. -/
@[ogmr_prop lifecycle_termination 10 "Stage-3 Keep-Alive (Fuel-Truncation Safe) and Dead-State Flush"]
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

/-- On a positive decay interval, a subthreshold leaky LIF with live upstream supply
uses the exact model loss `rawDelta` in `decayVisit`, even below the relative dust cutoff.
With no live upstream supply, a positive cutoff flushes the full charge when the
remainder is below it. Both cases include the update of the node's decay clock. -/
@[ogmr_prop lifecycle_termination 20 "Sub-Epsilon LIF Trickle Protection Under Live Upstream"]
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

/-- A positive firing strictly reduces the firing node's own positive clean
    balance, including when the balance is smaller than the pulse. -/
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

-- Finite pipes store a share outside the zero-time queue. Bound the entire resulting
-- queue and identify the new prefix separately so old tokens cannot mask a bad emission.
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

/-- Firing cannot increase clean charge on any measure, counting every accumulator
    and pending token. A mixed pulse strictly reduces the total on its measure.
    Whenever the clean balance falls short, every newly emitted token lacks credit. -/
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

/-- Routing preserves the global upper bound on clean charge, including the
    dust cutoff, arbitrary edge splits and transfers into finite pipes. -/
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

/-- LIF integration never increases global clean charge. A token without credit
    leaves every clean accumulator unchanged even when its visit history is empty. -/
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

/-- Merging two positive rejected contributions preserves exactly the visits
    from either branch, even when the histories are disjoint. -/
@[ogmr_prop lifecycle_termination 36 "Union of Rejection Histories"]
theorem engine_mergeRejections_mem_iff {α : Type} [DecidableEq α]
    (old incoming : List α) (a k : Rat) (ha : 0 < a) (hk : 0 < k) (x : α) :
    x ∈ mergeRejections a k old incoming ↔ x ∈ old ∨ x ∈ incoming := by
  cases incoming <;> simp [mergeRejections, ha, hk, List.mem_eraseDups]

/-- A rejected token adds no fresh charge to a LIF accumulator with zero clean charge. -/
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

/-- Once fresh charge is exhausted, the pulse inherits the exact rejection list.
    Emptying the accumulator retires the history. -/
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

/-- On a positive exact-substep tick, a leaky subthreshold accumulator below the
relative epsilon cutoff with no live upstream supply is flushed by the final decay
pass even if integration has already used its entire decay allowance. -/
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

/-! ## 8. Contractive-Cycle `quantumEpsilon` Cutoff vs Acyclic DAG Tiny-Slice Preservation -/

/-- Relative dust cutoff vs acyclic DAG protection: while `t.zeroHops < nCV`, `vrRouteHeadInternal`
never triggers `quantumEpsilon` regardless of how small `t.amount` is (preserving tiny slices on
acyclic DAGs); once `t.zeroHops ≥ nCV`, `qEps > 0`, and `t.amount < qEps * t.refScale`, it flushes
`t` cleanly to `OUT(NONE)` and pops it from `pendingTokens`. -/
@[ogmr_prop lifecycle_termination 30 "Contractive-Cycle Dust Cutoff vs Acyclic DAG Tiny-Slice Preservation"]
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

/-! ## 9. `normalizeMatches` Pairwise-Ratio Preservation, `IN` Supply Cap & `LedgerMono` -/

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

/-- `normalizeMatches` preserves list length, leaves non-negative gains untouched whenever their
sum is $\le 1$, and preserves exact pairwise ratios ($g_i' \cdot g_j = g_j' \cdot g_i$) across all
pairs of non-negative entries even when proportional rescaling triggers ($\sum g > 1$). -/
@[ogmr_prop lifecycle_firewall 70 "Proportional Match-Gain Normalization and Pairwise Ratio Preservation"]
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

/-- Total finite bandwidth supply cap across all open finite-bandwidth `IN` channels for measure `m`
    over duration `dTau`. -/
def openFiniteInCapSum {nM nCV : Nat} {Locus : Type}
    (cs : List (InChState nM nCV Locus)) (m : Fin nM) (dTau : Rat) : Rat :=
  cs.foldl (fun acc c =>
    if (!c.closed) && decide (c.measureId = m) then
      match c.effB with
      | .finite b => acc + b * clampNonneg dTau
      | .infinite => acc
    else acc) 0

private theorem openFiniteInCapSum_cons {nM nCV : Nat} {Locus : Type}
    (c : InChState nM nCV Locus) (cs : List (InChState nM nCV Locus)) (m : Fin nM) (dTau : Rat) :
    openFiniteInCapSum (c :: cs) m dTau =
      (if (!c.closed) && decide (c.measureId = m) then
         match c.effB with
         | .finite b => b * clampNonneg dTau
         | .infinite => 0
       else 0) + openFiniteInCapSum cs m dTau := by
  unfold openFiniteInCapSum
  have hshift : ∀ (l : List (InChState nM nCV Locus)) (a : Rat),
      l.foldl (fun acc x =>
        if (!x.closed) && decide (x.measureId = m) then
          match x.effB with
          | .finite b => acc + b * clampNonneg dTau
          | .infinite => acc
        else acc) a =
      a + l.foldl (fun acc x =>
        if (!x.closed) && decide (x.measureId = m) then
          match x.effB with
          | .finite b => acc + b * clampNonneg dTau
          | .infinite => acc
        else acc) 0 := by
    intro l; induction l with
    | nil => intro a; exact (Rat.add_zero a).symm
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons]
      by_cases hc : ((!x.closed) && decide (x.measureId = m)) = true
      · simp only [hc, ↓reduceIte]
        cases x.effB with
        | infinite => exact ih a
        | finite b =>
          rw [ih (a + b * clampNonneg dTau), ih (0 + b * clampNonneg dTau), Rat.zero_add, Rat.add_assoc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ih a
  simp only [List.foldl_cons]
  by_cases hc : ((!c.closed) && decide (c.measureId = m)) = true
  · simp only [hc, ↓reduceIte]
    cases c.effB with
    | infinite => rw [Rat.zero_add]
    | finite b => rw [hshift cs (0 + b * clampNonneg dTau), Rat.zero_add]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rw [Rat.zero_add]

private theorem filterMap_open_nodup {nM nCV : Nat} {Locus : Type}
    (cs : List (InChState nM nCV Locus)) (hnd : (cs.map (·.channelId)).Nodup) :
    (cs.filterMap (fun c => if !c.closed then some c.channelId else none)).Nodup := by
  induction cs with
  | nil => exact List.nodup_nil
  | cons c rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    by_cases hcl : (!c.closed) = true
    · simp only [hcl, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hm
      rw [List.mem_filterMap] at hm
      rcases hm with ⟨x, hx, hopt⟩
      by_cases hxc : (!x.closed) = true
      · simp only [hxc, ↓reduceIte, Option.some.injEq] at hopt
        exact hnd.1 (by rw [← hopt]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
      · simp [hxc] at hopt
    · simp only [hcl]; exact ih hnd.2

private def inCapForIds {nM nCV : Nat} {Locus : Type}
    (cs : List (InChState nM nCV Locus)) (ids : List Nat) (m : Fin nM) (dTau : Rat) : Rat :=
  ids.foldl (fun acc cid =>
    match cs.find? (fun c => c.channelId = cid ∧ !c.closed) with
    | some ch =>
      if ch.measureId = m then
        match ch.effB with
        | .finite b => acc + b * clampNonneg dTau
        | .infinite => acc
      else acc
    | none => acc) 0

private theorem inCapForIds_cons {nM nCV : Nat} {Locus : Type}
    (cs : List (InChState nM nCV Locus)) (cid : Nat) (rest : List Nat) (m : Fin nM) (dTau : Rat) :
    inCapForIds cs (cid :: rest) m dTau =
      (match cs.find? (fun c => c.channelId = cid ∧ !c.closed) with
       | some ch =>
         if ch.measureId = m then
           match ch.effB with
           | .finite b => b * clampNonneg dTau
           | .infinite => 0
         else 0
       | none => 0) + inCapForIds cs rest m dTau := by
  unfold inCapForIds
  have hshift : ∀ (l : List Nat) (a : Rat),
      l.foldl (fun acc id0 =>
        match cs.find? (fun c => c.channelId = id0 ∧ !c.closed) with
        | some ch =>
          if ch.measureId = m then
            match ch.effB with
            | .finite b => acc + b * clampNonneg dTau
            | .infinite => acc
          else acc
        | none => acc) a =
      a + l.foldl (fun acc id0 =>
        match cs.find? (fun c => c.channelId = id0 ∧ !c.closed) with
        | some ch =>
          if ch.measureId = m then
            match ch.effB with
            | .finite b => acc + b * clampNonneg dTau
            | .infinite => acc
          else acc
        | none => acc) 0 := by
    intro l; induction l with
    | nil => intro a; exact (Rat.add_zero a).symm
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons]
      cases cs.find? (fun c => decide (c.channelId = x ∧ (!c.closed) = true)) with
      | none => exact ih a
      | some ch =>
        by_cases hm : ch.measureId = m
        · simp only [hm, ↓reduceIte]
          cases ch.effB with
          | infinite => exact ih a
          | finite b => rw [ih (a + b * clampNonneg dTau), ih (0 + b * clampNonneg dTau), Rat.zero_add, Rat.add_assoc]
        · simp only [hm, ↓reduceIte]; exact ih a
  simp only [List.foldl_cons]
  cases cs.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true)) with
  | none => rw [Rat.zero_add]
  | some ch =>
    by_cases hm : ch.measureId = m
    · simp only [hm, ↓reduceIte]
      cases ch.effB with
      | infinite => rw [Rat.zero_add]
      | finite b => rw [hshift rest (0 + b * clampNonneg dTau), Rat.zero_add]
    · simp only [hm, ↓reduceIte]; rw [Rat.zero_add]

private theorem find?_map_other_cid {nM nCV : Nat} {Locus : Type}
    (cs : List (InChState nM nCV Locus)) (cid cid' : Nat) (hne : cid' ≠ cid)
    (loc1 : Locus) (isClosing : Bool) :
    (cs.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isClosing, woken := false } else c)).find?
      (fun c => c.channelId = cid' ∧ !c.closed) =
    cs.find? (fun c => c.channelId = cid' ∧ !c.closed) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases h : c.channelId = cid
    · have h1 : decide (cid = cid' ∧ (!isClosing) = true) = false := by simp [hne.symm]
      have h2 : decide (cid = cid' ∧ (!c.closed) = true) = false := by simp [hne.symm]
      simp only [h, ↓reduceIte, h1, h2]
      exact ih
    · simp only [h, ↓reduceIte]
      cases hc : decide (c.channelId = cid' ∧ (!c.closed) = true) with
      | true => rfl
      | false => exact ih

private theorem inCapForIds_map_other {nM nCV : Nat} {Locus : Type}
    (cs : List (InChState nM nCV Locus)) (cid : Nat) (rest : List Nat) (hnotin : cid ∉ rest)
    (loc1 : Locus) (isClosing : Bool) (m : Fin nM) (dTau : Rat) :
    inCapForIds
      (cs.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isClosing, woken := false } else c))
      rest m dTau =
    inCapForIds cs rest m dTau := by
  induction rest with
  | nil => rfl
  | cons cid' xs ih =>
    have hne : cid' ≠ cid := fun h => hnotin (by rw [h]; exact List.Mem.head _)
    have hnot : cid ∉ xs := fun h => hnotin (List.Mem.tail _ h)
    rw [inCapForIds_cons, inCapForIds_cons, find?_map_other_cid cs cid cid' hne loc1 isClosing, ih hnot]

private theorem inCapForIds_filterMap_eq {nM nCV : Nat} {Locus : Type}
    (cs : List (InChState nM nCV Locus)) (hnd : (cs.map (·.channelId)).Nodup)
    (m : Fin nM) (dTau : Rat) :
    inCapForIds cs (cs.filterMap (fun c => if !c.closed then some c.channelId else none)) m dTau =
      openFiniteInCapSum cs m dTau := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [openFiniteInCapSum_cons]
    simp only [List.filterMap_cons]
    have hrest_eq : ∀ (ids : List Nat),
        (∀ x ∈ ids, x ≠ c.channelId) →
        inCapForIds (c :: rest) ids m dTau = inCapForIds rest ids m dTau := by
      intro ids; induction ids with
      | nil => intro _; rfl
      | cons id0 xs ihx =>
        intro hall
        have hne : id0 ≠ c.channelId := hall id0 (List.Mem.head _)
        have hfind : (c :: rest).find? (fun y => decide (y.channelId = id0 ∧ (!y.closed) = true)) =
            rest.find? (fun y => decide (y.channelId = id0 ∧ (!y.closed) = true)) := by
          simp only [List.find?_cons]
          have hf : (decide (c.channelId = id0) && !c.closed) = false := by simp [hne.symm]
          have hfeq : decide (c.channelId = id0 ∧ (!c.closed) = true) = false := by simp [hne.symm]
          rw [hfeq]
        rw [inCapForIds_cons, inCapForIds_cons, hfind, ihx (fun y hy => hall y (List.Mem.tail _ hy))]
    have hids_ne : ∀ x ∈ rest.filterMap (fun y => if !y.closed then some y.channelId else none), x ≠ c.channelId := by
      intro x hx heq
      rw [List.mem_filterMap] at hx
      rcases hx with ⟨y, hy, hopt⟩
      by_cases hyc : (!y.closed) = true
      · simp only [hyc, ↓reduceIte, Option.some.injEq] at hopt
        exact hnd.1 (by rw [← heq, ← hopt]; exact List.mem_map.mpr ⟨y, hy, rfl⟩)
      · simp [hyc] at hopt
    by_cases hcl : (!c.closed) = true
    · simp only [hcl, ↓reduceIte, Bool.true_and]
      rw [inCapForIds_cons]
      have hfind0 : (c :: rest).find? (fun y => decide (y.channelId = c.channelId ∧ (!y.closed) = true)) = some c := by
        simp [hcl]
      rw [hfind0, hrest_eq _ hids_ne, ih hnd.2]
      by_cases hm : c.measureId = m <;> simp [hm]
    · simp only [hcl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [Rat.zero_add, hrest_eq _ hids_ne, ih hnd.2]

private theorem vrStepInChannels_cap_foldl {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (m : Fin nM) (dTau : Rat)
    (ids : List Nat) (hndIds : ids.Nodup)
    (cur : VerifiedRun cg W Locus)
    (hfin : ∀ c ∈ cur.run.inChannels, c.closed = false → c.measureId = m → ∃ b, c.effB = .finite b ∧ (0 : Rat) ≤ b) :
    let res := ids.foldl (stepInChIter adp (clampNonneg dTau)) cur
    let delta := (res.run.ledger m).inflow - (cur.run.ledger m).inflow
    (0 : Rat) ≤ delta ∧ delta ≤ inCapForIds cur.run.inChannels ids m dTau := by
  induction ids generalizing cur with
  | nil =>
    dsimp only [List.foldl_nil, inCapForIds]
    have hz : (cur.run.ledger m).inflow - (cur.run.ledger m).inflow = 0 := by
      rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    rw [hz]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | cons cid rest ih =>
    simp only [List.nodup_cons] at hndIds
    rw [inCapForIds_cons]
    dsimp only [List.foldl_cons]
    have hstep1 :
        let cur1 := stepInChIter adp (clampNonneg dTau) cur cid
        let d1 := (cur1.run.ledger m).inflow - (cur.run.ledger m).inflow
        let cap1 := match cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
          | some ch =>
            if ch.measureId = m then
              match ch.effB with | .finite b => b * clampNonneg dTau | .infinite => 0
            else 0
          | none => 0
        (0 : Rat) ≤ d1 ∧ d1 ≤ cap1 ∧
        (∀ c ∈ cur1.run.inChannels, c.closed = false → c.measureId = m → ∃ b, c.effB = .finite b ∧ (0 : Rat) ≤ b) ∧
        inCapForIds cur1.run.inChannels rest m dTau = inCapForIds cur.run.inChannels rest m dTau := by
      dsimp only
      unfold stepInChIter
      cases hf : cur.run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true)) with
      | none =>
        have hz : (cur.run.ledger m).inflow - (cur.run.ledger m).inflow = 0 := by
          rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
        rw [hz]; exact ⟨Rat.le_refl, Rat.le_refl, hfin, rfl⟩
      | some ch =>
        have hmem : ch ∈ cur.run.inChannels := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [decide_eq_true_eq] at hpred
        have hopen : ch.closed = false := by cases hc : ch.closed <;> simp [hc] at hpred ⊢
        have hgen :
            ∀ (w1 : W) (supplied : Rat) (loc1 : Locus) (isClosing : Bool),
            (ch.measureId = m →
              ∃ b, ch.effB = .finite b ∧ (0 : Rat) ≤ b ∧ (0 : Rat) ≤ supplied ∧ supplied ≤ b * clampNonneg dTau) →
            let w2 := if isClosing then adp.closeChannel w1
                { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
                , conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag }
              else w1
            let r2 : RunState nM nC nCV Locus :=
              { cur.run with inChannels := cur.run.inChannels.map (fun c =>
                  if c.channelId = cid then { c with locus := loc1, closed := isClosing, woken := false } else c) }
            let cur2 : VerifiedRun cg W Locus :=
              { world := w2, run := r2
              , inv := ⟨cur.inv.1, cur.inv.2.1, cur.inv.2.2.1,
                        channelIdInv_of_same_ids cur.run r2 rfl
                          (by dsimp only [r2]; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl)
                          rfl rfl cur.inv.2.2.2⟩ }
            let isCont : Bool := match ch.effB with | .finite b => decide (b > 0) | .infinite => !isClosing
            let cur1 := if hsup : supplied > 0 then
                vrInflow cur2 ch.targetNode ch.measureId supplied loc1 isCont (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
              else cur2
            let d1 := (cur1.run.ledger m).inflow - (cur.run.ledger m).inflow
            (0 : Rat) ≤ d1 ∧
            d1 ≤ (if ch.measureId = m then match ch.effB with | .finite b => b * clampNonneg dTau | .infinite => 0 else 0) ∧
            (∀ c ∈ cur1.run.inChannels, c.closed = false → c.measureId = m → ∃ b, c.effB = .finite b ∧ (0 : Rat) ≤ b) ∧
            inCapForIds cur1.run.inChannels rest m dTau = inCapForIds cur.run.inChannels rest m dTau := by
          intro w1 supplied loc1 isClosing hsupB
          dsimp only
          let w2 := if isClosing then adp.closeChannel w1
              { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
              , conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag }
            else w1
          let r2 : RunState nM nC nCV Locus :=
            { cur.run with inChannels := cur.run.inChannels.map (fun c =>
                if c.channelId = cid then { c with locus := loc1, closed := isClosing, woken := false } else c) }
          let cur2 : VerifiedRun cg W Locus :=
            { world := w2, run := r2
            , inv := ⟨cur.inv.1, cur.inv.2.1, cur.inv.2.2.1,
                      channelIdInv_of_same_ids cur.run r2 rfl
                        (by dsimp only [r2]; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl)
                        rfl rfl cur.inv.2.2.2⟩ }
          let isCont : Bool := match ch.effB with | .finite b => decide (b > 0) | .infinite => !isClosing
          let cur1 := if hsup : supplied > 0 then
              vrInflow cur2 ch.targetNode ch.measureId supplied loc1 isCont (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
            else cur2
          have hch_eq : cur1.run.inChannels =
              cur.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isClosing, woken := false } else c) := by
            dsimp only [cur1]; split <;> rfl
          have hfin1 : ∀ c ∈ cur1.run.inChannels, c.closed = false → c.measureId = m → ∃ b, c.effB = .finite b ∧ (0 : Rat) ≤ b := by
            rw [hch_eq]
            intro c hc hco hcm
            rw [List.mem_map] at hc
            rcases hc with ⟨c0, hc0, rfl⟩
            by_cases heq : c0.channelId = cid
            · simp only [heq, ↓reduceIte] at hco hcm ⊢
              have hceq : c0 = ch := nodup_find?_unique (inChannels_nodup_of_inv cur.inv.2.2.2) hc0 hmem (heq.trans hpred.1.symm)
              subst hceq; exact hfin c0 hc0 hopen hcm
            · simp only [heq, ↓reduceIte] at hco hcm ⊢
              exact hfin c0 hc0 hco hcm
          have hcap1 : inCapForIds cur1.run.inChannels rest m dTau = inCapForIds cur.run.inChannels rest m dTau := by
            rw [hch_eq]; exact inCapForIds_map_other cur.run.inChannels cid rest hndIds.1 loc1 isClosing m dTau
          refine ⟨?_, ?_, hfin1, hcap1⟩
          · by_cases hm : ch.measureId = m
            · rcases hsupB hm with ⟨_, _, _, h0, _⟩
              split
              · unfold vrInflow ledgerInflow
                simp only [hm, ↓reduceIte]
                have hsub : ((cur.run.ledger m).inflow + supplied) - (cur.run.ledger m).inflow = supplied := by
                  rw [Rat.add_comm, r_add_sub_cancel]
                change (0 : Rat) ≤ ((cur.run.ledger m).inflow + supplied) - (cur.run.ledger m).inflow
                rw [hsub]; exact h0
              · have hz : (cur.run.ledger m).inflow - (cur.run.ledger m).inflow = 0 := by
                  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
                change (0 : Rat) ≤ (cur.run.ledger m).inflow - (cur.run.ledger m).inflow
                rw [hz]; exact Rat.le_refl
            · have hneq : m ≠ ch.measureId := fun h => hm h.symm
              split
              · unfold vrInflow ledgerInflow
                simp only [hneq, ↓reduceIte]
                have hz : (cur.run.ledger m).inflow - (cur.run.ledger m).inflow = 0 := by
                  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
                rw [hz]; exact Rat.le_refl
              · have hz : (cur.run.ledger m).inflow - (cur.run.ledger m).inflow = 0 := by
                  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
                rw [hz]; exact Rat.le_refl
          · by_cases hm : ch.measureId = m
            · rcases hsupB hm with ⟨b, hbe, hb0, _, hle⟩
              simp only [hm, ↓reduceIte, hbe]
              split
              · unfold vrInflow ledgerInflow
                simp only [↓reduceIte]
                have hsub : ((cur.run.ledger m).inflow + supplied) - (cur.run.ledger m).inflow = supplied := by
                  rw [Rat.add_comm, r_add_sub_cancel]
                change ((cur.run.ledger m).inflow + supplied) - (cur.run.ledger m).inflow ≤ b * clampNonneg dTau
                rw [hsub]; exact hle
              · have hz : (cur.run.ledger m).inflow - (cur.run.ledger m).inflow = 0 := by
                  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
                change (cur.run.ledger m).inflow - (cur.run.ledger m).inflow ≤ b * clampNonneg dTau
                rw [hz]; exact Rat.mul_nonneg hb0 (clampNonneg_nonneg dTau)
            · have hneq : m ≠ ch.measureId := fun h => hm h.symm
              simp only [hm, ↓reduceIte]
              split
              · unfold vrInflow ledgerInflow
                simp only [hneq, ↓reduceIte]
                have hz : (cur.run.ledger m).inflow - (cur.run.ledger m).inflow = 0 := by
                  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
                rw [hz]; exact Rat.le_refl
              · have hz : (cur.run.ledger m).inflow - (cur.run.ledger m).inflow = 0 := by
                  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
                rw [hz]; exact Rat.le_refl
        apply hgen
        intro hm
        rcases hfin ch hmem hopen hm with ⟨b, hbe, hb0⟩
        have hcap0 : (0 : Rat) ≤ b * clampNonneg dTau := Rat.mul_nonneg hb0 (clampNonneg_nonneg dTau)
        refine ⟨b, hbe, hb0, ?_⟩
        simp only [hbe]
        by_cases hcap : b * clampNonneg dTau > 0
        · simp only [hcap, ↓reduceIte]; exact r_fclamp_bounds hcap0
        · simp only [hcap, ↓reduceIte]; exact ⟨Rat.le_refl, hcap0⟩
    rcases hstep1 with ⟨hd1_nn, hd1_le, hfin1, hcap1⟩
    rcases ih hndIds.2 (stepInChIter adp (clampNonneg dTau) cur cid) hfin1 with ⟨hd2_nn, hd2_le⟩
    rw [hcap1] at hd2_le
    have htel : ∀ a b c : Rat, (c - a) = (b - a) + (c - b) := by
      intro a b c
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, Rat.add_comm (-a) (c + -b), ← Rat.add_assoc,
          Rat.add_comm c (-b), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [htel (cur.run.ledger m).inflow ((stepInChIter adp (clampNonneg dTau) cur cid).run.ledger m).inflow _]
    have haddLe : ∀ x1 y1 x2 y2 : Rat, x1 ≤ y1 → x2 ≤ y2 → x1 + x2 ≤ y1 + y2 := fun x1 y1 x2 y2 h1 h2 =>
      Rat.le_trans ((Rat.add_le_add_right (c := x2)).mpr h1) ((Rat.add_le_add_left (c := y1)).mpr h2)
    exact ⟨Rat.add_nonneg hd1_nn hd2_nn, haddLe _ _ _ _ hd1_le hd2_le⟩

/-- Under any arbitrary or adversarial Adapter, stepping **any** multi-channel Run whose open `IN`
channels for measure $m$ carry finite non-negative bandwidths increments `(ledger m).inflow` by an
amount strictly clamped inside $[0,\; \sum_{c \in \text{open}_m} b_c \cdot \max(0, \Delta\tau)]$. -/
@[ogmr_prop lifecycle_firewall 80 "Stage-1 IN Supply Bandwidth-Cap Clamping"]
theorem engine_stepInChannel_supply_cap_clamped {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (m : Fin nM) (dTau : Rat)
    (hfin : ∀ c ∈ vr.run.inChannels, c.closed = false → c.measureId = m → ∃ b, c.effB = .finite b ∧ (0 : Rat) ≤ b) :
    let res := vrStepInChannels adp vr dTau
    let delta := (res.run.ledger m).inflow - (vr.run.ledger m).inflow
    (0 : Rat) ≤ delta ∧ delta ≤ openFiniteInCapSum vr.run.inChannels m dTau := by
  dsimp only
  have hnd := inChannels_nodup_of_inv vr.inv.2.2.2
  have hidsNd := filterMap_open_nodup vr.run.inChannels hnd
  have hfold := vrStepInChannels_cap_foldl adp m dTau
    (vr.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none)) hidsNd vr hfin
  rw [vrStepInChannels_eq_foldl, ← inCapForIds_filterMap_eq vr.run.inChannels hnd m dTau]
  exact hfold

/-- Pointwise monotonicity predicate on `MeasureLedger`: every cumulative accounting counter is
    monotonically non-decreasing (`inflow`, `absorbed`, `unhandled`, `convIn`, `convOut`). -/
def LedgerMono (l1 l2 : MeasureLedger Rat) : Prop :=
  l1.inflow ≤ l2.inflow ∧
  l1.absorbed ≤ l2.absorbed ∧
  l1.unhandled ≤ l2.unhandled ∧
  l1.convIn ≤ l2.convIn ∧
  l1.convOut ≤ l2.convOut

theorem LedgerMono.refl (l : MeasureLedger Rat) : LedgerMono l l :=
  ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩

theorem LedgerMono.trans {l1 l2 l3 : MeasureLedger Rat}
    (h12 : LedgerMono l1 l2) (h23 : LedgerMono l2 l3) : LedgerMono l1 l3 :=
  ⟨Rat.le_trans h12.1 h23.1, Rat.le_trans h12.2.1 h23.2.1, Rat.le_trans h12.2.2.1 h23.2.2.1,
   Rat.le_trans h12.2.2.2.1 h23.2.2.2.1, Rat.le_trans h12.2.2.2.2 h23.2.2.2.2⟩

/-- All four atomic ledger mutation primitives (`ledgerInflow`, `ledgerUnhandled`,
`ledgerWorldSettle`, and `ledgerConvertHop`) are monotonically non-decreasing across every
cumulative counter (`inflow`, `absorbed`, `unhandled`, `convIn`, `convOut`). -/
@[ogmr_prop lifecycle_ledger 30 "Cumulative Ledger Counter Monotonicity"]
theorem ledger_primitives_monotone {nM : Nat} (L : Fin nM → MeasureLedger Rat) (m u v : Fin nM)
    (a b rate loss mu : Rat) (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) ≤ b)
    (hr : (0 : Rat) ≤ rate) (hl0 : (0 : Rat) ≤ loss) (hl1 : loss ≤ 1) (hmu : (0 : Rat) ≤ mu) :
    (∀ k, LedgerMono (L k) (ledgerInflow L m a k)) ∧
    (∀ k, LedgerMono (L k) (ledgerUnhandled L m a k)) ∧
    (∀ k, LedgerMono (L k) (ledgerWorldSettle L m a b k)) ∧
    (∀ k, LedgerMono (L k) (ledgerConvertHop L u v rate loss mu k)) := by
  have hle_add : ∀ x d : Rat, (0 : Rat) ≤ d → x ≤ x ⊞ d := fun x d hd => by
    change x ≤ x + d
    have h := (Rat.add_le_add_left (c := x)).mpr hd
    rwa [Rat.add_zero] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; unfold ledgerInflow; by_cases hk : k = m
    · subst hk; simp only [↓reduceIte]; exact ⟨hle_add _ a ha, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
    · simp only [hk, ↓reduceIte]; exact LedgerMono.refl _
  · intro k; unfold ledgerUnhandled; by_cases hk : k = m
    · subst hk; simp only [↓reduceIte]; exact ⟨Rat.le_refl, Rat.le_refl, hle_add _ a ha, Rat.le_refl, Rat.le_refl⟩
    · simp only [hk, ↓reduceIte]; exact LedgerMono.refl _
  · intro k; unfold ledgerWorldSettle; by_cases hk : k = m
    · subst hk; simp only [↓reduceIte]; exact ⟨Rat.le_refl, hle_add _ a ha, hle_add _ b hb, Rat.le_refl, Rat.le_refl⟩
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
        exact ⟨Rat.le_refl, Rat.le_refl, hle_add (L k).unhandled _ h2, hle_add (L k).convIn _ h3, hle_add (L k).convOut _ h1⟩
      · simp only [huv, ↓reduceIte]
        exact ⟨Rat.le_refl, Rat.le_refl, hle_add (L k).unhandled _ h2, Rat.le_refl, hle_add (L k).convOut _ h1⟩
    · by_cases hkv : k = v
      · subst hkv
        simp only [hku, ↓reduceIte]
        exact ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, hle_add (L k).convIn _ h3, Rat.le_refl⟩
      · simp only [hku, hkv, ↓reduceIte]
        exact LedgerMono.refl _

end OGMR
