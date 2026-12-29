import OGMR.Runtime.Engine.Theorems
import OGMR.Theory.ContinuousFlow
import OGMR.Spec.Attr

/-!
  # OGMR.Runtime.Engine.GlobalTheorems — End-to-End Engine Proofs (v1.0.0)

  Machine-checked universal theorems over the complete executable Control-Volume OGMR runtime
  engine (`stepRunCore`, `runStepsCore`, `vrSettleOutChAt`, `vrStepInChannels`,
  `vrFlushPersistentUnhandled`, `bisectLifCrossing`, and diagnostics):
  1. End-to-end Global Thermodynamic Lyapunov Bound on `stepRunCore` / `runStepsCore`, directly
     connecting `CompiledLexicon` no-arbitrage valuation (`bf`) to
     `OGMR.Theory.continuous_global_lyapunov_bound`;
  2. Control-Volume hold sealing (`p.isPulse = false, p.dq = 0, shouldClose = false`) and closure
     unsealing (`p.isPulse = false, shouldClose = true`), including Stage-2 skip and
     zero-discharge unseal conservation;
  3. `UnhandledNonneg` inductive invariant across `stepRunCore` and `u.pendingAmt = 0` flush;
  4. Universal `bisectLifCrossing` interval bounds `[0, clampNonneg dTau]` and zero-leak
     crossing plus 32-step rational bisection bracket;
  5. Universal firing theorems for all 5 v1.0 `DiagnosticCode`s (`bandwidthClamped`,
     `suppliedClamped`, `consumedClamped`, `matchGainClamped`, `activationLimitHit`) with
     `(channelId, reported, clamped)` payloads.
-/

namespace OGMR
open scoped FieldOps

/-! ## 1. End-to-End Global Thermodynamic Lyapunov Bound on `stepRunCore` / `runStepsCore` -/

/-- Global valued conversion-balance invariant over a compiled Lexicon's valuation `V : Fin nM → Rat`:
    total valued conversion inflow never exceeds total valued conversion outflow. -/
def LedgerLyapunov {nM : Nat} (V : Fin nM → Rat) (L : Fin nM → MeasureLedger Rat) : Prop :=
  OGMR.Theory.sumFin (fun m => V m * (L m).convIn) ≤
  OGMR.Theory.sumFin (fun m => V m * (L m).convOut)

private theorem sumList_map_update_add {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (m0 : α) (hm0 : m0 ∈ l) (f : α → Rat) (d : Rat) :
    sumList (l.map (fun m => if m = m0 then f m + d else f m)) = sumList (l.map f) + d := by
  induction l with
  | nil => cases hm0
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, sumList]
    by_cases hxm : x = m0
    · subst hxm
      simp only [↓reduceIte]
      have hrest : xs.map (fun m => if m = x then f m + d else f m) = xs.map f := by
        apply List.map_congr_left
        intro m hm
        have hne : m ≠ x := fun he => hnd.1 (he ▸ hm)
        simp [hne]
      rw [hrest]
      change (f x + d) + sumList (xs.map f) = (f x + sumList (xs.map f)) + d
      rw [Rat.add_assoc, Rat.add_comm d, ← Rat.add_assoc]
    · simp only [hxm, ↓reduceIte]
      have hm_xs : m0 ∈ xs := by
        cases hm0 with
        | head => exact False.elim (hxm rfl)
        | tail _ h => exact h
      rw [ih hnd.2 hm_xs]
      change f x + (sumList (xs.map f) + d) = (f x + sumList (xs.map f)) + d
      rw [Rat.add_assoc]

private theorem sumFin_update_add {nM : Nat} (m0 : Fin nM) (f : Fin nM → Rat) (d : Rat) :
    OGMR.Theory.sumFin (fun m => if m = m0 then f m + d else f m) =
    OGMR.Theory.sumFin f + d :=
  sumList_map_update_add (List.finRange nM) (List.nodup_finRange nM) m0 (List.mem_finRange m0) f d

private theorem ledgerLyapunov_of_conv_eq {nM : Nat} {V : Fin nM → Rat}
    {L1 L2 : Fin nM → MeasureLedger Rat}
    (heq : ∀ m, (L2 m).convIn = (L1 m).convIn ∧ (L2 m).convOut = (L1 m).convOut)
    (h : LedgerLyapunov V L1) : LedgerLyapunov V L2 := by
  unfold LedgerLyapunov at h ⊢
  have hin : (fun m => V m * (L2 m).convIn) = (fun m => V m * (L1 m).convIn) := by
    funext m; rw [(heq m).1]
  have hout : (fun m => V m * (L2 m).convOut) = (fun m => V m * (L1 m).convOut) := by
    funext m; rw [(heq m).2]
  rw [hin, hout]; exact h

theorem ledgerConvertHop_preserves_lyapunov {nM : Nat} {edges : List (ConvEdge nM Rat)}
    {V : Fin nM → Rat} (hE : ∀ e ∈ edges, ValidEdge e) (hval : IsValidValuation edges V)
    {e : ConvEdge nM Rat} (he : e ∈ edges)
    (L : Fin nM → MeasureLedger Rat) (mu : Rat) (hmu : (0 : Rat) ≤ mu)
    (hlyap : LedgerLyapunov V L) :
    LedgerLyapunov V (ledgerConvertHop L e.u e.v (clampNonneg e.rate) (fclamp e.loss 0 1) mu) := by
  have hev := hE e he
  have hrate_nn : (0 : Rat) ≤ e.rate := hev.1.1
  have hloss_nn : (0 : Rat) ≤ e.loss := hev.2.1
  have hloss_le1 : e.loss ≤ 1 := hev.2.2.1
  have hrate_eq : clampNonneg e.rate = e.rate := clampNonneg_of_nonneg hrate_nn
  have hloss_eq : fclamp e.loss 0 1 = e.loss := by
    unfold fclamp; rw [fmax_eq_right (α := Rat) hloss_nn, fmin_eq_right (α := Rat) hloss_le1]
  rw [hrate_eq, hloss_eq]
  have hin_eq : (fun m => V m * (ledgerConvertHop L e.u e.v e.rate e.loss mu m).convIn) =
      (fun m => if m = e.v then V m * (L m).convIn + V e.v * (e.rate * mu) else V m * (L m).convIn) := by
    funext m
    unfold ledgerConvertHop
    by_cases hmv : m = e.v
    · subst hmv
      by_cases hmu' : e.v = e.u
      · simp only [hmu', ↓reduceIte]; exact Rat.mul_add (V e.u) (L e.u).convIn (e.rate * mu)
      · simp only [hmu', ↓reduceIte]; exact Rat.mul_add (V e.v) (L e.v).convIn (e.rate * mu)
    · by_cases hmu' : m = e.u
      · subst hmu'; simp only [hmv, ↓reduceIte]
      · simp only [hmv, hmu', ↓reduceIte]
  have hout_eq : (fun m => V m * (ledgerConvertHop L e.u e.v e.rate e.loss mu m).convOut) =
      (fun m => if m = e.u then V m * (L m).convOut + V e.u * ((1 - e.loss) * mu) else V m * (L m).convOut) := by
    funext m
    unfold ledgerConvertHop
    by_cases hmu' : m = e.u
    · subst hmu'
      by_cases hmv : e.u = e.v
      · simp only [hmv, ↓reduceIte]; exact Rat.mul_add (V e.v) (L e.v).convOut ((1 - e.loss) * mu)
      · simp only [hmv, ↓reduceIte]; exact Rat.mul_add (V e.u) (L e.u).convOut ((1 - e.loss) * mu)
    · by_cases hmv : m = e.v
      · subst hmv; simp only [hmu', ↓reduceIte]
      · simp only [hmu', hmv, ↓reduceIte]
  unfold LedgerLyapunov at hlyap ⊢
  rw [hin_eq, hout_eq, sumFin_update_add e.v, sumFin_update_add e.u]
  have hve : e.loss * V e.u + e.rate * V e.v ≤ V e.u := hval.2 e he
  have hstep : e.rate * V e.v ≤ (1 - e.loss) * V e.u := by grind
  have hdelta : V e.v * (e.rate * mu) ≤ V e.u * ((1 - e.loss) * mu) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hstep hmu
    grind
  exact add_le_add (α := Rat) hlyap hdelta

private theorem lyapunovStageInv {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (cg : CoreGraph nM nC nCV) (W Locus : Type) :
    EngineStageInv clex cg W Locus (fun r => LedgerLyapunov (bf clex.lexicon.converts nM) r.ledger) :=
  { sameStatusConv := fun _ _ h hlyap => ledgerLyapunov_of_conv_eq h.2 hlyap
    convertHop := fun adp vr e dt htok he hlyap => by
      have hvl := clex.valid
      unfold validateLexicon at hvl
      simp only [Bool.and_eq_true] at hvl
      have hvs := validateConversions_sound clex.lexicon.converts hvl.1.2
      have hval : IsValidValuation clex.lexicon.converts (bf clex.lexicon.converts nM) := ⟨hvs.2.1, hvs.2.2⟩
      unfold vrConvertHeadHop; split
      · rename_i hnil; rcases htok with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
      · rename_i t' ts' htok'
        have ht0 : (0 : Rat) ≤ t'.amount := vr.inv.2.1.2.2.2.1 t' (by rw [htok']; exact List.Mem.head _)
        exact ledgerConvertHop_preserves_lyapunov hvs.1 hval he vr.run.ledger t'.amount ht0 hlyap }

theorem engine_stepRunCore_preserves_lyapunov {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat)
    (hlyap : LedgerLyapunov (bf clex.lexicon.converts nM) vr.run.ledger) :
    LedgerLyapunov (bf clex.lexicon.converts nM) (stepRunCore clex cg adp cfg vr dTau).run.ledger := by
  unfold stepRunCore; split
  · exact hlyap
  · dsimp only [letIn]
    exact ledgerLyapunov_of_conv_eq (vrCheckTerminationAndFlush_sameConv adp _)
      ((lyapunovStageInv clex cg W Locus).preserves_stepRunBeforeTerm adp cfg vr (clampNonneg dTau) hlyap)

theorem engine_runStepsCore_preserves_lyapunov {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (sched : List ((W → W) × Rat))
    (hlyap : LedgerLyapunov (bf clex.lexicon.converts nM) vr.run.ledger) :
    LedgerLyapunov (bf clex.lexicon.converts nM) (runStepsCore clex cg adp cfg vr sched).run.ledger := by
  induction sched generalizing vr with
  | nil => exact hlyap
  | cons item rest ih =>
    rcases item with ⟨worldMut, dt⟩
    unfold runStepsCore; dsimp only
    exact ih _ (engine_stepRunCore_preserves_lyapunov clex cg adp cfg _ dt hlyap)

theorem engine_cancelRunCore_preserves_lyapunov {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (hlyap : LedgerLyapunov (bf clex.lexicon.converts nM) vr.run.ledger) :
    LedgerLyapunov (bf clex.lexicon.converts nM) (cancelRunCore cg adp vr).run.ledger := by
  by_cases hact : vr.run.status = .active
  · refine ledgerLyapunov_of_conv_eq (fun m => ?_) hlyap
    rw [cancelRunCore_ledger_eq cg adp vr hact m]
    exact ⟨rfl, rfl⟩
  · unfold cancelRunCore; simp only [hact, ne_eq, not_false_eq_true, ↓reduceIte]; exact hlyap

/-- For every compiled Lexicon, lowered Core IR graph, Target World, arbitrary Adapter,
configuration, and finite multi-tick schedule, the Lexicon's strictly positive Bellman-Ford
valuation $V : M \to \mathbb{Q}_{>0}$ enforces the global thermodynamic Lyapunov inequality
against derived physical `held`:
$\sum_{m \in M} V(m)\,(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{cancelled}(m)) \le \sum_{m \in M} V(m)\,\text{inflow}(m)$.
Total valuation-weighted measure inside and exiting the system therefore never exceeds total
valuation-weighted inflow. -/
@[ogmr_prop lifecycle_ledger 20 "Global Thermodynamic Lyapunov Bound"]
theorem engine_runStepsCore_global_lyapunov_bound {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (sched : List ((W → W) × Rat)) :
    let V := bf clex.lexicon.converts nM
    let r := (runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) sched).run
    (∀ m : Fin nM, (0 : Rat) < V m) ∧
    OGMR.Theory.sumFin (fun m => V m * (((r.ledger m).absorbed + physicalHeld cg r m) + ((r.ledger m).unhandled + (r.ledger m).cancelled))) ≤
    OGMR.Theory.sumFin (fun m => V m * (r.ledger m).inflow) := by
  dsimp only
  have hvl := clex.valid
  unfold validateLexicon at hvl
  simp only [Bool.and_eq_true] at hvl
  have hvs := validateConversions_sound clex.lexicon.converts hvl.1.2
  refine ⟨?_, ?_⟩
  · intro m
    have hp := hvs.2.1 m
    exact Rat.lt_iff_le_and_ne.mpr ⟨hp.1, hp.2⟩
  · let vrFinal := runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) sched
    have h0 : LedgerLyapunov (bf clex.lexicon.converts nM) (createRunCore cg w0 initLocus sourceTag runId).run.ledger :=
      Rat.le_refl
    have hlyap : LedgerLyapunov (bf clex.lexicon.converts nM) vrFinal.run.ledger :=
      engine_runStepsCore_preserves_lyapunov clex cg adp cfg _ sched h0
    let bal : OGMR.Theory.ContinuousOpenBalance nM Rat :=
      { inflow   := fun m _ => (vrFinal.run.ledger m).inflow
      , convIn   := fun m _ => (vrFinal.run.ledger m).convIn
      , convOut  := fun m _ => (vrFinal.run.ledger m).convOut
      , absorbed := fun m _ => (vrFinal.run.ledger m).absorbed
      , held     := fun m _ => physicalHeld cg vrFinal.run m
      , diss     := fun m _ => (vrFinal.run.ledger m).unhandled + (vrFinal.run.ledger m).cancelled
      , balanced := fun m _ _ => by
          have hb := vrFinal.inv.1 m
          unfold LedgerBalanced at hb
          change (vrFinal.run.ledger m).inflow + (vrFinal.run.ledger m).convIn =
                 ((((vrFinal.run.ledger m).absorbed + physicalHeld cg vrFinal.run m) +
                   (vrFinal.run.ledger m).unhandled) + (vrFinal.run.ledger m).cancelled) +
                 (vrFinal.run.ledger m).convOut at hb
          change (vrFinal.run.ledger m).inflow + (vrFinal.run.ledger m).convIn =
                 (((vrFinal.run.ledger m).absorbed + physicalHeld cg vrFinal.run m) +
                  ((vrFinal.run.ledger m).unhandled + (vrFinal.run.ledger m).cancelled)) +
                 (vrFinal.run.ledger m).convOut
          rw [hb]; congr 1; exact Rat.add_assoc _ _ _ }
    exact OGMR.Theory.continuous_global_lyapunov_bound bal (bf clex.lexicon.converts nM) 0 Rat.le_refl hlyap

/-! ## 2. Control-Volume Hold Sealing & Closure Unsealing -/

private theorem splitActiveOutCh_hit {nM nC nCV : Nat} {Locus : Type}
    (targetId : ChannelId) (cs pre suf : List (OutChState nM nC nCV Locus))
    (hit : OutChState nM nC nCV Locus)
    (h : splitActiveOutCh targetId cs = some (pre, hit, suf)) :
    hit.channelId = targetId ∧ hit.closed = false := by
  induction cs generalizing pre suf hit with
  | nil => cases h
  | cons c cs ih =>
    unfold splitActiveOutCh at h
    split at h
    · rename_i hcond
      cases h
      exact ⟨hcond.1, by cases hcl : c.closed <;> simp_all⟩
    · cases hs : splitActiveOutCh targetId cs with
      | none => rw [hs] at h; cases h
      | some p =>
        rw [hs] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩
        exact ih p.1 p.2.2 p.2.1 hs

private theorem splitActiveOutCh_none_of_closed {nM nC nCV : Nat} {Locus : Type}
    (targetId : ChannelId) (chs : List (OutChState nM nC nCV Locus))
    (hclosed : ∀ c ∈ chs, c.channelId = targetId → c.closed = true) :
    splitActiveOutCh targetId chs = none := by
  induction chs with
  | nil => rfl
  | cons c cs ih =>
    unfold splitActiveOutCh
    by_cases hcond : (c.channelId = targetId ∧ !c.closed)
    · have hcl := hclosed c (List.Mem.head _) hcond.1
      simp [hcl] at hcond
    · simp only [hcond, ↓reduceIte]
      rw [ih (fun x hx => hclosed x (List.Mem.tail _ hx))]
      rfl

private theorem pickNextStage2Item_ne_outCh {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (se : List Nat) (dt : Rat)
    (cid : ChannelId)
    (hskip : ∀ c ∈ r.outChannels, c.channelId = cid → c.closed = true ∨ c.steppedThisTick = true ∨ c.q ≤ 0) :
    pickNextStage2Item cg r se dt ≠ some (.outCh cid) := by
  intro heq
  unfold pickNextStage2Item stage2Candidates at heq
  dsimp only at heq
  let ibCands : List ((Nat × Nat) × Stage2Choice) :=
    r.intBufs.filterMap (fun b =>
      if decide (dt > 0) && !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) then
        let rk := match cg.edges.find? (fun ce => decide (ce.edgeId = b.edgeId)) with
          | some ce => coreEdgeStage2Rank cg ce
          | none => 0
        some ((rk, 1), Stage2Choice.intBuf b.edgeId)
      else none)
  let outCands : List ((Nat × Nat) × Stage2Choice) :=
    r.outChannels.filterMap (fun c =>
      if outChReadyForStage2 c then
        some ((coreNodeStage2Rank cg c.nodeId, 0), Stage2Choice.outCh c.channelId)
      else none)
  have hnotmem : ∀ p ∈ ibCands ++ outCands, p.2 ≠ Stage2Choice.outCh cid := by
    intro p hp
    rw [List.mem_append] at hp
    cases hp with
    | inl h1 =>
      rw [List.mem_filterMap] at h1
      rcases h1 with ⟨b, _, hb⟩
      split at hb
      · injection hb with hp'; subst hp'; intro hc; cases hc
      · cases hb
    | inr h2 =>
      rw [List.mem_filterMap] at h2
      rcases h2 with ⟨c, hc_mem, hc⟩
      split at hc
      · rename_i hopen
        injection hc with hp'; subst hp'; intro hcid
        injection hcid with heqId
        unfold outChReadyForStage2 at hopen
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hopen
        rcases hskip c hc_mem heqId with hcl | hst | hq0
        · rw [hcl] at hopen; cases hopen.1.1.1
        · rw [hst] at hopen; cases hopen.1.1.2
        · exact Rat.not_lt.mpr hq0 hopen.1.2
      · cases hc
  have hfold_mem : ∀ (l : List ((Nat × Nat) × Stage2Choice)) (best : (Nat × Nat) × Stage2Choice),
      best.2 ≠ .outCh cid → (∀ x ∈ l, x.2 ≠ .outCh cid) →
      (l.foldl (fun b cur => if stage2KeyLt cur.1 b.1 then cur else b) best).2 ≠ .outCh cid := by
    intro l; induction l with
    | nil => intro b hb _; exact hb
    | cons x xs ih =>
      intro b hb hxs; simp only [List.foldl_cons]
      apply ih
      · split
        · exact hxs x (List.Mem.head _)
        · exact hb
      · intro y hy; exact hxs y (List.Mem.tail _ hy)
  change (match ibCands ++ outCands with | [] => none | first :: rest => some (rest.foldl (fun best cur => if stage2KeyLt cur.1 best.1 then cur else best) first).2) = some (.outCh cid) at heq
  generalize ibCands ++ outCands = candList at heq hnotmem
  cases candList with
  | nil => cases heq
  | cons first rest =>
    injection heq with hpick
    exact hfold_mem rest first (hnotmem first (List.Mem.head _)) (fun y hy => hnotmem y (List.Mem.tail _ hy)) hpick

private theorem outChannels_other_ne_cid {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) (hinv : ChannelIdInv r)
    (pre suf : List (OutChState nM nC nCV Locus)) (ch : OutChState nM nC nCV Locus)
    (heq : r.outChannels = pre ++ (ch :: suf)) :
    (∀ c ∈ pre, c.channelId ≠ ch.channelId) ∧ (∀ c ∈ suf, c.channelId ≠ ch.channelId) := by
  have hndAll : (allRunChannelIds r).Nodup := hinv.2.2
  unfold allRunChannelIds at hndAll
  have hndOut : (r.outChannels.map OutChState.channelId).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp hndAll).1).2.1
  rw [heq, List.map_append, List.map_cons] at hndOut
  rcases List.nodup_append.mp hndOut with ⟨_, hndTail, hdisj⟩
  rcases List.nodup_cons.mp hndTail with ⟨hnotSuf, _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    exact hdisj c.channelId (List.mem_map.mpr ⟨c, hc, rfl⟩) ch.channelId (List.Mem.head _)
  · intro c hc hEq
    exact hnotSuf (List.mem_map.mpr ⟨c, hc, hEq⟩)

private theorem allocateEdges_zero {nCV : Nat} (es : List (CoreEdge nCV)) :
    (∀ p ∈ (allocateEdges es 0).1, p.2 = 0) ∧ (allocateEdges es 0).2 = 0 := by
  unfold allocateEdges; dsimp only
  split
  · refine ⟨?_, Rat.mul_zero _⟩
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨q, _, rfl⟩; exact Rat.mul_zero _
  · refine ⟨?_, rfl⟩
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨q, _, rfl⟩; exact Rat.mul_zero _

private theorem routeAllocated_zero {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (m0 : Fin nM) (loc : Locus) (ic : Bool)
    (sk : StreamKey) (rdt : Rat) (al : List (CoreEdge nCV × Rat))
    (hzero : ∀ p ∈ al, p.2 = 0) (bs : List (IntBuf nM nCV Locus))
    (ts : List (Token nM nCV Locus)) (zh : Nat) (rs : Rat)
    (zr : List (ZeroVisit nCV Locus)) (spanDt : Option Rat) (credit : Bool) :
    routeAllocated adp w m0 loc ic sk rdt al bs ts zh rs zr spanDt credit = (w, bs, ts) := by
  induction al with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨e, sh⟩
    have hsh : sh = 0 := hzero (e, sh) (List.Mem.head _)
    unfold routeAllocated
    simp only [hsh, ↓reduceIte]
    exact ih (fun q hq => hzero q (List.Mem.tail _ hq))

private theorem routeMatchList_zero {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (originChId : ChannelId) (m0 : Fin nM)
    (ic : Bool) (sk : StreamKey) (rdt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat)) (hzero : ∀ p ∈ items, p.2 = 0)
    (bs : List (IntBuf nM nCV Locus)) (ts : List (Token nM nCV Locus))
    (slotIdx zh : Nat) (rs : Rat) (spanDt : Option Rat) (visits : List (ZeroVisit nCV Locus)) :
    let res := routeMatchList adp w originChId m0 ic sk rdt matchEdges items bs ts slotIdx zh rs spanDt visits
    res.1 = w ∧ res.2.1 = bs ∧ res.2.2.1 = ts ∧
    (∀ p ∈ res.2.2.2.1, p.2 = 0) ∧ res.2.2.2.2 = 0 := by
  induction items generalizing slotIdx with
  | nil => exact ⟨rfl, rfl, rfl, (fun _ h => by cases h), rfl⟩
  | cons item rest ih =>
    rcases item with ⟨rep, mu⟩
    have hmu : mu = 0 := hzero (rep, mu) (List.Mem.head _)
    have hal := allocateEdges_zero matchEdges
    have hrt := routeAllocated_zero adp w m0 rep.hitLocus ic (.matchSlot originChId sk slotIdx) rdt
      (allocateEdges matchEdges 0).1 hal.1 bs [] zh rs visits spanDt visits.isEmpty
    have hih := ih (fun q hq => hzero q (List.Mem.tail _ hq)) (slotIdx + 1)
    dsimp only [routeMatchList]
    rw [hmu, hrt]
    dsimp only at hih ⊢
    refine ⟨hih.1, hih.2.1, by simp [hih.2.2.1], ?_, by rw [hal.2, hih.2.2.2.2]; exact Rat.add_zero 0⟩
    intro p hp
    cases hp with
    | head => exact hal.2
    | tail _ hm => exact hih.2.2.2.1 p hm

private theorem foldl_emitUnhandled_zero {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (m0 : Fin nM) (spillDt : Rat) (tag : Nat)
    (pkOf : Nat → Option UnhandledKey)
    (items : List (Nat × (Locus × Rat))) (hzero : ∀ ip ∈ items, ip.2.2 = 0)
    (acc : W × ChannelId × List (UnhandledChState nM Locus)) :
    items.foldl (fun a ip => emitUnhandled adp a.1 a.2.1 a.2.2 m0 spillDt ip.2.2 ip.2.1 (pkOf ip.1) tag) acc = acc := by
  induction items with
  | nil => rfl
  | cons ip rest ih =>
    simp only [List.foldl_cons]
    have h0 : ip.2.2 = 0 := hzero ip (List.Mem.head _)
    have hemit : emitUnhandled adp acc.1 acc.2.1 acc.2.2 m0 spillDt ip.2.2 ip.2.1 (pkOf ip.1) tag = acc := by
      unfold emitUnhandled; rw [h0]; simp
    rw [hemit]
    exact ih (fun q hq => hzero q (List.Mem.tail _ hq))

private theorem indexFrom_snd_zero {α : Type} (xs : List (α × Rat)) (h : ∀ p ∈ xs, p.2 = 0) :
    ∀ (k : Nat) (ip : Nat × (α × Rat)), ip ∈ indexFrom k xs → ip.2.2 = 0 := by
  induction xs with
  | nil => intro _ _ hip; cases hip
  | cons x rest ih =>
    intro k ip hip
    cases hip with
    | head => exact h x (List.Mem.head _)
    | tail _ hm => exact ih (fun y hy => h y (List.Mem.tail _ hy)) (k + 1) ip hm

private theorem mem_zip_snd {α β : Type} {xs : List α} {ys : List β} {p : α × β}
    (hp : p ∈ xs.zip ys) : p.2 ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at hp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hp
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      cases hp with
      | inl h1 => rw [h1]; exact List.Mem.head _
      | inr h2 => exact List.Mem.tail _ (ih h2)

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

/-- Settling a time-stepped active `OUT(concept)` channel (a continuous channel or a
finite-bandwidth pulse carrier) obeys hold sealing and closure unsealing. When its
bandwidth-sliced discharge is $\Delta q = 0$ (such as a zero-bandwidth hold $B_{\text{eff}} = 0$ or
a zero available window $t_{\text{avail}} = 0$ under finite $B_{\text{eff}}$) and
`outChannelStream` keeps the channel open with positive buffer, the channel remains open with its
entire buffer sealed, all other Execution buffers and ledgers remain unchanged, and Stage 2 skips
that channel for the remainder of the tick. When `outChannelStream` requests closure, the channel
closes with zero remaining buffer and is skipped thereafter; if $\Delta q = 0$, zero measure is
absorbed and the entire sealed buffer unseals directly into `MATCH` and `REST`. -/
@[ogmr_prop lifecycle_cancel_wake 10 "Control-Volume Hold Sealing and Closure Unsealing"]
theorem engine_controlVolume_hold_and_close_unseal_exact {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (cid : ChannelId) (dTau : Rat)
    (pre : List (OutChState nM nC nCV Locus)) (ch : OutChState nM nC nCV Locus)
    (suf : List (OutChState nM nC nCV Locus))
    (hsp : splitActiveOutCh cid vr.run.outChannels = some (pre, ch, suf)) :
    let p := mkSettleOutPre cg ch dTau
    let streamInfo : OutChannelStreamInfo nM nC Locus :=
      { channelId := ch.channelId, measureId := ch.measureId
      , conceptId := some ch.conceptId, params := ch.params, dTau := p.dt
      , budget := p.budget
      , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }
    let rep := (adp.outChannelStream vr.world streamInfo).2
    let q := mkSettleOutPost ch p rep
    let res := vrSettleOutChAt adp vr cid dTau
    (p.isPulse = false → p.dq = 0 → rep.shouldClose = false → (0 : Rat) < ch.q →
      res.run.outChannels = pre ++ (q.chNext :: suf) ∧
      q.chNext.closed = false ∧ q.chNext.q = ch.q ∧ q.chNext.steppedThisTick = true ∧
      res.run.intBufs = vr.run.intBufs ∧
      res.run.pendingTokens = vr.run.pendingTokens ∧
      res.run.unhandledChs = vr.run.unhandledChs ∧
      res.run.nextChannelId = vr.run.nextChannelId ∧
      res.run.ledger = vr.run.ledger ∧
      ∀ se dt', pickNextStage2Item cg res.run se dt' ≠ some (.outCh cid)) ∧
    (p.isPulse = false → rep.shouldClose = true →
      res.run.outChannels = pre ++ (q.chNext :: suf) ∧
      q.chNext.closed = true ∧ q.chNext.q = 0 ∧ q.chNext.steppedThisTick = false ∧
      (∀ se dt', pickNextStage2Item cg res.run se dt' ≠ some (.outCh cid)) ∧
      (∀ dt', vrSettleOutChAt adp res cid dt' = res) ∧
      (p.dq = 0 →
        q.dq' = 0 ∧ q.consumed = 0 ∧ q.out.mu_flow = 0 ∧
        sumList q.out.mu_matches + q.out.mu_rest = ch.q ∧
        ∀ m : Fin nM, (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed)) := by
  have hcs_eq := splitActiveOutCh_eq cid vr.run.outChannels pre suf ch hsp
  have hhit := splitActiveOutCh_hit cid vr.run.outChannels pre suf ch hsp
  have hothers := outChannels_other_ne_cid vr.run vr.inv.2.2.2 pre suf ch hcs_eq
  have hQ0 : (0 : Rat) ≤ ch.q := vr.inv.2.1.2.2.1 ch (by rw [hcs_eq, List.mem_append]; exact Or.inr (List.Mem.head _))
  have hCallRep : ∀ (hp : (mkSettleOutPre cg ch dTau).isPulse = false),
      (vrCallOutStep adp vr.world (mkSettleOutPre cg ch dTau).isPulse ch.channelId ch.measureId ch.conceptId ch.params
        (mkSettleOutPre cg ch dTau).dt (mkSettleOutPre cg ch dTau).budget
        ch.inLocus ch.effOutLocus vr.run.sourceTag).2 =
      (adp.outChannelStream vr.world
        { channelId := ch.channelId, measureId := ch.measureId
        , conceptId := some ch.conceptId, params := ch.params, dTau := (mkSettleOutPre cg ch dTau).dt
        , budget := (mkSettleOutPre cg ch dTau).budget
        , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }).2 := fun hp => by
    unfold vrCallOutStep
    rw [hp]
    rfl
  have hClamp0 : ∀ (x : Rat), x ≤ 0 → fclamp x (𝟘 : Rat) ch.q = (𝟘 : Rat) := fun x hx => by
    have hx' : x ≼ (𝟘 : Rat) := hx
    have hQ' : (𝟘 : Rat) ≼ ch.q := hQ0
    unfold fclamp
    rw [fmax_eq_left hx', fmin_eq_right hQ']
  have hClamp00 : ∀ (x : Rat), fclamp x (𝟘 : Rat) (𝟘 : Rat) = (𝟘 : Rat) := fun x => by
    have hb := fclamp_bounds (α := Rat) (x := x) (lo := 𝟘) (hi := 𝟘) Rat.le_refl
    exact Rat.le_antisymm hb.2 hb.1
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hnotPulse hdq hopen hQpos
    let p := mkSettleOutPre cg ch dTau
    let streamInfo : OutChannelStreamInfo nM nC Locus :=
      { channelId := ch.channelId, measureId := ch.measureId
      , conceptId := some ch.conceptId, params := ch.params, dTau := p.dt
      , budget := p.budget
      , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }
    let rep := (adp.outChannelStream vr.world streamInfo).2
    let q := mkSettleOutPost ch p rep
    have hdq0 : fclamp p.dq (𝟘 : Rat) ch.q = (𝟘 : Rat) := hClamp0 p.dq (by rw [hdq]; exact Rat.le_refl)
    have hbud0 : (𝟙 ⊟ fclamp p.wFlow (𝟘 : Rat) (𝟙 : Rat)) ⊠ (𝟘 : Rat) = (𝟘 : Rat) :=
      OGMR.mul_zero (α := Rat) _
    have hq_hold :
        q.dq' = 0 ∧ q.consumed = 0 ∧ q.out.mu_flow = 0 ∧ q.out.mu_rest = 0 ∧ q.out.q_next = ch.q ∧
        (∀ m ∈ q.out.mu_matches, m = 0) := by
      dsimp only [q, mkSettleOutPost, sanitizedControlVolumeStep]
      rw [hdq0, hnotPulse, hopen]
      simp only [Bool.false_or]
      rw [hbud0, hClamp00 rep.consumed]
      have hhs := controlVolume_hold_sealing (α := Rat) ch.q (fclamp p.wFlow (𝟘 : Rat) (𝟙 : Rat)) (normalizeGains (rep.matchList.map (·.gain)))
      refine ⟨rfl, rfl, hhs.2.1, hhs.2.2.2.2.2.2.2, hhs.2.2.2.2.2.1, ?_⟩
      intro m hm
      dsimp only [controlVolumeStep] at hm
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, mul_zero] at hm
      rw [List.mem_map] at hm
      rcases hm with ⟨_, _, rfl⟩
      rfl
    have hchNext : q.chNext.closed = false ∧ q.chNext.q = ch.q ∧ q.chNext.steppedThisTick = true := by
      dsimp only [q, mkSettleOutPost]
      refine ⟨by rw [hnotPulse, hopen]; rfl, hq_hold.2.2.2.2.1, ?_⟩
      change (!(p.isPulse || rep.shouldClose) && decide (q.out.q_next > 0)) = true
      rw [hnotPulse, hopen, hq_hold.2.2.2.2.1]
      simp [hQpos]
    have hflow0 : ∀ x ∈ q.flowAllocs, x.2 = 0 := by
      change ∀ x ∈ allocateFlow p.flowEdges q.dq', x.2 = 0
      rw [hq_hold.1]
      exact (allocateEdges_zero p.flowEdges).1
    have hrest0 : (∀ x ∈ q.restAllocs, x.2 = 0) ∧ q.restRem = 0 := by
      change (∀ x ∈ (allocateEdges p.restEdges q.out.mu_rest).1, x.2 = 0) ∧
             (allocateEdges p.restEdges q.out.mu_rest).2 = 0
      rw [hq_hold.2.2.2.1]
      exact allocateEdges_zero p.restEdges
    have hmp0 : ∀ mp ∈ q.matchPairs, mp.2 = 0 := fun mp hmp => hq_hold.2.2.2.2.2 mp.2 (mem_zip_snd hmp)
    have hUnfold : (vrSettleOutChAt adp vr cid dTau).run =
        (vrSettleOutChWorldRun adp vr pre ch suf dTau).2 :=
      (vrSettleOutChAt_some adp vr cid dTau pre suf ch hsp).2
    have hRunFields :
        (vrSettleOutChAt adp vr cid dTau).run.outChannels = pre ++ (q.chNext :: suf) ∧
        (vrSettleOutChAt adp vr cid dTau).run.intBufs = vr.run.intBufs ∧
        (vrSettleOutChAt adp vr cid dTau).run.pendingTokens = vr.run.pendingTokens ∧
        (vrSettleOutChAt adp vr cid dTau).run.unhandledChs = vr.run.unhandledChs ∧
        (vrSettleOutChAt adp vr cid dTau).run.nextChannelId = vr.run.nextChannelId ∧
        (vrSettleOutChAt adp vr cid dTau).run.ledger = vr.run.ledger := by
      rw [hUnfold]
      unfold vrSettleOutChWorldRun; dsimp only [letIn]
      rw [hCallRep hnotPulse]
      let wCall := (vrCallOutStep adp vr.world p.isPulse ch.channelId ch.measureId ch.conceptId ch.params p.dt p.budget ch.inLocus ch.effOutLocus vr.run.sourceTag).1
      have hrt1 : routeAllocated adp wCall ch.measureId q.emitLoc q.flowCont ch.flowStreamKey p.dt
          q.flowAllocs vr.run.intBufs vr.run.pendingTokens q.exitZeroHops q.outRef q.exitZeroRej
          (if q.flowCont then some q.exitSpan else none) q.exitZeroRej.isEmpty =
          (wCall, vr.run.intBufs, vr.run.pendingTokens) :=
        routeAllocated_zero adp wCall ch.measureId q.emitLoc q.flowCont ch.flowStreamKey p.dt
          q.flowAllocs hflow0 vr.run.intBufs vr.run.pendingTokens q.exitZeroHops q.outRef q.exitZeroRej
          (if q.flowCont then some q.exitSpan else none) q.exitZeroRej.isEmpty
      rw [hrt1]; dsimp only
      have hrm2 := routeMatchList_zero adp wCall ch.channelId ch.measureId q.matchCont ch.flowStreamKey
        q.exitRemDt p.matchEdges q.matchPairs hmp0 vr.run.intBufs vr.run.pendingTokens 0 q.exitZeroHops
        q.outRef (if q.matchCont then some q.exitSpan else none) q.visits
      let rm2 := routeMatchList adp wCall ch.channelId ch.measureId q.matchCont ch.flowStreamKey
        q.exitRemDt p.matchEdges q.matchPairs vr.run.intBufs vr.run.pendingTokens 0 q.exitZeroHops
        q.outRef (if q.matchCont then some q.exitSpan else none) q.visits
      have hrt3 : routeAllocated adp rm2.1 ch.measureId q.emitLoc q.matchCont ch.flowStreamKey q.exitRemDt
          q.restAllocs rm2.2.1 rm2.2.2.1 q.exitZeroHops q.outRef q.exitZeroRej
          (if q.matchCont then some q.exitSpan else none) q.exitZeroRej.isEmpty =
          (wCall, vr.run.intBufs, vr.run.pendingTokens) := by
        rw [hrm2.1, hrm2.2.1, hrm2.2.2.1]
        exact routeAllocated_zero adp wCall ch.measureId q.emitLoc q.matchCont ch.flowStreamKey q.exitRemDt
          q.restAllocs hrest0.1 vr.run.intBufs vr.run.pendingTokens q.exitZeroHops q.outRef q.exitZeroRej
          (if q.matchCont then some q.exitSpan else none) q.exitZeroRej.isEmpty
      rw [hrt3]; dsimp only
      have heu2 := foldl_emitUnhandled_zero adp ch.measureId q.spillDt vr.run.sourceTag
        (fun i => if q.matchCont then some (.matchSpill ch.nodeId.val i ch.flowStreamKey) else none)
        (indexFrom 0 rm2.2.2.2.1) (indexFrom_snd_zero rm2.2.2.2.1 hrm2.2.2.2.1 0)
        (wCall, vr.run.nextChannelId, vr.run.unhandledChs)
      rw [heu2]; dsimp only
      have heu3 : emitUnhandled adp wCall vr.run.nextChannelId vr.run.unhandledChs ch.measureId q.spillDt
          q.restRem q.emitLoc (if q.matchCont then some (.restSpill ch.nodeId.val ch.flowStreamKey) else none)
          vr.run.sourceTag = (wCall, vr.run.nextChannelId, vr.run.unhandledChs) := by
        unfold emitUnhandled; rw [hrest0.2]; simp
      rw [heu3]; dsimp only
      have hL0 : ledgerWorldSettle vr.run.ledger ch.measureId q.consumed (rm2.2.2.2.2 + q.restRem) = vr.run.ledger := by
        funext m
        unfold ledgerWorldSettle
        rw [hq_hold.2.1, hrm2.2.2.2.2, hrest0.2, Rat.add_zero]
        by_cases hm : m = ch.measureId
        · subst hm; simp only [↓reduceIte]
          cases vr.run.ledger ch.measureId
          congr 1 <;> exact Rat.add_zero _
        · simp only [hm, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, rfl, hL0⟩
    refine ⟨hRunFields.1, hchNext.1, hchNext.2.1, hchNext.2.2, hRunFields.2.1, hRunFields.2.2.1,
            hRunFields.2.2.2.1, hRunFields.2.2.2.2.1, hRunFields.2.2.2.2.2, ?_⟩
    intro se dt'
    apply pickNextStage2Item_ne_outCh cg _ se dt' cid
    intro c hc hcid
    rw [hRunFields.1, List.mem_append, List.mem_cons] at hc
    rcases hc with hpre | (rfl | hsuf)
    · exact False.elim (hothers.1 c hpre (hcid.trans hhit.1.symm))
    · exact Or.inr (Or.inl hchNext.2.2)
    · exact False.elim (hothers.2 c hsuf (hcid.trans hhit.1.symm))
  · intro hnotPulse hclose
    let p := mkSettleOutPre cg ch dTau
    let streamInfo : OutChannelStreamInfo nM nC Locus :=
      { channelId := ch.channelId, measureId := ch.measureId
      , conceptId := some ch.conceptId, params := ch.params, dTau := p.dt
      , budget := p.budget
      , inLocus := ch.inLocus, outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }
    let rep := (adp.outChannelStream vr.world streamInfo).2
    let q := mkSettleOutPost ch p rep
    have hUnfold : (vrSettleOutChAt adp vr cid dTau).run =
        (vrSettleOutChWorldRun adp vr pre ch suf dTau).2 :=
      (vrSettleOutChAt_some adp vr cid dTau pre suf ch hsp).2
    have hOutChs : (vrSettleOutChAt adp vr cid dTau).run.outChannels = pre ++ (q.chNext :: suf) := by
      rw [hUnfold]
      unfold vrSettleOutChWorldRun; dsimp only [letIn]
      rw [hCallRep hnotPulse]
    have hchNext : q.chNext.closed = true ∧ q.chNext.q = 0 ∧ q.chNext.steppedThisTick = false := by
      refine ⟨by dsimp only [q, mkSettleOutPost]; rw [hnotPulse, hclose]; rfl, ?_, ?_⟩
      · dsimp only [q, mkSettleOutPost, sanitizedControlVolumeStep, controlVolumeStep]
        rw [hnotPulse, hclose]; rfl
      · dsimp only [q, mkSettleOutPost]
        rw [hnotPulse, hclose]; rfl
    have hcl_mem : ∀ c ∈ (vrSettleOutChAt adp vr cid dTau).run.outChannels, c.channelId = cid → c.closed = true := by
      intro c hc hcid
      rw [hOutChs, List.mem_append, List.mem_cons] at hc
      rcases hc with hpre | (rfl | hsuf)
      · exact False.elim (hothers.1 c hpre (hcid.trans hhit.1.symm))
      · exact hchNext.1
      · exact False.elim (hothers.2 c hsuf (hcid.trans hhit.1.symm))
    refine ⟨hOutChs, hchNext.1, hchNext.2.1, hchNext.2.2, ?_, ?_, ?_⟩
    · intro se dt'
      exact pickNextStage2Item_ne_outCh cg _ se dt' cid (fun c hc hcid => Or.inl (hcl_mem c hc hcid))
    · intro dt'
      have hnone := splitActiveOutCh_none_of_closed cid (vrSettleOutChAt adp vr cid dTau).run.outChannels hcl_mem
      generalize vrSettleOutChAt adp vr cid dTau = r1 at hnone ⊢
      unfold vrSettleOutChAt
      split
      · rfl
      · rename_i pre' ch' suf' hsp'; rw [hnone] at hsp'; cases hsp'
    · intro hdq
      have hdq0 : fclamp p.dq (𝟘 : Rat) ch.q = (𝟘 : Rat) := hClamp0 p.dq (by rw [hdq]; exact Rat.le_refl)
      have hbud0 : (𝟙 ⊟ fclamp p.wFlow (𝟘 : Rat) (𝟙 : Rat)) ⊠ (𝟘 : Rat) = (𝟘 : Rat) :=
        OGMR.mul_zero (α := Rat) _
      have hcu := controlVolume_close_unsealing (α := Rat) ch.q (fclamp p.wFlow (𝟘 : Rat) (𝟙 : Rat)) (normalizeGains (rep.matchList.map (·.gain)))
      have hq_unseal : q.dq' = 0 ∧ q.consumed = 0 ∧ q.out.mu_flow = 0 ∧ sumList q.out.mu_matches + q.out.mu_rest = ch.q := by
        dsimp only [q, mkSettleOutPost, sanitizedControlVolumeStep]
        rw [hdq0, hnotPulse, hclose]
        simp only [Bool.false_or]
        rw [hbud0, hClamp00 rep.consumed]
        exact ⟨rfl, rfl, hcu.2.1, hcu.2.2.2.2.2.2⟩
      refine ⟨hq_unseal.1, hq_unseal.2.1, hq_unseal.2.2.1, hq_unseal.2.2.2, ?_⟩
      intro m
      rw [hUnfold]
      unfold vrSettleOutChWorldRun; dsimp only [letIn]
      rw [hCallRep hnotPulse]
      unfold ledgerWorldSettle
      by_cases hm : m = ch.measureId
      · simp only [hm, ↓reduceIte]; exact by change (vr.run.ledger ch.measureId).absorbed + q.consumed = _; rw [hq_unseal.2.1, Rat.add_zero]
      · simp only [hm, ↓reduceIte]

/-! ## 3. `UnhandledNonneg` & Exact Zero-Backlog Terminal Sink Flush -/

/-- `vrFlushPersistentUnhandled` preserves `UnhandledNonneg` (carried in `RunNonneg`) and leaves
    **exact** `u.pendingAmt = 0` on every open persistent `OUT(NONE)` channel. -/
theorem vrFlushPersistentUnhandled_exact_zero {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    UnhandledNonneg (vrFlushPersistentUnhandled adp vr).run ∧
    ∀ u ∈ (vrFlushPersistentUnhandled adp vr).run.unhandledChs,
      !u.closed → u.pendingAmt = 0 := by
  refine ⟨(vrFlushPersistentUnhandled adp vr).inv.2.1.2.2.2.2.2, ?_⟩
  unfold vrFlushPersistentUnhandled; dsimp only
  exact foldl_snoc_forall
    (fun (u : UnhandledChState nM Locus) => (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt)
    (fun (u : UnhandledChState nM Locus) => !u.closed → u.pendingAmt = 0)
    (flushUnhandledStep adp vr.run.sourceTag)
    (fun acc u hu => by
      dsimp only [flushUnhandledStep]
      by_cases hcond : (!u.closed && decide (u.pendingAmt > (0 : Rat))) = true
      · simp only [hcond, ↓reduceIte]; exact ⟨_, _, rfl, fun _ => rfl⟩
      · simp only [hcond]
        refine ⟨_, _, rfl, fun hopen => ?_⟩
        have hnotgt : ¬ (u.pendingAmt > (0 : Rat)) := fun hgt => hcond (by simp [hopen, hgt])
        exact Rat.le_antisymm (Rat.not_lt.mp hnotgt) hu.1)
    vr.run.unhandledChs vr.world [] (fun _ h => by cases h) vr.inv.2.1.2.2.2.2.2

/-- Full `stepRunCore` unconditionally preserves `UnhandledNonneg` (baked into `RunNonneg`). -/
theorem engine_stepRunCore_preserves_unhandledNonneg {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat) :
    UnhandledNonneg (stepRunCore clex cg adp cfg vr dTau).run :=
  (stepRunCore clex cg adp cfg vr dTau).inv.2.1.2.2.2.2.2

/-! ## 4. Universal `bisectLifCrossing` Bounds, Exact Zero-Leak Crossing & 32-Step Bracket Precision -/

/-- Exact rational evaluator queried by `bisectLifCrossing` during `StepMode.exactSubstep`. -/
def bisectLifEval (decay : DecayModel) (availDecay gamma a0 amt dTau tau : Rat) : Rat :=
  let dTauEff := fmin (clampNonneg tau) (clampNonneg availDecay)
  let aFactor := if dTauEff > 0 then fclamp (decay.eval gamma dTauEff).1 0 1 else 1
  let bFactor := fclamp (decay.eval gamma tau).2 0 1
  aFactor * a0 + bFactor * (amt * (tau / dTau))

private def pow2Rat : Nat → Rat
  | 0 => 1
  | k + 1 => 2 * pow2Rat k

private theorem pow2Rat_pos (k : Nat) : (0 : Rat) < pow2Rat k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    unfold pow2Rat
    have h2 : (0 : Rat) < 2 := by decide +kernel
    exact Rat.lt_iff_le_and_ne.mpr
      ⟨Rat.mul_nonneg (Rat.le_of_lt h2) (Rat.le_of_lt ih),
       (OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt h2, Rat.ne_of_lt h2⟩ ⟨Rat.le_of_lt ih, Rat.ne_of_lt ih⟩).2⟩

private theorem rat_mid_bounds {lo hi : Rat} (hle : lo ≤ hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi ∧
    (lo + hi) / 2 - lo = (hi - lo) / 2 ∧ hi - (lo + hi) / 2 = (hi - lo) / 2 := by
  grind

private theorem bisectLifCrossing_go_bracket (theta : Rat) (evalAt : Rat → Rat) :
    ∀ (k : Nat) (lo hi : Rat),
      lo ≤ hi → evalAt lo < theta → theta ≤ evalAt hi →
      ∃ lo' : Rat,
        lo ≤ lo' ∧ lo' ≤ bisectLifCrossing.go theta evalAt k lo hi ∧
        bisectLifCrossing.go theta evalAt k lo hi ≤ hi ∧
        bisectLifCrossing.go theta evalAt k lo hi - lo' = (hi - lo) / pow2Rat k ∧
        evalAt lo' < theta ∧
        theta ≤ evalAt (bisectLifCrossing.go theta evalAt k lo hi) := by
  intro k; induction k with
  | zero =>
    intro lo hi hle hlo hhi
    unfold bisectLifCrossing.go pow2Rat
    have h1 : (hi - lo) / (1 : Rat) = hi - lo := by
      rw [Rat.div_def]; have : (1 : Rat)⁻¹ = 1 := by decide +kernel
      rw [this, Rat.mul_one]
    exact ⟨lo, Rat.le_refl, hle, Rat.le_refl, h1.symm, hlo, hhi⟩
  | succ k ih =>
    intro lo hi hle hlo hhi
    unfold bisectLifCrossing.go
    have hmid := rat_mid_bounds hle
    have hdiv2 : ∀ a : Rat, (a / 2) / pow2Rat k = a / pow2Rat (k + 1) := fun a => by
      have hpne : pow2Rat k ≠ 0 := (Rat.ne_of_lt (pow2Rat_pos k)).symm
      rw [pow2Rat, Rat.div_def, Rat.div_def, Rat.div_def, Rat.mul_assoc]
      congr 1
      exact (Rat.mul_comm _ _).trans (OGMR.inv_mul_rev (α := Rat) (show (2 : Rat) ≠ 0 by decide +kernel) hpne).symm
    by_cases hm : evalAt ((lo + hi) / 2) ≥ theta
    · simp only [hm, ↓reduceIte]
      rcases ih lo ((lo + hi) / 2) hmid.1 hlo hm with ⟨lo', h1, h2, h3, h4, h5, h6⟩
      refine ⟨lo', h1, h2, Rat.le_trans h3 hmid.2.1, ?_, h5, h6⟩
      rw [h4, hmid.2.2.1, hdiv2]
    · simp only [hm, ↓reduceIte]
      have hmlt : evalAt ((lo + hi) / 2) < theta := Rat.not_le.mp hm
      rcases ih ((lo + hi) / 2) hi hmid.2.1 hmlt hhi with ⟨lo', h1, h2, h3, h4, h5, h6⟩
      refine ⟨lo', Rat.le_trans hmid.1 h1, h2, h3, ?_, h5, h6⟩
      rw [h4, hmid.2.2.2, hdiv2]

/-- In `EXACT_SUBSTEP` mode, for any duration $\Delta\tau \ge 0$, intra-step LIF threshold crossing
computation returns a crossing time $\tau_0 \in [0, \Delta\tau]$. Under $\Delta\tau > 0$ and
positive incoming continuous amount $A > 0$: when leak is zero ($\gamma = 0$) and
$a_0 \le \Theta \le a_0 + A$, $\tau_0$ solves the exact linear crossing equation
$a_0 + A \cdot (\tau_0 / \Delta\tau) = \Theta$ (requiring $\Delta\tau > 0$ for division by
$\Delta\tau$); when $\gamma > 0$ and the configured decay evaluator brackets the crossing across
the interval endpoints (strictly below $\Theta$ at $0$ and at least $\Theta$ at $\Delta\tau$),
32-step rational bisection brackets the crossing point within width $\Delta\tau / 2^{32}$ inside
$[0, \Delta\tau]$. -/
@[ogmr_prop lifecycle_pipeline 30 "Intra-Step LIF Crossing and 32-Step Bracketing"]
theorem bisectLifCrossing_bounds_and_zero_leak_exact
    (decay : DecayModel) (availDecay theta gamma a0 amt dTau : Rat) :
    ((0 : Rat) ≤ bisectLifCrossing decay availDecay theta gamma a0 amt dTau ∧
     bisectLifCrossing decay availDecay theta gamma a0 amt dTau ≤ clampNonneg dTau) ∧
    (0 < dTau → 0 < amt → gamma ≤ 0 → a0 ≤ theta → theta ≤ a0 + amt →
      a0 + amt * (bisectLifCrossing decay availDecay theta gamma a0 amt dTau / dTau) = theta) ∧
    (0 < dTau → 0 < amt → 0 < gamma →
      bisectLifEval decay availDecay gamma a0 amt dTau 0 < theta →
      theta ≤ bisectLifEval decay availDecay gamma a0 amt dTau dTau →
      ∃ lo : Rat,
        (0 : Rat) ≤ lo ∧
        lo ≤ bisectLifCrossing decay availDecay theta gamma a0 amt dTau ∧
        bisectLifCrossing decay availDecay theta gamma a0 amt dTau ≤ dTau ∧
        bisectLifCrossing decay availDecay theta gamma a0 amt dTau - lo = dTau / ((2 : Rat) ^ 32) ∧
        bisectLifEval decay availDecay gamma a0 amt dTau lo < theta ∧
        theta ≤ bisectLifEval decay availDecay gamma a0 amt dTau (bisectLifCrossing decay availDecay theta gamma a0 amt dTau)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bisectLifCrossing
    by_cases hbad : dTau ≤ 0 ∨ amt ≤ 0
    · simp only [hbad, ↓reduceIte]
      exact ⟨Rat.le_refl, clampNonneg_nonneg dTau⟩
    · simp only [hbad, ↓reduceIte]
      have hdt_pos : (0 : Rat) < dTau := Rat.not_le.mp (fun h => hbad (Or.inl h))
      have hdt_nn : (0 : Rat) ≤ dTau := Rat.le_of_lt hdt_pos
      have hclamp_eq : clampNonneg dTau = dTau := clampNonneg_of_nonneg hdt_nn
      rw [hclamp_eq]
      split
      · exact r_fclamp_bounds hdt_nn
      · exact r_fclamp_bounds hdt_nn
  · intro hdt_pos hamt_pos hgm ha0 htop
    have hnotbad : ¬ (dTau ≤ 0 ∨ amt ≤ 0) := by
      intro h; cases h with
      | inl h1 => exact Rat.not_lt.mpr h1 hdt_pos
      | inr h2 => exact Rat.not_lt.mpr h2 hamt_pos
    unfold bisectLifCrossing
    simp only [hnotbad, hgm, ↓reduceIte]
    have hnum_nn : (0 : Rat) ≤ (theta - a0) * dTau :=
      Rat.mul_nonneg (r_sub_nonneg ha0) (Rat.le_of_lt hdt_pos)
    have hnum_le : (theta - a0) * dTau ≤ amt * dTau := by
      have hta : theta - a0 ≤ amt := by
        have h1 := add_le_add_right (α := Rat) (-a0) htop
        change theta + -a0 ≤ (a0 + amt) + -a0 at h1
        rw [Rat.add_comm a0 amt, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1
        rwa [Rat.sub_eq_add_neg]
      exact Rat.mul_le_mul_of_nonneg_right hta (Rat.le_of_lt hdt_pos)
    have hamt_inv_pos : (0 : Rat) < amt⁻¹ :=
      (OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hamt_pos, Rat.ne_of_lt hamt_pos⟩).1 |> fun hnn =>
        Rat.lt_iff_le_and_ne.mpr ⟨hnn, (OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hamt_pos, Rat.ne_of_lt hamt_pos⟩).2⟩
    have hamt_ne : amt ≠ 0 := Rat.ne_of_gt hamt_pos
    have hdt_ne : dTau ≠ 0 := Rat.ne_of_gt hdt_pos
    have hdiv_nn : (0 : Rat) ≤ ((theta - a0) * dTau) / amt :=
      Rat.mul_nonneg hnum_nn (Rat.le_of_lt hamt_inv_pos)
    have hdiv_le : ((theta - a0) * dTau) / amt ≤ dTau := by
      have h1 := Rat.mul_le_mul_of_nonneg_right hnum_le (Rat.le_of_lt hamt_inv_pos)
      have hrhs : (amt * dTau) * amt⁻¹ = dTau := by
        rw [Rat.mul_comm amt dTau, Rat.mul_assoc, Rat.mul_inv_cancel amt hamt_ne, Rat.mul_one]
      change ((theta - a0) * dTau) * amt⁻¹ ≤ (amt * dTau) * amt⁻¹ at h1
      rwa [hrhs] at h1
    have hfc : fclamp (((theta - a0) * dTau) / amt) 0 dTau = ((theta - a0) * dTau) / amt := by
      unfold fclamp
      rw [fmax_eq_right (α := Rat) hdiv_nn, fmin_eq_right (α := Rat) hdiv_le]
    rw [hfc]
    have hsimp : amt * ((((theta - a0) * dTau) / amt) / dTau) = theta - a0 := by
      rw [Rat.div_def, Rat.div_def]
      have h1 : amt * amt⁻¹ = 1 := Rat.mul_inv_cancel amt hamt_ne
      have h2 : dTau * dTau⁻¹ = 1 := Rat.mul_inv_cancel dTau hdt_ne
      grind
    grind
  · intro hdt_pos hamt_pos hgm_pos hev0 hevT
    have hnotbad : ¬ (dTau ≤ 0 ∨ amt ≤ 0) := by
      intro h; cases h with
      | inl h1 => exact Rat.not_lt.mpr h1 hdt_pos
      | inr h2 => exact Rat.not_lt.mpr h2 hamt_pos
    have hnotgm : ¬ (gamma ≤ 0) := Rat.not_le.mpr hgm_pos
    unfold bisectLifCrossing
    simp only [hnotbad, hnotgm, ↓reduceIte]
    have hbr := bisectLifCrossing_go_bracket theta (bisectLifEval decay availDecay gamma a0 amt dTau) 32 0 dTau
      (Rat.le_of_lt hdt_pos) hev0 hevT
    rcases hbr with ⟨lo, hlo0, hlo_le, hhi_le, hwid, hevLo, hevHi⟩
    have hhi0 : (0 : Rat) ≤ bisectLifCrossing.go theta (bisectLifEval decay availDecay gamma a0 amt dTau) 32 0 dTau :=
      Rat.le_trans hlo0 hlo_le
    have hfc : fclamp (bisectLifCrossing.go theta (bisectLifEval decay availDecay gamma a0 amt dTau) 32 0 dTau) 0 dTau =
               bisectLifCrossing.go theta (bisectLifEval decay availDecay gamma a0 amt dTau) 32 0 dTau := by
      unfold fclamp
      rw [fmax_eq_right (α := Rat) hhi0, fmin_eq_right (α := Rat) hhi_le]
    change ∃ lo : Rat, (0 : Rat) ≤ lo ∧
      lo ≤ fclamp (bisectLifCrossing.go theta (bisectLifEval decay availDecay gamma a0 amt dTau) 32 0 dTau) 0 dTau ∧
      fclamp (bisectLifCrossing.go theta (bisectLifEval decay availDecay gamma a0 amt dTau) 32 0 dTau) 0 dTau ≤ dTau ∧
      fclamp (bisectLifCrossing.go theta (bisectLifEval decay availDecay gamma a0 amt dTau) 32 0 dTau) 0 dTau - lo = dTau / ((2 : Rat) ^ 32) ∧
      bisectLifEval decay availDecay gamma a0 amt dTau lo < theta ∧
      theta ≤ bisectLifEval decay availDecay gamma a0 amt dTau (fclamp (bisectLifCrossing.go theta (bisectLifEval decay availDecay gamma a0 amt dTau) 32 0 dTau) 0 dTau)
    rw [hfc]
    have hpow : pow2Rat 32 = ((2 : Rat) ^ 32) := by decide +kernel
    have hsub0 : dTau - 0 = dTau := by rw [Rat.sub_eq_add_neg]; change dTau + 0 = dTau; exact Rat.add_zero dTau
    rw [hsub0, hpow] at hwid
    exact ⟨lo, hlo0, hlo_le, hhi_le, hwid, hevLo, hevHi⟩

/-! ## 5. Universal Firing Conditions for All 5 v1.0 `DiagnosticCode`s -/

/-- Diagnostic logger adapter wrapper recording every `Diagnostic` emitted by Core. -/
def diagRecorderAdapter {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) :
    Adapter nM nC (W × List Diagnostic) Locus where
  inChannelOpen       := fun p info => let r := adp.inChannelOpen p.1 info; ((r.1, p.2), r.2)
  inChannelStep       := fun p info => let r := adp.inChannelStep p.1 info; ((r.1, p.2), r.2)
  inChannelClose      := fun p info => (adp.inChannelClose p.1 info, p.2)
  outChannelOpen      := fun p info => let r := adp.outChannelOpen p.1 info; ((r.1, p.2), r.2)
  outChannelPulse    := fun p info => let r := adp.outChannelPulse p.1 info; ((r.1, p.2), r.2)
  outChannelStream   := fun p info => let r := adp.outChannelStream p.1 info; ((r.1, p.2), r.2)
  outChannelClose     := fun p info => (adp.outChannelClose p.1 info, p.2)
  mergeLoci    := fun p xs => let r := adp.mergeLoci p.1 xs; ((r.1, p.2), r.2)
  onDiagnostic := fun p d => (adp.onDiagnostic p.1 d, p.2 ++ [d])

/-- `ACTIVATION_LIMIT_HIT` fires via `diagnostic` (reporting the configured activation limit on
absent channel `0`) if and only if per-tick activation fuel reaches zero while unfinished work
still remains at the end of Stage 2. -/
@[ogmr_prop lifecycle_firewall 90 "ACTIVATION_LIMIT_HIT Diagnostic Condition"]
theorem engine_diag_activationLimitHit_iff {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (se : List Nat) (dt : Rat) (ff : Nat)
    (vr : VerifiedRun cg (W × List Diagnostic) Locus) :
    let res := vrEmitMaxActDiag (diagRecorderAdapter adp) cfg se dt ff vr
    let lim : Rat := cfg.maxActivationsPerStep
    let hit := ff = 0 ∧ hasUnfinishedWork cg vr.run se dt = true
    (res.2 = true ↔ hit) ∧
    (res.1.world.2 = vr.world.2 ++
      [{ code := .activationLimitHit, channelId := ChannelId.none, reported := lim, clamped := lim, sourceTag := vr.run.sourceTag }] ↔ hit) ∧
    (res.2 = false → res.1.world.2 = vr.world.2) := by
  dsimp only
  unfold vrEmitMaxActDiag
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · rename_i h
    simp [h, diagRecorderAdapter]
  · rename_i h
    have hlen : ∀ d : Diagnostic, vr.world.2 ≠ vr.world.2 ++ [d] := by
      intro d he
      have := congrArg List.length he
      simp at this
    simp [h, hlen]

/-- In the exact-rational runtime model, on every `OUT(concept)` channel settlement
(`outChannelPulse` or `outChannelStream`), the runtime emits out-of-range clamping notifications
via `diagnostic` in order: `CONSUMED_CLAMPED` when reported consumption falls outside
$[0, \text{budget}]$ (against the post-`FLOW` `budget`), and `MATCH_GAIN_CLAMPED` when raw adapter
replies contain any negative match gain (clamped to `0`) or when positive gains within that single
output settlement sum to $> 1$ (proportionally normalized to sum to `1` while preserving pairwise
ratios). Non-finite IEEE-754 values at floating-point boundaries are defined in the clamping table
below and Tier 3. -/
@[ogmr_prop lifecycle_firewall 95 "OUT Step Clamping Diagnostics"]
theorem engine_diag_outStep_consumed_and_matchGain_exact {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (isPulse : Bool) (cid : ChannelId) (m0 : Fin nM) (cId : Fin nC) (params : List Rat)
    (dt budget : Rat) (inLoc outLoc : Locus) (srcTag : Nat) :
    let rep : OutStepReply Locus :=
      if isPulse then
        (adp.outChannelPulse w
          { channelId := cid, measureId := m0, conceptId := some cId
          , params := params, budget := budget
          , inLocus := inLoc, outLocus := outLoc, sourceTag := srcTag }).2
      else
        (adp.outChannelStream w
          { channelId := cid, measureId := m0, conceptId := some cId
          , params := params, dTau := dt, budget := budget
          , inLocus := inLoc, outLocus := outLoc, sourceTag := srcTag }).2
    let matchHasNeg := rep.matchList.any (fun r => decide (r.gain < 0))
    let matchPosSum := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
    let dCons : List Diagnostic :=
      if decide (rep.consumed < 0) || decide (rep.consumed > budget) then
        [{ code := .consumedClamped, channelId := cid
         , reported := rep.consumed, clamped := fclamp rep.consumed 0 budget, sourceTag := srcTag }]
      else []
    let dMatch : List Diagnostic :=
      if matchHasNeg || decide (matchPosSum > 1) then
        [{ code := .matchGainClamped, channelId := cid
         , reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag }]
      else []
    (vrCallOutStep (diagRecorderAdapter adp) (w, []) isPulse cid m0 cId params dt budget inLoc outLoc srcTag).1.2 =
      dCons ++ dMatch := by
  have haux : ∀ (wRaw : W) (rep : OutStepReply Locus),
      let c' := fclamp rep.consumed 0 budget
      let w1b : W × List Diagnostic :=
        if decide (rep.consumed < 0) || decide (rep.consumed > budget) then
          (adp.onDiagnostic wRaw { code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag },
           [] ++ [{ code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag }])
        else (wRaw, [])
      let matchHasNeg := rep.matchList.any (fun r => decide (r.gain < 0))
      let matchPosSum := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
      let w1 : W × List Diagnostic :=
        if matchHasNeg || decide (matchPosSum > 1) then
          (adp.onDiagnostic w1b.1 { code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag },
           w1b.2 ++ [{ code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag }])
        else w1b
      w1.2 =
        (if decide (rep.consumed < 0) || decide (rep.consumed > budget) then
          [{ code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag }] else []) ++
        (if matchHasNeg || decide (matchPosSum > 1) then
          [{ code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag }] else []) := by
    intro wRaw rep; dsimp only
    let c' := fclamp rep.consumed 0 budget
    let matchHasNeg := rep.matchList.any (fun r => decide (r.gain < 0))
    let matchPosSum := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
    let dCons : List Diagnostic :=
      if decide (rep.consumed < 0) || decide (rep.consumed > budget) then
        [{ code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag }] else []
    let dMatch : List Diagnostic :=
      if matchHasNeg || decide (matchPosSum > 1) then
        [{ code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag }] else []
    have h1 :
        (if decide (rep.consumed < 0) || decide (rep.consumed > budget) then
          (adp.onDiagnostic wRaw { code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag },
           [] ++ [{ code := .consumedClamped, channelId := cid, reported := rep.consumed, clamped := c', sourceTag := srcTag }])
        else (wRaw, [])).2 = dCons := by
      by_cases h : (decide (rep.consumed < 0) || decide (rep.consumed > budget)) = true <;> simp [h, dCons]
    have h2 : ∀ (st : W × List Diagnostic),
        (if matchHasNeg || decide (matchPosSum > 1) then
          (adp.onDiagnostic st.1 { code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag },
           st.2 ++ [{ code := .matchGainClamped, channelId := cid, reported := matchPosSum, clamped := fclamp matchPosSum 0 1, sourceTag := srcTag }])
        else st).2 = st.2 ++ dMatch := fun st => by
      by_cases h : (matchHasNeg || decide (matchPosSum > 1)) = true <;> simp [h, dMatch]
    rw [h2, h1]
  cases isPulse with
  | true =>
    dsimp only [vrCallOutStep, diagRecorderAdapter, ↓reduceIte]
    exact haux _ _
  | false =>
    dsimp only [vrCallOutStep, diagRecorderAdapter, Bool.false_eq_true, ↓reduceIte]
    exact haux _ _

private theorem refillOutCh_diagRecorder_none {nM nC nCV : Nat} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (w : W) (ds : List Diagnostic)
    (t : Token nM nCV Locus) (tickDt : Rat) (cs : List (OutChState nM nC nCV Locus))
    (h : refillOutCh adp w t tickDt cs = none) :
    refillOutCh (diagRecorderAdapter adp) (w, ds) t tickDt cs = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold refillOutCh at h ⊢
    split at h
    · cases h
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      cases hcs : refillOutCh adp w t tickDt cs with
      | none => rw [ih hcs]; rfl
      | some p => rw [hcs] at h; cases h

private theorem resolvePoolLocus_diagRecorder {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (ds : List Diagnostic) (fallback : Locus)
    (existing : Option (Locus × Rat)) (incoming : List (Locus × Rat)) :
    let res := resolvePoolLocus adp w fallback existing incoming
    resolvePoolLocus (diagRecorderAdapter adp) (w, ds) fallback existing incoming =
      ((res.1, ds), res.2) := by
  unfold resolvePoolLocus
  dsimp only
  split <;> rfl

private theorem addToIntBuf_world {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w w' : W)
    (edgeId : Nat) (m0 : Fin nM) (share : Rat) (locus : Locus) (remDt span : Rat)
    (bufs bufs' : List (IntBuf nM nCV Locus))
    (h : addToIntBuf adp w edgeId m0 share locus remDt span bufs = some (w', bufs')) :
    w' = w := by
  induction bufs generalizing bufs' with
  | nil => cases h
  | cons ib ibs ih =>
    unfold addToIntBuf at h
    split at h
    · cases h; rfl
    · cases hgo : addToIntBuf adp w edgeId m0 share locus remDt span ibs with
      | none => rw [hgo] at h; cases h
      | some p => rw [hgo] at h; cases h; exact ih p.2 hgo

private theorem routeAllocated_world {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (m0 : Fin nM) (locus : Locus) (isCont : Bool) (sk : StreamKey) (remDt : Rat)
    (allocs : List (CoreEdge nCV × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (zh : Nat) (rs : Rat) (zr : List (ZeroVisit nCV Locus))
    (spanDt : Option Rat) (credit : Bool) :
    (routeAllocated adp w m0 locus isCont sk remDt allocs bufs toks zh rs zr spanDt credit).1 = w := by
  induction allocs generalizing w bufs toks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨e, share⟩
    unfold routeAllocated
    by_cases hs0 : share = 0
    · simp only [hs0, ↓reduceIte]; exact ih w bufs toks
    · simp only [hs0, ↓reduceIte]
      cases e.bandwidth with
      | infinite => exact ih w bufs _
      | finite b =>
        cases hadd : addToIntBuf adp w e.edgeId m0 share locus remDt (arrivalSpan isCont remDt spanDt) bufs with
        | none => exact ih w _ toks
        | some p1 =>
          rw [ih p1.1 p1.2 toks]
          exact addToIntBuf_world adp w p1.1 e.edgeId m0 share locus remDt (arrivalSpan isCont remDt spanDt) bufs p1.2 hadd

private theorem emitUnhandled_diagRecorder_snd {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W × List Diagnostic) (nextId : ChannelId)
    (chs : List (UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat)
    (loc : Locus) (pKey : Option UnhandledKey) (tag : Nat) :
    (emitUnhandled (diagRecorderAdapter adp) w nextId chs m dTau amt loc pKey tag).1.2 = w.2 := by
  unfold emitUnhandled
  split
  · rfl
  · cases pKey with
    | none => rfl
    | some key =>
      dsimp only
      split
      · dsimp only
        split <;> rfl
      · rfl

private theorem bandwidthClamped_list_mem_iff (cid : ChannelId) (srcTag : Nat) (bw : Bandwidth Rat) (d : Diagnostic) :
    d ∈ (match bw with
      | .infinite => ([] : List Diagnostic)
      | .finite b =>
        if b < 0 then [{ code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag }]
        else []) ↔
    ∃ b : Rat, bw = .finite b ∧ b < 0 ∧
      d = { code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag } := by
  cases bw with
  | infinite =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _, _⟩; cases h
  | finite b0 =>
    by_cases hlt : b0 < 0
    · simp only [hlt, ↓reduceIte, List.mem_singleton]
      constructor
      · intro hd; exact ⟨b0, rfl, hlt, hd⟩
      · rintro ⟨b, hfin, _, hd⟩; injection hfin with hb; subst hb; exact hd
    · simp only [hlt, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨b, hfin, hlt', _⟩
      injection hfin with hb; subst hb; exact hlt hlt'

/-- In the exact-rational runtime model, during boundary channel opening (`inChannelOpen` for a new
`IN` channel, or `outChannelOpen` when opening a fresh `OUT(concept)` channel rather than reusing
an open continuous stream), `BANDWIDTH_CLAMPED` fires via `diagnostic` on the newly allocated
`ChannelId` if and only if the Adapter returns a negative finite bandwidth $b < 0$, reporting $b$
and clamping the channel's stored effective bandwidth $B_{\text{eff}}$ to $0$ (IEEE-754 `NaN` and
$-\infty$ clamping at floating-point boundaries are defined in the clamping table below and
Tier 3). -/
@[ogmr_prop lifecycle_firewall 85 "BANDWIDTH_CLAMPED Diagnostic Condition"]
theorem engine_diag_bandwidthClamped_on_open {nM nC nCV : Nat}
    {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (w : W) :
    (∀ (srcTag : Nat) (initLoc : Locus) (entryCount : Nat) (chs : List (InChState nM nCV Locus))
       (cid : ChannelId) (entry : InEntryDef nM nCV),
      let openInfo : InChannelOpenInfo nM Locus :=
        { channelId := cid, measureId := entry.measure
        , entryIndex := chs.length, entryCount := entryCount
        , topologyBandwidth := entry.topoB, inLocus := initLoc, sourceTag := srcTag }
      let rep := (adp.inChannelOpen w openInfo).2
      let res := openAutoInStep (diagRecorderAdapter adp) srcTag initLoc entryCount ((w, []), chs, cid) entry
      res.1.2 = (match rep.bandwidth with
        | .infinite => []
        | .finite b =>
          if b < 0 then [{ code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag }]
          else []) ∧
      (∀ d : Diagnostic, d ∈ res.1.2 ↔ ∃ b : Rat, rep.bandwidth = .finite b ∧ b < 0 ∧
        d = { code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag }) ∧
      (∃ ch : InChState nM nCV Locus, res.2.1 = chs ++ [ch] ∧
        ch.bandwidth = clampBandwidth rep.bandwidth ∧
        ∀ b : Rat, rep.bandwidth = .finite b → b < 0 → ch.bandwidth = .finite 0)) ∧
    (∀ (cg : CoreGraph nM nC nCV) (vr : VerifiedRun cg (W × List Diagnostic) Locus)
       (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
       (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat),
      vr.world = (w, []) →
      refillOutCh adp w t tickDt vr.run.outChannels = none →
      let cid := vr.run.nextChannelId
      let fk : FlowKind := if t.isContinuous then .continuous else .pulse
      let pLoc := resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)
      let openInfo : OutChannelOpenInfo nM nC Locus :=
        { channelId := cid, flowKind := fk
        , measureId := t.measureId, conceptId := conceptId
        , params := params, topologyBandwidth := topoB, inLocus := pLoc.2
        , sourceTag := vr.run.sourceTag }
      let rep := (adp.outChannelOpen pLoc.1 openInfo).2
      let res := vrFeedHeadToOutChWorldRun (diagRecorderAdapter adp) vr t ts conceptId params topoB tickDt
      res.1.2 = (match rep.bandwidth with
        | .infinite => []
        | .finite b =>
          if b < 0 then [{ code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := vr.run.sourceTag }]
          else []) ∧
      (∀ d : Diagnostic, d ∈ res.1.2 ↔ ∃ b : Rat, rep.bandwidth = .finite b ∧ b < 0 ∧
        d = { code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := vr.run.sourceTag }) ∧
      (∃ ch : OutChState nM nC nCV Locus, res.2.outChannels = vr.run.outChannels ++ [ch] ∧
        ch.bandwidth = clampBandwidth rep.bandwidth ∧
        ∀ b : Rat, rep.bandwidth = .finite b → b < 0 → ch.bandwidth = .finite 0)) := by
  have hClampNeg : ∀ (bw : Bandwidth Rat) (b : Rat),
      bw = .finite b → b < 0 → clampBandwidth bw = .finite 0 := fun bw b hbw hlt => by
    rw [hbw]; unfold clampBandwidth; dsimp only; rw [clampNonneg_of_nonpos (Rat.le_of_lt hlt)]
  refine ⟨?_, ?_⟩
  · intro srcTag initLoc entryCount chs cid entry
    dsimp only
    let openInfo : InChannelOpenInfo nM Locus :=
      { channelId := cid, measureId := entry.measure
      , entryIndex := chs.length, entryCount := entryCount
      , topologyBandwidth := entry.topoB, inLocus := initLoc, sourceTag := srcTag }
    let op := adp.inChannelOpen w openInfo
    let rep := op.2
    have hdiag : (openAutoInStep (diagRecorderAdapter adp) srcTag initLoc entryCount ((w, []), chs, cid) entry).1.2 =
        (match rep.bandwidth with
          | .infinite => []
          | .finite b =>
            if b < 0 then [{ code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag }]
            else []) := by
      unfold openAutoInStep
      dsimp only [diagRecorderAdapter]
      have haux : ∀ (w1 : W) (r : OpenReply Locus),
          let w1b : W × List Diagnostic := match r.bandwidth with
            | .infinite => (w1, [])
            | .finite b =>
              if b < 0 then
                (adp.onDiagnostic w1 { code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag },
                 [] ++ [{ code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag }])
              else (w1, [])
          let emitLoc :=
            let p := match r.newOutLocus with | some ol => (ol, true) | none => (initLoc, false)
            if p.2 then p.1 else initLoc
          (if r.shouldClose then
            (adp.inChannelClose w1b.1
              { channelId := cid, measureId := entry.measure, reason := .byWorld
              , inLocus := initLoc, outLocus := emitLoc, sourceTag := srcTag }, w1b.2)
           else w1b).2 =
          match r.bandwidth with
          | .infinite => []
          | .finite b =>
            if b < 0 then [{ code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag }]
            else [] := by
        intro w1 r; dsimp only
        cases r.shouldClose <;> cases r.bandwidth with
        | infinite => rfl
        | finite b => by_cases hlt : b < 0 <;> simp [hlt]
      exact haux op.1 op.2
    refine ⟨hdiag, fun d => by rw [hdiag]; exact bandwidthClamped_list_mem_iff cid srcTag rep.bandwidth d, ?_⟩
    unfold openAutoInStep
    dsimp only [diagRecorderAdapter]
    exact ⟨_, rfl, rfl, hClampNeg rep.bandwidth⟩
  · intro cg vr t ts conceptId params topoB tickDt hwr href
    dsimp only
    let cid := vr.run.nextChannelId
    let fk : FlowKind := if t.isContinuous then .continuous else .pulse
    let pLoc := resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)
    let openInfo : OutChannelOpenInfo nM nC Locus :=
      { channelId := cid, flowKind := fk
      , measureId := t.measureId, conceptId := conceptId
      , params := params, topologyBandwidth := topoB, inLocus := pLoc.2
      , sourceTag := vr.run.sourceTag }
    let op := adp.outChannelOpen pLoc.1 openInfo
    let rep := op.2
    have href' : refillOutCh (diagRecorderAdapter adp) vr.world t tickDt vr.run.outChannels = none := by
      rw [hwr]; exact refillOutCh_diagRecorder_none adp w [] t tickDt vr.run.outChannels href
    have hpool' : resolvePoolLocus (diagRecorderAdapter adp) (w, []) t.locus none (tokenWeightedLoci t 1) =
        ((pLoc.1, []), pLoc.2) :=
      resolvePoolLocus_diagRecorder adp w [] t.locus none (tokenWeightedLoci t 1)
    have hw1b :
        (match rep.bandwidth with
          | .infinite => (op.1, [])
          | .finite b =>
            if b < 0 then
              (diagRecorderAdapter adp).onDiagnostic (op.1, [])
                { code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := vr.run.sourceTag }
            else (op.1, [])).2 =
        (match rep.bandwidth with
          | .infinite => []
          | .finite b =>
            if b < 0 then [{ code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := vr.run.sourceTag }]
            else []) := by
      cases rep.bandwidth with
      | infinite => rfl
      | finite b => by_cases hlt : b < 0 <;> simp [hlt, diagRecorderAdapter]
    have hdiag : (vrFeedHeadToOutChWorldRun (diagRecorderAdapter adp) vr t ts conceptId params topoB tickDt).1.2 =
        (match rep.bandwidth with
          | .infinite => []
          | .finite b =>
            if b < 0 then [{ code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := vr.run.sourceTag }]
            else []) := by
      have hclose_snd : ∀ (w' : W × List Diagnostic) (info : OutChannelCloseInfo nM nC Locus),
          ((diagRecorderAdapter adp).outChannelClose w' info).2 = w'.2 := fun _ _ => rfl
      have hif : ∀ (c : Bool) (w1 w2 : W × List Diagnostic) (r1 r2 : RunState nM nC nCV Locus)
          (rhs : List Diagnostic), w1.2 = rhs → w2.2 = rhs →
          (if c = true then (w1, r1) else (w2, r2)).1.2 = rhs := fun c _ _ _ _ _ h1 h2 => by
        cases c
        · exact h2
        · exact h1
      unfold vrFeedHeadToOutChWorldRun
      rw [href', hwr, hpool']
      dsimp only
      apply hif
      · rw [hclose_snd, emitUnhandled_diagRecorder_snd, routeAllocated_world]
        exact hw1b
      · exact hw1b
    refine ⟨hdiag, fun d => by rw [hdiag]; exact bandwidthClamped_list_mem_iff cid vr.run.sourceTag rep.bandwidth d, ?_⟩
    unfold vrFeedHeadToOutChWorldRun
    rw [href', hwr, hpool']
    dsimp only [diagRecorderAdapter]
    cases rep.shouldClose with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, hClampNeg rep.bandwidth⟩
    | true =>
      simp only [↓reduceIte]
      exact ⟨_, rfl, rfl, hClampNeg rep.bandwidth⟩

private theorem stepInChOne_world {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (dt : Rat) (cur : VerifiedRun cg W Locus) (cid : ChannelId)
    (ch : InChState nM nCV Locus)
    (hfind : cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) = some ch) :
    let dtPos := clampNonneg dt
    let budget : Bandwidth Rat :=
      if dtPos ≤ 0 then .finite 0
      else match clampBandwidth ch.bandwidth with
        | .infinite => .infinite
        | .finite b => .finite (b * dtPos)
    let stRes := adp.inChannelStep cur.world
      { channelId := ch.channelId, measureId := ch.measureId
      , dTau := dtPos, budget := budget
      , inLocus := ch.inLocus, outLocus := ch.effOutLocus
      , sourceTag := cur.run.sourceTag }
    let w1 := match budget with
      | .infinite =>
        if stRes.2.supply < 0 then
          adp.onDiagnostic stRes.1
            { code := .suppliedClamped, channelId := ch.channelId
            , reported := stRes.2.supply, clamped := 0, sourceTag := cur.run.sourceTag }
        else stRes.1
      | .finite cap =>
        let s := fclamp stRes.2.supply 0 cap
        if decide (stRes.2.supply < 0) || decide (stRes.2.supply > cap) then
          adp.onDiagnostic stRes.1
            { code := .suppliedClamped, channelId := ch.channelId
            , reported := stRes.2.supply, clamped := s, sourceTag := cur.run.sourceTag }
        else stRes.1
    let emitLoc :=
      let p := match stRes.2.newOutLocus with | some ol => (ol, true) | none => (ch.outLocus, ch.hasCustomOutLocus)
      if p.2 then p.1 else ch.inLocus
    (stepInChOne adp dt cur cid).world =
      if stRes.2.shouldClose then
        adp.inChannelClose w1
          { channelId := ch.channelId, measureId := ch.measureId
          , reason := .byWorld
          , inLocus := ch.inLocus, outLocus := emitLoc
          , sourceTag := cur.run.sourceTag }
      else w1 := by
  have hite : ∀ (p : Prop) [Decidable p] (c2 : VerifiedRun cg W Locus)
      (s : Rat) (loc : Locus) (ic : Bool) (rdt : Rat) (hfn : p → (0 : Rat) ≤ s),
      (if h : p then vrInflow c2 ch.targetNode ch.measureId s loc ic (.inCh ch.channelId) rdt (hfn h) else c2).world =
      c2.world := fun _ _ _ _ _ _ _ _ => by split <;> rfl
  unfold stepInChOne
  rw [hfind]
  dsimp only
  rw [hite]
  dsimp only
  by_cases hdt : clampNonneg dt ≤ 0
  · simp only [hdt, ↓reduceIte]; rfl
  · simp only [hdt, ↓reduceIte]
    cases clampBandwidth ch.bandwidth <;> rfl

/-- In the exact-rational runtime model, during Stage 1 stepping of an open `IN` channel at any
duration $\Delta\tau \ge 0$ (including $\Delta\tau = 0$, where the finite budget is $0$),
`SUPPLIED_CLAMPED` fires via `diagnostic` if and only if the Adapter reports a negative `supply`
under an unbounded budget (clamping to $0$), or a `supply` outside $[0, \text{budget}]$ under a
finite budget (clamping into $[0, \text{budget}]$); non-finite IEEE-754 supplies at floating-point
boundaries are defined in the clamping table below and Tier 3. -/
@[ogmr_prop lifecycle_firewall 87 "SUPPLIED_CLAMPED Diagnostic Condition"]
theorem engine_diag_suppliedClamped_on_inStep {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (vr : VerifiedRun cg (W × List Diagnostic) Locus)
    (ch : InChState nM nCV Locus) (dTau : Rat)
    (hwr : vr.world = (w, []))
    (hchs : vr.run.inChannels = [ch]) (hopen : ch.closed = false) :
    let dt := clampNonneg dTau
    let budget : Bandwidth Rat :=
      if dt ≤ 0 then .finite 0
      else match clampBandwidth ch.bandwidth with
        | .infinite => .infinite
        | .finite b => .finite (b * dt)
    let rep := (adp.inChannelStep w
      { channelId := ch.channelId, measureId := ch.measureId
      , dTau := dt, budget := budget
      , inLocus := ch.inLocus, outLocus := ch.effOutLocus
      , sourceTag := vr.run.sourceTag }).2
    (vrStepInChannels (diagRecorderAdapter adp) vr dTau).world.2 =
      match budget with
      | .infinite =>
        if rep.supply < 0 then
          [{ code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := 0, sourceTag := vr.run.sourceTag }]
        else []
      | .finite cap =>
        if rep.supply < 0 ∨ rep.supply > cap then
          [{ code := .suppliedClamped, channelId := ch.channelId
           , reported := rep.supply, clamped := fclamp rep.supply 0 cap, sourceTag := vr.run.sourceTag }]
        else [] := by
  have hfind : vr.run.inChannels.find? (fun c => c.channelId = ch.channelId ∧ !c.closed) = some ch := by
    rw [hchs]; simp [hopen]
  have hdt_idem : clampNonneg (clampNonneg dTau) = clampNonneg dTau :=
    clampNonneg_of_nonneg (clampNonneg_nonneg dTau)
  have hvrStep : vrStepInChannels (diagRecorderAdapter adp) vr dTau =
      stepInChOne (diagRecorderAdapter adp) (clampNonneg dTau) vr ch.channelId := by
    unfold vrStepInChannels
    simp only [hchs, hopen, Bool.not_false, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
               List.foldl_cons, List.foldl_nil]
  rw [hvrStep, stepInChOne_world (diagRecorderAdapter adp) (clampNonneg dTau) vr ch.channelId ch hfind]
  rw [hdt_idem, hwr]
  dsimp only [diagRecorderAdapter]
  let dt := clampNonneg dTau
  let budget : Bandwidth Rat :=
    if dt ≤ 0 then .finite 0
    else match clampBandwidth ch.bandwidth with
      | .infinite => .infinite
      | .finite b => .finite (b * dt)
  let info : InChannelStepInfo nM Locus :=
    { channelId := ch.channelId, measureId := ch.measureId
    , dTau := dt, budget := budget
    , inLocus := ch.inLocus, outLocus := ch.effOutLocus
    , sourceTag := vr.run.sourceTag }
  have haux : ∀ (bud : Bandwidth Rat) (wRaw : W) (rep : InStepReply Locus),
      let w1 : W × List Diagnostic := match bud with
        | .infinite =>
          if rep.supply < 0 then
            (adp.onDiagnostic wRaw { code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := 0, sourceTag := vr.run.sourceTag },
             [] ++ [{ code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := 0, sourceTag := vr.run.sourceTag }])
          else (wRaw, [])
        | .finite cap =>
          let s := fclamp rep.supply 0 cap
          if decide (rep.supply < 0) || decide (rep.supply > cap) then
            (adp.onDiagnostic wRaw { code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := s, sourceTag := vr.run.sourceTag },
             [] ++ [{ code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := s, sourceTag := vr.run.sourceTag }])
          else (wRaw, [])
      let emitLoc :=
        let p := match rep.newOutLocus with | some ol => (ol, true) | none => (ch.outLocus, ch.hasCustomOutLocus)
        if p.2 then p.1 else ch.inLocus
      let w2 : W × List Diagnostic :=
        if rep.shouldClose then
          (adp.inChannelClose w1.1
            { channelId := ch.channelId, measureId := ch.measureId
            , reason := .byWorld
            , inLocus := ch.inLocus, outLocus := emitLoc, sourceTag := vr.run.sourceTag }, w1.2)
        else w1
      w2.2 =
        match bud with
        | .infinite =>
          if rep.supply < 0 then
            [{ code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := 0, sourceTag := vr.run.sourceTag }]
          else []
        | .finite cap =>
          if rep.supply < 0 ∨ rep.supply > cap then
            [{ code := .suppliedClamped, channelId := ch.channelId
             , reported := rep.supply, clamped := fclamp rep.supply 0 cap, sourceTag := vr.run.sourceTag }]
          else [] := by
    intro bud wRaw rep; dsimp only
    cases bud with
    | infinite =>
      by_cases hlt : rep.supply < 0 <;> cases rep.shouldClose <;> simp [hlt]
    | finite cap =>
      by_cases hor : rep.supply < 0 ∨ rep.supply > cap
      · have hb : (decide (rep.supply < 0) || decide (rep.supply > cap)) = true := by
          rcases hor with h1 | h1 <;> simp [h1]
        cases rep.shouldClose <;> simp [hor, hb]
      · have hb : (decide (rep.supply < 0) || decide (rep.supply > cap)) = false := by
          rcases not_or.mp hor with ⟨h1, h2⟩; simp [h1, h2]
        cases rep.shouldClose <;> simp [hor, hb]
  exact haux budget (adp.inChannelStep w info).1 (adp.inChannelStep w info).2

/-! ## 6. Aggregate Per-Tick Finite-Bandwidth Compliance Across Full `stepRunCore` -/

/-- Per-channel finite-bandwidth compliance within a tick of duration `dt ≥ 0`:
    per-tick accumulated discharge is non-negative, `availDt ≤ dt`, and for any finite clamped
    bandwidth `b`, accumulated discharge does not exceed `b * max(0, availDt)`. -/
def OutChBwCompliant {nM nC nCV : Nat} {Locus : Type}
    (dt : Rat) (c : OutChState nM nC nCV Locus) : Prop :=
  (0 : Rat) ≤ c.dischargedThisTick ∧
  c.availDt ≤ dt ∧
  ∀ b : Rat, clampBandwidth c.bandwidth = .finite b →
    c.dischargedThisTick ≤ b * clampNonneg c.availDt

/-- Run-level finite-bandwidth compliance: every output channel satisfies `OutChBwCompliant dt`. -/
def RunOutBwCompliant {nM nC nCV : Nat} {Locus : Type}
    (dt : Rat) (r : RunState nM nC nCV Locus) : Prop :=
  ∀ c ∈ r.outChannels, OutChBwCompliant dt c

private theorem clampNonneg_le_of_le {x y : Rat} (hxy : x ≤ y) (hy : (0 : Rat) ≤ y) :
    clampNonneg x ≤ y := by
  unfold clampNonneg fclampNonneg fmax
  split
  · exact hxy
  · exact hy

private theorem clampNonneg_mono {x y : Rat} (hxy : x ≤ y) :
    clampNonneg x ≤ clampNonneg y := by
  apply clampNonneg_le_of_le
  · exact Rat.le_trans hxy (le_fmax_right (α := Rat) 0 y)
  · exact clampNonneg_nonneg y

private theorem fmax_le_of_le {x y z : Rat} (hx : x ≤ z) (hy : y ≤ z) : fmax x y ≤ z := by
  unfold fmax; split
  · exact hy
  · exact hx

private theorem clampBandwidth_finite_nonneg {B : Bandwidth Rat} {b : Rat}
    (h : clampBandwidth B = .finite b) : (0 : Rat) ≤ b := by
  have hnn := clampBandwidth_nonneg B
  rw [h] at hnn
  exact hnn

private theorem outChBwCompliant_zero_discharge {nM nC nCV : Nat} {Locus : Type}
    (dt : Rat) (c : OutChState nM nC nCV Locus)
    (hd : c.dischargedThisTick = 0) (ha : c.availDt ≤ dt) :
    OutChBwCompliant dt c := by
  refine ⟨by rw [hd]; exact Rat.le_refl, ha, fun b hbw => ?_⟩
  rw [hd]
  exact Rat.mul_nonneg (clampBandwidth_finite_nonneg hbw) (clampNonneg_nonneg c.availDt)

private theorem vrResetTickFlags_outBwCompliant {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (vr : VerifiedRun cg W Locus) {dt : Rat} (hdt : (0 : Rat) ≤ dt) :
    RunOutBwCompliant dt (vrResetTickFlags vr dt).run := by
  intro c hc
  unfold vrResetTickFlags at hc; dsimp only at hc
  rw [List.mem_map] at hc
  rcases hc with ⟨c0, _, rfl⟩
  apply outChBwCompliant_zero_discharge dt _ rfl
  split
  · exact Rat.le_refl
  · exact hdt

private theorem refillOutCh_preserves_outBwCompliant {nM nC nCV : Nat} {W Locus : Type}
    [DecidableEq Locus] (adp : Adapter nM nC W Locus) (w w' : W)
    (t : Token nM nCV Locus) {dt : Rat} (hdt : (0 : Rat) ≤ dt)
    (cs cs' : List (OutChState nM nC nCV Locus)) (cid : ChannelId)
    (hcomp : ∀ c ∈ cs, OutChBwCompliant dt c)
    (href : refillOutCh adp w t dt cs = some (w', cs', cid)) :
    ∀ c ∈ cs', OutChBwCompliant dt c := by
  induction cs generalizing w' cs' cid with
  | nil => cases href
  | cons c cs ih =>
    unfold refillOutCh at href
    split at href
    · cases href
      have hc0 := hcomp c (List.Mem.head _)
      intro x hx
      cases hx with
      | head =>
        refine ⟨hc0.1, ?_, ?_⟩
        · exact fmax_le_of_le hc0.2.1 (clampNonneg_le_of_le (fmin_le_right (α := Rat) t.remDt dt) hdt)
        · intro b hbw
          have hle := hc0.2.2 b hbw
          have hmono : clampNonneg c.availDt ≤ clampNonneg (fmax c.availDt (clampNonneg (fmin t.remDt dt))) :=
            clampNonneg_mono (le_fmax_left (α := Rat) _ _)
          exact Rat.le_trans hle (Rat.mul_le_mul_of_nonneg_left hmono (clampBandwidth_finite_nonneg hbw))
      | tail _ hm => exact hcomp x (List.Mem.tail _ hm)
    · cases hr : refillOutCh adp w t dt cs with
      | none => rw [hr] at href; cases href
      | some p =>
        rw [hr] at href; cases href
        intro x hx
        cases hx with
        | head => exact hcomp c (List.Mem.head _)
        | tail _ hm => exact ih p.1 p.2.1 p.2.2 (fun y hy => hcomp y (List.Mem.tail _ hy)) hr x hm

private theorem vrFeedHeadToOutCh_preserves_outBwCompliant {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts)
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat)
    {dt : Rat} (hdt : (0 : Rat) ≤ dt) (hcomp : RunOutBwCompliant dt vr.run) :
    RunOutBwCompliant dt (vrFeedHeadToOutCh adp vr htok conceptId params topoB dt).run := by
  unfold vrFeedHeadToOutCh
  split
  · rename_i hnil; rcases htok with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · rename_i t ts h
    split
    · exact hcomp
    · change RunOutBwCompliant dt (vrFeedHeadToOutChWorldRun adp vr t ts conceptId params topoB dt).2
      unfold vrFeedHeadToOutChWorldRun; dsimp only
      cases href : refillOutCh adp vr.world t dt vr.run.outChannels with
      | some p =>
        rcases p with ⟨w1, chs', cid⟩
        exact refillOutCh_preserves_outBwCompliant adp vr.world w1 t hdt vr.run.outChannels chs' cid hcomp href
      | none =>
        dsimp only
        have hav : clampNonneg (fmin t.remDt dt) ≤ dt :=
          clampNonneg_le_of_le (fmin_le_right (α := Rat) t.remDt dt) hdt
        have hite : ∀ (b : Bool) (x y : W × RunState nM nC nCV Locus),
            RunOutBwCompliant dt x.2 → RunOutBwCompliant dt y.2 →
            RunOutBwCompliant dt (if b then x else y).2 := fun b _ _ hx hy => by cases b <;> assumption
        apply hite
        · intro c hc
          rw [List.mem_append, List.mem_singleton] at hc
          cases hc with
          | inl h1 => exact hcomp c h1
          | inr h2 => rw [h2]; exact outChBwCompliant_zero_discharge dt _ rfl hav
        · intro c hc
          rw [List.mem_append, List.mem_singleton] at hc
          cases hc with
          | inl h1 => exact hcomp c h1
          | inr h2 => rw [h2]; exact outChBwCompliant_zero_discharge dt _ rfl hav

private theorem vrConvertHeadAlong_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (route : List (ConvEdge nM Rat)) (dTau : Rat) :
    (vrConvertHeadAlong adp vr route dTau).run.outChannels = vr.run.outChannels := by
  induction route generalizing vr with
  | nil => rfl
  | cons e es ih =>
    unfold vrConvertHeadAlong
    split
    · rfl
    · rename_i t ts h
      split
      · rw [ih]
        unfold vrConvertHeadHop
        split
        · rename_i hnil; rw [h] at hnil; cases hnil
        · rfl
      · rfl

private theorem vrFireWhileReady_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (v : Fin nCV) (theta remDt : Rat)
    (cur : VerifiedRun cg W Locus) (fl : Nat) :
    (vrFireWhileReady adp v theta remDt cur fl).1.run.outChannels = cur.run.outChannels := by
  induction fl generalizing cur with
  | zero => rfl
  | succ fl ih =>
    unfold vrFireWhileReady; split
    · exact (ih _).trans rfl
    · rfl

private theorem vrLeakNode_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus)
    (v : Fin nCV) (decayAmt dTau : Rat) (isCont : Bool) :
    (vrLeakNode adp cur v decayAmt dTau isCont).run.outChannels = cur.run.outChannels := by
  unfold vrLeakNode; dsimp only; split <;> rfl

private theorem vrDecaySingleLifNode_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (v : Fin nCV) (th gm tau tickDt : Rat) :
    (vrDecaySingleLifNode adp cfg vr v th gm tau tickDt).run.outChannels = vr.run.outChannels := by
  unfold vrDecaySingleLifNode; dsimp only; split
  · rfl
  · split
    · exact vrLeakNode_outChannels ..
    · rfl

private theorem vrAccumulateHeadToNode_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (dm : DecayModel)
    (vr : VerifiedRun cg W Locus) (gm : Rat) (ht) :
    (vrAccumulateHeadToNode adp dm vr gm ht).run.outChannels = vr.run.outChannels := by
  unfold vrAccumulateHeadToNode; split
  · rename_i hnil; rcases ht with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
  · rfl

private theorem vrPromoteByPred_outChannels {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (pred : Token nM nCV Locus → Bool) (vr : VerifiedRun cg W Locus) :
    (vrPromoteByPred cg pred vr).run.outChannels = vr.run.outChannels := by
  unfold vrPromoteByPred; split <;> rfl

private theorem vrAccumulateLifWindow_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (dm : DecayModel)
    (head : Token nM nCV Locus) (vr : VerifiedRun cg W Locus) (gm : Rat) (ht) :
    (vrAccumulateLifWindow adp dm head vr gm ht).run.outChannels = vr.run.outChannels := by
  unfold vrAccumulateLifWindow; dsimp only; split
  · exact vrAccumulateHeadToNode_outChannels adp dm vr gm ht
  · split
    · exact (vrAccumulateHeadToNode_outChannels ..).trans
        ((vrPromoteByPred_outChannels cg _ _).trans (vrAccumulateHeadToNode_outChannels adp dm vr gm ht))
    · exact vrAccumulateHeadToNode_outChannels adp dm vr gm ht

private theorem vrSplitHeadToken_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (vr : VerifiedRun cg W Locus) (a1 t0 r2 : Rat) (ht) :
    (vrSplitHeadToken vr a1 t0 r2 ht).run.outChannels = vr.run.outChannels := by
  unfold vrSplitHeadToken; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · rfl

private theorem vrResolveLifExactStep_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vrC : VerifiedRun cg W Locus) (v : Fin nCV) (theta gamma tickDt : Rat)
    (tC : Token nM nCV Locus) (tsC : List (Token nM nCV Locus))
    (hC : vrC.run.pendingTokens = tC :: tsC)
    (hmC : tC.measureId = (cg.nodes tC.targetNode).measure) (fl' : Nat) :
    (vrResolveLifExactStep adp cfg vrC v theta gamma tickDt tC tsC hC hmC fl').1.run.outChannels =
      vrC.run.outChannels := by
  have hite : ∀ {α : Type} (P : α → Prop) (c : Prop) [Decidable c] (a b : α),
      P a → P b → P (if c then a else b) := fun _ c _ _ _ ha hb => by by_cases hc : c <;> simp [hc, ha, hb]
  unfold vrResolveLifExactStep; dsimp only
  apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.outChannels = vrC.run.outChannels)
  · exact vrFireWhileReady_outChannels ..
  · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.outChannels = vrC.run.outChannels)
    · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.outChannels = vrC.run.outChannels)
      · exact (vrFireWhileReady_outChannels ..).trans
          ((vrAccumulateHeadToNode_outChannels ..).trans
            ((vrDecaySingleLifNode_outChannels ..).trans
              ((vrSplitHeadToken_outChannels ..).trans (vrDecaySingleLifNode_outChannels ..))))
      · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.outChannels = vrC.run.outChannels)
        · exact (vrFireWhileReady_outChannels ..).trans
            ((vrAccumulateLifWindow_outChannels ..).trans
              ((vrDecaySingleLifNode_outChannels ..).trans
                ((vrSplitHeadToken_outChannels ..).trans (vrDecaySingleLifNode_outChannels ..))))
        · exact (vrFireWhileReady_outChannels ..).trans
            ((vrAccumulateLifWindow_outChannels ..).trans
              ((vrDecaySingleLifNode_outChannels ..).trans (vrDecaySingleLifNode_outChannels ..)))
    · exact (vrFireWhileReady_outChannels ..).trans
        ((vrAccumulateHeadToNode_outChannels ..).trans (vrDecaySingleLifNode_outChannels ..))

private theorem vrPromoteCascadeReady_outChannels {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (cfg : RunConfig) (defOpt : Option (List Nat)) (tdt : Rat)
    (cur : VerifiedRun cg W Locus) :
    (vrPromoteCascadeReady cg cfg defOpt tdt cur).run.outChannels = cur.run.outChannels := by
  have h1 : ∀ vr1 : VerifiedRun cg W Locus,
      (vrPromoteEarliestLifEvent cg cfg defOpt tdt vr1).run.outChannels = vr1.run.outChannels := by
    intro vr1; unfold vrPromoteEarliestLifEvent
    split
    · split
      · rfl
      · split
        · split
          · rfl
          · dsimp only; split
            · rfl
            · exact vrPromoteByPred_outChannels cg _ vr1
        · rfl
    · rfl
  have h2 : ∀ vr1 : VerifiedRun cg W Locus,
      (vrPromoteEarliestLifWindow cg cfg defOpt tdt vr1).run.outChannels = vr1.run.outChannels := by
    intro vr1; unfold vrPromoteEarliestLifWindow
    split
    · split
      · rfl
      · dsimp only; split
        · split
          · rfl
          · exact vrPromoteByPred_outChannels cg _ vr1
        · rfl
    · rfl
  have h3 : ∀ vr1 : VerifiedRun cg W Locus,
      (match cfg.stepMode with
       | .exactSubstep =>
         vrPromoteByPred cg (fun tok =>
           !isCascadeTokenDeferred cg cfg defOpt tdt vr1.run tok &&
           !hasStrictUpstreamPendingTok cg vr1.run tok) vr1
       | .fixed => vr1).run.outChannels = vr1.run.outChannels := by
    intro vr1; cases cfg.stepMode with
    | fixed => rfl
    | exactSubstep => exact vrPromoteByPred_outChannels cg _ vr1
  unfold vrPromoteCascadeReady vrAlignLifInputs; dsimp only
  refine ((h2 _).trans ((h1 _).trans (h3 _))).trans ?_
  split
  · exact (vrPromoteByPred_outChannels cg _ _).trans (vrPromoteByPred_outChannels cg _ cur)
  · exact vrPromoteByPred_outChannels cg _ cur

private theorem vrRouteHeadInternal_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (dTau qEps : Rat) (htok) :
    (vrRouteHeadInternal adp vr dTau qEps htok).run.outChannels = vr.run.outChannels := by
  unfold vrRouteHeadInternal; split
  · rename_i hnil; rcases htok with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · dsimp only; split <;> rfl

private theorem vrResolveCascade_preserves_outBwCompliant {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    {dt : Rat} (hdt : (0 : Rat) ≤ dt) (defOpt : Option (List Nat)) :
    ∀ (fuel : Nat) (vr : VerifiedRun cg W Locus),
      RunOutBwCompliant dt vr.run →
      RunOutBwCompliant dt (vrResolveCascade clex adp cfg vr dt fuel defOpt).1.run := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    intro vr hcomp
    cases n with
    | zero => unfold vrResolveCascade; exact hcomp
    | succ fl' =>
      unfold vrResolveCascade
      have hP0 : RunOutBwCompliant dt (vrPromoteCascadeReady cg cfg defOpt dt vr).run := by
        unfold RunOutBwCompliant; rw [vrPromoteCascadeReady_outChannels]; exact hcomp
      let Q : Sum (VerifiedRun cg W Locus) (VerifiedRun cg W Locus × Nat) → Prop :=
        fun x => match x with | .inl d => RunOutBwCompliant dt d.run | .inr (nxt, _) => RunOutBwCompliant dt nxt.run
      have hstep : Q (vrResolveCascadeStep clex adp cfg vr dt fl' defOpt) := by
        unfold vrResolveCascadeStep; split
        · unfold vrResolvePendingStep; dsimp only; split
          · exact hP0
          · rename_i t ts htok; split
            · exact hP0
            · split
              · cases clex.routes t.measureId (cg.nodes t.targetNode).measure with
                | none => exact hP0
                | some route =>
                  dsimp only [Q]; unfold RunOutBwCompliant
                  rw [vrConvertHeadAlong_outChannels]; exact hP0
              · split
                · dsimp only [Q]; unfold RunOutBwCompliant
                  rw [vrRouteHeadInternal_outChannels]; exact hP0
                · split
                  · dsimp only [Q]; unfold RunOutBwCompliant
                    rw [vrFireWhileReady_outChannels, vrAccumulateHeadToNode_outChannels]
                    exact hP0
                  · dsimp only [Q]; unfold RunOutBwCompliant
                    rw [vrResolveLifExactStep_outChannels]; exact hP0
                · split
                  · exact hP0
                  · split
                    · exact hP0
                    · exact vrFeedHeadToOutCh_preserves_outBwCompliant adp _ _ _ _ _ hdt hP0
        · split
          · split
            · exact hcomp
            · exact hcomp
          · exact hcomp
      cases hres : vrResolveCascadeStep clex adp cfg vr dt fl' defOpt with
      | inl vrDone => rw [hres] at hstep; exact hstep
      | inr p =>
        rw [hres] at hstep; dsimp only [Q] at hstep ⊢
        exact ih (min p.2 fl') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) p.1 hstep

private theorem splitActiveOutCh_eq_find? {nM nC nCV : Nat} {Locus : Type}
    (cid : ChannelId) (cs pre suf : List (OutChState nM nC nCV Locus))
    (ch : OutChState nM nC nCV Locus)
    (hsp : splitActiveOutCh cid cs = some (pre, ch, suf)) :
    cs.find? (fun c => decide (c.channelId = cid) && !c.closed) = some ch := by
  induction cs generalizing pre suf ch with
  | nil => cases hsp
  | cons c cs ih =>
    unfold splitActiveOutCh at hsp
    by_cases hcond : c.channelId = cid ∧ !c.closed
    · simp only [hcond] at hsp
      cases hsp
      have hb : (decide (c.channelId = cid) && !c.closed) = true := by simp [hcond]
      simp [hb]
    · simp only [hcond, ↓reduceIte] at hsp
      have hb : (decide (c.channelId = cid) && !c.closed) = false := by
        cases h1 : decide (c.channelId = cid) <;> cases h2 : !c.closed <;> simp_all
      cases hs : splitActiveOutCh cid cs with
      | none => rw [hs] at hsp; cases hsp
      | some p =>
        rw [hs] at hsp
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsp
        rcases hsp with ⟨_, rfl, _⟩
        simp only [List.find?_cons, hb]
        exact ih p.1 p.2.2 p.2.1 hs

private theorem vrSettleOutChAt_selfAvail_preserves_outBwCompliant {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (cid : ChannelId)
    {dt : Rat} (hcomp : RunOutBwCompliant dt vr.run) :
    let avail := match vr.run.outChannels.find? (fun c => decide (c.channelId = cid) && !c.closed) with
      | some ch => ch.availDt
      | none => 0
    RunOutBwCompliant dt (vrSettleOutChAt adp vr cid avail).run := by
  dsimp only
  unfold vrSettleOutChAt
  split
  · exact hcomp
  · rename_i pre ch suf hsp
    have hfind := splitActiveOutCh_eq_find? cid vr.run.outChannels pre suf ch hsp
    have hcs_eq := splitActiveOutCh_eq cid vr.run.outChannels pre suf ch hsp
    have hch_mem : ch ∈ vr.run.outChannels := by
      rw [hcs_eq, List.mem_append]; exact Or.inr (List.Mem.head _)
    have hQ0 : (0 : Rat) ≤ ch.q := vr.inv.2.1.2.2.1 ch hch_mem
    have hc_comp := hcomp ch hch_mem
    dsimp only
    rw [hfind]
    dsimp only
    unfold vrSettleOutChWorldRun; dsimp only [letIn]
    let p := mkSettleOutPre cg ch ch.availDt
    let outCall := vrCallOutStep adp vr.world p.isPulse ch.channelId ch.measureId ch.conceptId
      ch.params p.dt p.budget ch.inLocus ch.effOutLocus vr.run.sourceTag
    let q := mkSettleOutPost ch p outCall.2
    have hp_bounds := sliceQtyRemaining_bounds (q := ch.q) (dTau := clampNonneg ch.availDt)
      (d := ch.dischargedThisTick) (clampBandwidth ch.bandwidth) hQ0
    have hdq'_eq : q.dq' = p.dq :=
      fclamp_eq_self (α := Rat) hp_bounds.1 hp_bounds.2.1
    intro c hc
    rw [List.mem_append, List.mem_cons] at hc
    rcases hc with hpre | (rfl | hsuf)
    · exact hcomp c (by rw [hcs_eq, List.mem_append]; exact Or.inl hpre)
    · refine ⟨r_add_nonneg hc_comp.1 (by change (0 : Rat) ≤ q.dq'; rw [hdq'_eq]; exact hp_bounds.1),
              hc_comp.2.1, fun b hbw => ?_⟩
      change ch.dischargedThisTick + q.dq' ≤ b * clampNonneg ch.availDt
      rw [hdq'_eq]
      have hcap := hp_bounds.2.2 b hbw
      have hdt_idem : clampNonneg (clampNonneg ch.availDt) = clampNonneg ch.availDt :=
        clampNonneg_of_nonneg (clampNonneg_nonneg ch.availDt)
      have hd_idem : clampNonneg ch.dischargedThisTick = ch.dischargedThisTick :=
        clampNonneg_of_nonneg hc_comp.1
      have hrem_nn : (0 : Rat) ≤ b * clampNonneg ch.availDt - ch.dischargedThisTick :=
        r_sub_nonneg (hc_comp.2.2 b hbw)
      rw [hdt_idem, hd_idem, clampNonneg_of_nonneg hrem_nn] at hcap
      have hsum := (Rat.add_le_add_left (c := ch.dischargedThisTick)).mpr hcap
      rwa [Rat.add_comm ch.dischargedThisTick (b * clampNonneg ch.availDt - ch.dischargedThisTick),
           r_sub_add_cancel] at hsum
    · exact hcomp c (by rw [hcs_eq, List.mem_append]; exact Or.inr (List.Mem.tail _ hsuf))

private theorem vrRunStage2Wave_preserves_outBwCompliant {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    {dt : Rat} (hdt : (0 : Rat) ≤ dt) :
    ∀ (wf : Nat) (vr : VerifiedRun cg W Locus) (se : List Nat) (fl : Nat),
      RunOutBwCompliant dt vr.run →
      RunOutBwCompliant dt (vrRunStage2Wave clex adp cfg vr dt se fl wf).1.run := by
  intro wf; induction wf with
  | zero => intro vr _ _ hcomp; exact hcomp
  | succ wf ih =>
    intro vr se fl hcomp
    unfold vrRunStage2Wave
    split
    · exact hcomp
    · cases pickNextStage2Item cg vr.run se dt with
      | none => exact hcomp
      | some choice =>
        cases choice with
        | intBuf eid =>
          dsimp only; split
          · exact hcomp
          · exact ih _ _ _ (vrResolveCascade_preserves_outBwCompliant clex adp cfg hdt (some (eid :: se)) fl _ hcomp)
        | outCh cid =>
          dsimp only
          have h1 := vrSettleOutChAt_selfAvail_preserves_outBwCompliant adp vr cid hcomp
          have h2 := vrResolveCascade_preserves_outBwCompliant clex adp cfg hdt (some se) (fl - 1) _ h1
          exact ih _ _ _ h2

private theorem vrStepInChannels_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dt : Rat) :
    (vrStepInChannels adp vr dt).run.outChannels = vr.run.outChannels := by
  unfold vrStepInChannels; dsimp only
  exact foldl_preserves (fun c => c.run.outChannels = vr.run.outChannels)
    (stepInChOne adp (clampNonneg dt))
    (fun c cid hc => by
      unfold stepInChOne; cases c.run.inChannels.find? _ with
      | none => exact hc
      | some ch =>
        dsimp only
        have hdite : ∀ (p : Prop) [Decidable p] (c2 : VerifiedRun cg W Locus)
            (sup : Rat) (loc : Locus) (ic : Bool) (rdt : Rat) (hfn : p → (0 : Rat) ≤ sup),
            (if h : p then vrInflow c2 ch.targetNode ch.measureId sup loc ic (.inCh ch.channelId) rdt (hfn h) else c2).run.outChannels =
              c2.run.outChannels := fun _ _ _ _ _ _ _ _ => by split <;> rfl
        rw [hdite]; exact hc) _ vr rfl

private theorem vrDecayAllNodes_outChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dt : Rat) (ou : Bool) :
    (vrDecayAllNodes adp cfg vr dt ou).run.outChannels = vr.run.outChannels := by
  unfold vrDecayAllNodes; split
  · rfl
  · exact foldl_preserves (fun c => c.run.outChannels = vr.run.outChannels)
      (decayVisit adp cfg dt ou)
      (fun c v hc => by
        unfold decayVisit; dsimp only
        generalize (if ou then clampNonneg (dt - c.run.nodeDecayedDt v) else dt) = effDt
        split
        · cases cg.nodes v with
          | lif _ _ _ =>
            dsimp only; split
            · exact (vrLeakNode_outChannels ..).trans hc
            · exact hc
          | _ => exact hc
        · cases cg.nodes v with
          | lif _ _ _ =>
            dsimp only; split
            · exact (vrLeakNode_outChannels ..).trans hc
            · exact hc
          | _ => exact hc) _ vr rfl

private theorem vrCloseDrainedChannels_preserves_outBwCompliant {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) {dt : Rat} (hitLimit : Bool)
    (hcomp : RunOutBwCompliant dt vr.run) :
    RunOutBwCompliant dt (vrCloseDrainedChannels adp vr dt hitLimit).run := by
  unfold vrCloseDrainedChannels; dsimp only
  exact foldl_snoc_forall (OutChBwCompliant dt) (OutChBwCompliant dt)
    (closeDrainedOutStep adp vr.run.sourceTag _ _ _)
    (fun acc c hc => by
      dsimp only [closeDrainedOutStep]; split
      · exact ⟨_, { c with closed := true }, rfl, hc⟩
      · exact ⟨_, c, rfl, hc⟩)
    vr.run.outChannels vr.world [] (fun _ h => by cases h) hcomp

private theorem vrCheckTerminationAndFlush_outChannels {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) :
    (vrCheckTerminationAndFlush adp vr).run.outChannels = vr.run.outChannels := by
  unfold vrCheckTerminationAndFlush; dsimp only; split
  · rfl
  · exact foldl_preserves (fun c => c.run.outChannels = vr.run.outChannels)
      (fun cur v => if cur.run.nodeAcc v > 0 then vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false else cur)
      (fun cur v hc => by
        split
        · exact (vrLeakNode_outChannels ..).trans hc
        · exact hc) (List.finRange nCV) vr rfl

private theorem stepRunStage2_preserves_outBwCompliant {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (st : VerifiedRun cg W Locus × Nat) {dt : Rat} (hdt : (0 : Rat) ≤ dt)
    (hcomp : RunOutBwCompliant dt st.1.run) :
    RunOutBwCompliant dt (stepRunStage2 clex adp cfg st dt).1.run := by
  unfold stepRunStage2
  dsimp only
  let waveBound := st.1.run.intBufs.length + cg.edges.length + st.2 + 16
  have hw := vrRunStage2Wave_preserves_outBwCompliant clex adp cfg hdt waveBound st.1 [] st.2 hcomp
  have hcas := vrResolveCascade_preserves_outBwCompliant clex adp cfg hdt none
    (vrRunStage2Wave clex adp cfg st.1 dt [] st.2 waveBound).2.1
    (vrRunStage2Wave clex adp cfg st.1 dt [] st.2 waveBound).1 hw
  have hdec : RunOutBwCompliant dt
      ((match cfg.stepMode with
        | .fixed => (vrResolveCascade clex adp cfg (vrRunStage2Wave clex adp cfg st.1 dt [] st.2 waveBound).1 dt (vrRunStage2Wave clex adp cfg st.1 dt [] st.2 waveBound).2.1 none).1
        | .exactSubstep => vrDecayAllNodes adp cfg (vrResolveCascade clex adp cfg (vrRunStage2Wave clex adp cfg st.1 dt [] st.2 waveBound).1 dt (vrRunStage2Wave clex adp cfg st.1 dt [] st.2 waveBound).2.1 none).1 dt true)).run := by
    cases cfg.stepMode with
    | fixed => exact hcas
    | exactSubstep => unfold RunOutBwCompliant; rw [vrDecayAllNodes_outChannels]; exact hcas
  have hdiag : ∀ (vr' : VerifiedRun cg W Locus) (se : List Nat) (ff : Nat),
      RunOutBwCompliant dt vr'.run →
      RunOutBwCompliant dt (vrEmitMaxActDiag adp cfg se dt ff vr').1.run := by
    intro vr' se ff h; unfold vrEmitMaxActDiag; split <;> exact h
  exact hdiag (vrFlushPersistentUnhandled adp _) _ _ hdec

/-- Across a full tick of duration $\Delta\tau \ge 0$ on an active Execution (including arbitrary
Stage 2 contractive revisits and refills), every `OUT(concept)` channel with finite effective
bandwidth $B_{\text{eff}} < +\infty$, available window $t_{\text{avail}} \in [0, \Delta\tau]$, and
cumulative per-tick discharge $D$ satisfies
$0 \le D \le B_{\text{eff}} \cdot t_{\text{avail}} \le B_{\text{eff}} \cdot \Delta\tau$. A
finite-bandwidth channel whose current available-window capacity is exhausted ($D > 0$ and
$D \ge B_{\text{eff}} \cdot t_{\text{avail}}$) is skipped by Stage 2 with zero additional debit
while that window remains exhausted (keeping excess buffered), whereas a subsequent arrival with
larger remaining time can extend $t_{\text{avail}}$ on a drained channel (preserving the separate
single-step rule for channels held with positive buffer after settlement). -/
@[ogmr_prop lifecycle_tick 40 "Aggregate Per-Tick Finite-Bandwidth Compliance"]
theorem engine_stepRunCore_finite_bandwidth_compliance {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat)
    (hact : vr.run.status = .active) :
    let res := stepRunCore clex cg adp cfg vr dTau
    (∀ c ∈ res.run.outChannels,
      (0 : Rat) ≤ c.dischargedThisTick ∧
      c.availDt ≤ clampNonneg dTau ∧
      ∀ b : Rat, clampBandwidth c.bandwidth = .finite b →
        c.dischargedThisTick ≤ b * clampNonneg c.availDt ∧
        c.dischargedThisTick ≤ b * clampNonneg dTau) ∧
    (∀ (c : OutChState nM nC nCV Locus) (b : Rat),
      clampBandwidth c.bandwidth = .finite b →
      (0 : Rat) < c.dischargedThisTick →
      b * clampNonneg c.availDt ≤ c.dischargedThisTick →
      outChReadyForStage2 c = false ∧
      ((0 : Rat) ≤ c.q →
        sliceQtyRemaining c.q c.availDt (clampBandwidth c.bandwidth) c.dischargedThisTick = 0)) := by
  refine ⟨?_, ?_⟩
  · have hdt : (0 : Rat) ≤ clampNonneg dTau := clampNonneg_nonneg dTau
    have hne : ¬ (vr.run.status ≠ .active) := fun h => h hact
    have hStage0 : RunOutBwCompliant (clampNonneg dTau) (stepRunStage0 clex adp cfg vr (clampNonneg dTau)).1.run :=
      vrResolveCascade_preserves_outBwCompliant clex adp cfg hdt
        (if cfg.stepMode == .exactSubstep then some [] else none) cfg.maxActivationsPerStep _
        (vrResetTickFlags_outBwCompliant (vrEnsureInEntriesOpened adp vr) hdt)
    have hStage1 : RunOutBwCompliant (clampNonneg dTau)
        (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).1.run := by
      unfold stepRunStage1; dsimp only
      have hin : RunOutBwCompliant (clampNonneg dTau)
          (vrStepInChannels adp (stepRunStage0 clex adp cfg vr (clampNonneg dTau)).1 (clampNonneg dTau)).run := by
        unfold RunOutBwCompliant; rw [vrStepInChannels_outChannels]; exact hStage0
      cases cfg.stepMode with
      | fixed =>
        have hdec : RunOutBwCompliant (clampNonneg dTau)
            (vrDecayAllNodes adp cfg (vrStepInChannels adp (stepRunStage0 clex adp cfg vr (clampNonneg dTau)).1 (clampNonneg dTau)) (clampNonneg dTau) false).run := by
          unfold RunOutBwCompliant; rw [vrDecayAllNodes_outChannels]; exact hin
        exact vrResolveCascade_preserves_outBwCompliant clex adp cfg hdt none _ _ hdec
      | exactSubstep =>
        exact vrResolveCascade_preserves_outBwCompliant clex adp cfg hdt (some []) _ _ hin
    have hStage2 : RunOutBwCompliant (clampNonneg dTau)
        (stepRunStage2 clex adp cfg (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau)).1.run :=
      stepRunStage2_preserves_outBwCompliant clex adp cfg _ hdt hStage1
    have hFull : RunOutBwCompliant (clampNonneg dTau) (stepRunCore clex cg adp cfg vr dTau).run := by
      unfold stepRunCore; simp only [hne, ↓reduceIte, letIn]
      unfold RunOutBwCompliant
      rw [vrCheckTerminationAndFlush_outChannels]
      exact vrCloseDrainedChannels_preserves_outBwCompliant adp _ _ hStage2
    intro c hc
    have hcc := hFull c hc
    refine ⟨hcc.1, hcc.2.1, fun b hbw => ?_⟩
    have hleAv := hcc.2.2 b hbw
    have havDt : clampNonneg c.availDt ≤ clampNonneg dTau := clampNonneg_le_of_le hcc.2.1 hdt
    exact ⟨hleAv, Rat.le_trans hleAv (Rat.mul_le_mul_of_nonneg_left havDt (clampBandwidth_finite_nonneg hbw))⟩
  · intro c b hbw hpos hsat
    refine ⟨?_, ?_⟩
    · unfold outChReadyForStage2
      rw [hbw]
      have hne0 : decide (c.dischargedThisTick = 0) = false :=
        decide_eq_false (Rat.ne_of_gt hpos)
      have hnotgt : decide (b * clampNonneg c.availDt > c.dischargedThisTick) = false :=
        decide_eq_false (Rat.not_lt.mpr hsat)
      simp [hne0, hnotgt]
    · intro hq0
      rw [hbw]; unfold sliceQtyRemaining; dsimp only
      rw [clampNonneg_of_nonneg (Rat.le_of_lt hpos)]
      have hnonpos : b * clampNonneg c.availDt - c.dischargedThisTick ≤ 0 := by
        have h1 := add_le_add_right (α := Rat) (-c.dischargedThisTick) hsat
        change b * clampNonneg c.availDt + -c.dischargedThisTick ≤ c.dischargedThisTick + -c.dischargedThisTick at h1
        rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
        exact h1
      rw [clampNonneg_of_nonpos hnonpos]
      exact fmin_eq_right (α := Rat) hq0

end OGMR
