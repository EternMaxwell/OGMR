import OGMR.Runtime.Engine.Step
import OGMR.Spec.Attr

/-!
  # OGMR.Engine.Theorems — Universal Safety, Conservation & Lifecycle Theorems

  Machine-checked universal theorems over the Pure-Callback Core runtime engine:
  invariant preservation, Padé `[0/3]` monotonicity and positive-real damping, `normalizeMatches`
  exactness, exact zero-held conservation upon normal termination, terminal-state
  status rejection, zero-callback creation, unrefusable `OUT(NONE)` firewall,
  immediate close on open, and immediate closure of zero-bandwidth `IN` channels.
-/

namespace OGMR
open scoped FieldOps

/-! ## Core Invariant Preservation Projections -/

theorem engine_createRun_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type} (w0 : W) (initLocus : Locus) (sourceTag runId : Nat) :
    RunInv (lowerGraph clex g) (createRun clex g w0 initLocus sourceTag runId).run :=
  (createRun clex g w0 initLocus sourceTag runId).inv

theorem engine_wakeChannel_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type}
    (vr : VerifiedRun (lowerGraph clex g) W Locus) (ch : ChannelHandle) :
    RunInv (lowerGraph clex g) (wakeChannel clex g vr ch).run :=
  (wakeChannel clex g vr ch).inv

/-- Every `stepRun` tick inductively preserves the unified runtime invariant `RunInv`:
exact per-measure open-system conservation against derived physical `held`, universal non-negativity
(including `UnhandledNonneg`), `ClosedOutZeroQ`, and 1-based collision-free `ChannelIdInv`. -/
@[ogmr_prop lifecycle_ledger 10 "Inductive RunInv Preservation Across Steps"]
theorem engine_stepRun_preserves_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus)
    (cfg : RunConfig) (vr : VerifiedRun (lowerGraph clex g) W Locus) (dTau : Rat) :
    RunInv (lowerGraph clex g) (stepRun clex g adp cfg vr dTau).run :=
  (stepRun clex g adp cfg vr dTau).inv

theorem engine_runSteps_preserves_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus)
    (cfg : RunConfig) (vr : VerifiedRun (lowerGraph clex g) W Locus)
    (schedule : List ((W → W) × List ChannelHandle × Rat)) :
    RunInv (lowerGraph clex g) (runSteps clex g adp cfg vr schedule).run :=
  (runSteps clex g adp cfg vr schedule).inv

theorem engine_cancelRun_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) :
    RunInv (lowerGraph clex g) (cancelRun clex g adp vr).run :=
  (cancelRun clex g adp vr).inv

theorem engine_createRunCore_channelIdInv {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (w0 : W) (initLocus : Locus) (tag : Nat := 0) (runId : Nat := 1) :
    ChannelIdInv (createRunCore cg w0 initLocus tag runId).run :=
  (createRunCore cg w0 initLocus tag runId).inv.2.2.2

theorem engine_lifecycle_preserves_channelIdInv {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat) (ch : ChannelHandle) :
    ChannelIdInv (wakeChannelCore vr ch).run ∧
    ChannelIdInv (stepRunCore clex cg adp cfg vr dTau).run ∧
    ChannelIdInv (cancelRunCore cg adp vr).run :=
  ⟨(wakeChannelCore vr ch).inv.2.2.2,
   (stepRunCore clex cg adp cfg vr dTau).inv.2.2.2,
   (cancelRunCore cg adp vr).inv.2.2.2⟩

/-! ## Cancellation & Termination Boundary Closure -/

/-- Explicitly cancelling an active Run transitions it immediately to `CANCELLED` and closes
every open `IN`, `OUT(concept)`, and `OUT(NONE)` channel (`AllBoundaryClosed`). -/
theorem engine_cancelRun_all_closed {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) (hact : vr.run.status = .active) :
    (cancelRunCore cg adp vr).run.status = .cancelled ∧
    AllBoundaryClosed (cancelRunCore cg adp vr).run := by
  have hne : ¬ (vr.run.status ≠ .active) := fun h => h hact
  unfold cancelRunCore
  simp only [hne, ↓reduceIte]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · have hfold : ∀ (cs : List (InChState nM nCV Locus)) (wInit : W) (accInit : List (InChState nM nCV Locus)),
        (∀ x ∈ accInit, x.closed = true) →
        ∀ x ∈ (cs.foldl (fun (acc : W × List (InChState nM nCV Locus)) c =>
          if !c.closed then
            let w' := adp.closeChannel acc.1
              { channel := mkCh vr.run.contextId vr.run.runId c.channelId, direction := .inp, measureId := c.measureId
              , conceptId := none, reason := .cancelled, params := [], locus := c.locus
              , sourceTag := vr.run.sourceTag }
            (w', acc.2 ++ [{ c with closed := true, woken := false }])
          else (acc.1, acc.2 ++ [c])) (wInit, accInit)).2, x.closed = true := by
      intro cs
      induction cs with
      | nil => intro _ _ hacc; exact hacc
      | cons c cs ih =>
        intro wInit accInit hacc
        simp only [List.foldl_cons]
        cases hc : c.closed
        · simp only [Bool.not_false, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]; exact hc
    exact hfold vr.run.inChannels vr.world [] (fun _ h => by cases h)
  · have hfold : ∀ (cs : List (OutChState nM nC nCV Locus)) (wInit : W) (accInit : List (OutChState nM nC nCV Locus)),
        (∀ x ∈ accInit, x.closed = true) →
        ∀ x ∈ (cs.foldl (fun (acc : W × List (OutChState nM nC nCV Locus)) c =>
          if !c.closed then
            let w' := adp.closeChannel acc.1
              { channel := mkCh vr.run.contextId vr.run.runId c.channelId, direction := .out, measureId := c.measureId
              , conceptId := some c.conceptId, reason := .cancelled, params := c.params
              , locus := c.locus, sourceTag := vr.run.sourceTag }
            (w', acc.2 ++ [{ c with closed := true, woken := false }])
          else (acc.1, acc.2 ++ [c])) (wInit, accInit)).2, x.closed = true := by
      intro cs
      induction cs with
      | nil => intro _ _ hacc; exact hacc
      | cons c cs ih =>
        intro wInit accInit hacc
        simp only [List.foldl_cons]
        cases hc : c.closed
        · simp only [Bool.not_false, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]; exact hc
    exact hfold vr.run.outChannels _ [] (fun _ h => by cases h)
  · have hfold : ∀ (cs : List (UnhandledChState nM Locus)) (wInit : W) (accInit : List (UnhandledChState nM Locus)),
        (∀ x ∈ accInit, x.closed = true) →
        ∀ x ∈ (cs.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
          if !u.closed then
            let w' := adp.closeChannel acc.1
              { channel := mkCh vr.run.contextId vr.run.runId u.channelId, direction := .out, measureId := u.measureId
              , conceptId := none, reason := .cancelled, params := [], locus := u.locus
              , sourceTag := vr.run.sourceTag }
            (w', acc.2 ++ [{ u with closed := true }])
          else (acc.1, acc.2 ++ [u])) (wInit, accInit)).2, x.closed = true := by
      intro cs
      induction cs with
      | nil => intro _ _ hacc; exact hacc
      | cons u cs ih =>
        intro wInit accInit hacc
        simp only [List.foldl_cons]
        cases hu : u.closed
        · simp only [Bool.not_false, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]; exact hu
    exact hfold vr.run.unhandledChs _ [] (fun _ h => by cases h)

theorem engine_finished_all_closed {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (hwas : vr.run.status = .active)
    (hfin : (vrCheckTerminationAndFlush adp vr).run.status = .finished) :
    AllBoundaryClosed (vrCheckTerminationAndFlush adp vr).run := by
  unfold vrCheckTerminationAndFlush at hfin ⊢
  dsimp only at hfin ⊢
  split at hfin
  · rw [hwas] at hfin; cases hfin
  · rename_i hcond
    have hnoIn : vr.run.inChannels.any (fun c => !c.closed) = false := by
      cases h1 : vr.run.inChannels.any (fun c => !c.closed)
      · rfl
      · simp [h1] at hcond
    have hnoOut : vr.run.outChannels.any (fun c => !c.closed) = false := by
      cases h2 : vr.run.outChannels.any (fun c => !c.closed)
      · rfl
      · simp [h2] at hcond
    have hnoUnh : vr.run.unhandledChs.any (fun c => !c.closed) = false := by
      cases h3 : vr.run.unhandledChs.any (fun c => !c.closed)
      · rfl
      · simp [h3] at hcond
    have hleak_chs : ∀ (l : List (Fin nCV)) (cur : VerifiedRun cg W Locus),
        let r' := (l.foldl (fun acc v => if acc.run.nodeAcc v > 0 then vrLeakNode adp acc v (acc.run.nodeAcc v) 0 false else acc) cur).run
        r'.inChannels = cur.run.inChannels ∧ r'.outChannels = cur.run.outChannels ∧ r'.unhandledChs = cur.run.unhandledChs := by
      intro l
      induction l with
      | nil => intro cur; exact ⟨rfl, rfl, rfl⟩
      | cons v vs ih =>
        intro cur
        simp only [List.foldl_cons]
        have hstep : ∀ (cur0 : VerifiedRun cg W Locus),
            (if cur0.run.nodeAcc v > 0 then vrLeakNode adp cur0 v (cur0.run.nodeAcc v) 0 false else cur0).run.inChannels = cur0.run.inChannels ∧
            (if cur0.run.nodeAcc v > 0 then vrLeakNode adp cur0 v (cur0.run.nodeAcc v) 0 false else cur0).run.outChannels = cur0.run.outChannels ∧
            (if cur0.run.nodeAcc v > 0 then vrLeakNode adp cur0 v (cur0.run.nodeAcc v) 0 false else cur0).run.unhandledChs = cur0.run.unhandledChs := by
          intro cur0
          by_cases hgt : cur0.run.nodeAcc v > 0
          · simp only [hgt, ↓reduceIte, vrLeakNode]
            by_cases hd : fclamp (cur0.run.nodeAcc v) 0 (cur0.run.nodeAcc v) ≤ 0
            · simp [hd]
            · simp [hd, emitUnhandled]
          · simp [hgt]
        have h1 := ih (if cur.run.nodeAcc v > 0 then vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false else cur)
        have h2 := hstep cur
        exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
    have hch := hleak_chs (List.finRange nCV) vr
    split
    · rename_i hbad; exact False.elim (hcond hbad)
    · unfold AllBoundaryClosed
      dsimp only
      rw [hch.1, hch.2.1, hch.2.2]
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        have hmem := List.any_eq_false.mp hnoIn c hc
        cases hccl : c.closed
        · simp [hccl] at hmem
        · rfl
      · intro c hc
        have hmem := List.any_eq_false.mp hnoOut c hc
        cases hccl : c.closed
        · simp [hccl] at hmem
        · rfl
      · intro c hc
        have hmem := List.any_eq_false.mp hnoUnh c hc
        cases hccl : c.closed
        · simp [hccl] at hmem
        · rfl

/-! ## Padé `[0/3]` Positivity, positive-real damping & Monotonicity (Instantiated from `OGMR.Theory.Bridge`) -/

private theorem pade03Alpha_eq_field {x : Rat} (hx : (0 : Rat) < x) :
    pade03Alpha x = OGMR.Theory.pade03AlphaField x := by
  unfold pade03Alpha; simp only [Rat.not_le.mpr hx, ↓reduceIte]

private theorem pade03Den_eq_one_add_mul_P (x : Rat) :
    pade03Den x = 1 + x * pade03PolyP x := by
  rw [pade03Den_rat, pade03PolyP_rat]
  have h2 : x * (x / 2) = (x * x) / 2 := by rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc]
  have h6 : x * ((x * x) / 6) = (x * x * x) / 6 := by
    rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc, ← Rat.mul_assoc]
  rw [Rat.mul_add, Rat.mul_add, Rat.mul_one, h2, h6, ← Rat.add_assoc, ← Rat.add_assoc]

theorem pade03Beta_eq_polyP_div_den {x : Rat} (hx : (0 : Rat) < x) :
    pade03Beta x = pade03PolyP x / pade03Den x := by
  unfold pade03Beta; simp only [Rat.not_le.mpr hx, ↓reduceIte]; rfl

theorem pade03Beta_eq_one_sub_alpha_div_x {x : Rat} (hx : (0 : Rat) < x) :
    pade03Beta x = (1 - pade03Alpha x) / x := by
  have hp := (OGMR.Theory.pade03_pure_field_properties (α := Rat) x x).2.1 (rat_fpos_of_lt hx)
  rw [pade03Beta_eq_polyP_div_den hx, pade03Alpha_eq_field hx]
  exact hp.2.2

theorem pade03_positive_real_bound {x : Rat} (hx : (0 : Rat) < x) :
    pade03Alpha x < 1 / (1 + x) := by
  rw [pade03Alpha_eq_field hx]
  exact rat_lt_of_fpos ((OGMR.Theory.pade03_pure_field_properties (α := Rat) x x).2.1 (rat_fpos_of_lt hx)).2.1

theorem pade03Alpha_strictAnti {x y : Rat} (hx : (0 : Rat) < x) (hxy : x < y) :
    pade03Alpha y < pade03Alpha x := by
  have hy : (0 : Rat) < y := rat_lt_trans hx hxy
  rw [pade03Alpha_eq_field hx, pade03Alpha_eq_field hy]
  exact rat_lt_of_fpos ((OGMR.Theory.pade03_pure_field_properties (α := Rat) x y).2.2
    (Rat.le_of_lt hx) (rat_fpos_of_lt hxy))

theorem pade03_bounds {x : Rat} (hx : (0 : Rat) < x) :
    (0 : Rat) < pade03Alpha x ∧ pade03Alpha x < 1 ∧
    (0 : Rat) < pade03Beta x ∧ pade03Beta x < 1 := by
  have hfx := rat_fpos_of_lt hx
  have hp := OGMR.Theory.pade03_pure_field_properties (α := Rat) x x
  have h1 := hp.1 (Rat.le_of_lt hx)
  have ha_lt_one : pade03Alpha x < 1 := by
    have hlt1 : (1 : Rat) / (1 + x) < 1 := by
      have h1x : (1 : Rat) < 1 + x := by
        have h := (Rat.add_lt_add_left (c := 1)).mpr hx; rwa [Rat.add_zero] at h
      have h1x_pos : (0 : Rat) < 1 + x := rat_lt_trans (by decide +kernel) h1x
      have hmul := OGMR.mul_lt_mul_of_pos_right (α := Rat) (rat_fpos_of_lt h1x) (OGMR.inv_pos (α := Rat) (rat_fpos_of_lt h1x_pos))
      change (1 : Rat) * (1 + x)⁻¹ ≺ (1 + x) * (1 + x)⁻¹ at hmul
      rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt h1x_pos), ← Rat.div_def] at hmul
      exact rat_lt_of_fpos hmul
    exact rat_lt_trans (pade03_positive_real_bound hx) hlt1
  have hb_eq : pade03Beta x = OGMR.Theory.pade03BetaField x := by
    rw [pade03Beta_eq_polyP_div_den hx]; rfl
  have hb_lt_one : pade03Beta x < 1 := by
    rw [pade03Beta_eq_polyP_div_den hx]
    have hden_pos : (0 : Rat) < pade03Den x :=
      rat_lt_of_fpos (OGMR.expTaylor3_pos (α := Rat) (Rat.le_of_lt hx))
    have hdiff_eq : pade03Den x = pade03PolyP x + (x / 2 + (x * x) / 3 + (x * x * x) / 6) := by
      rw [pade03Den_rat, pade03PolyP_rat]
      have hhalf : x = x / 2 + x / 2 := by
        have h : ((1 : Rat) / 2 + (1 : Rat) / 2) * x = 1 * x := by congr 1; decide +kernel
        rw [Rat.one_mul, Rat.add_mul] at h
        have hd : ((1 : Rat) / 2) * x = x / 2 := by rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        rw [hd] at h; exact h.symm
      have hsq : (x * x) / 2 = (x * x) / 6 + (x * x) / 3 := by
        have h : ((1 : Rat) / 6 + (1 : Rat) / 3) * (x * x) = ((1 : Rat) / 2) * (x * x) := by congr 1; decide +kernel
        rw [Rat.add_mul] at h
        have hd : ∀ c : Rat, ((1 : Rat) / c) * (x * x) = (x * x) / c := fun c => by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        rw [hd, hd, hd] at h; exact h.symm
      have hrearr : ∀ (a b1 b2 c1 c2 d : Rat),
          a + (b1 + b2) + (c1 + c2) + d = (a + b1 + c1) + (b2 + c2 + d) := fun a b1 b2 c1 c2 d => by
        rw [← Rat.add_assoc a b1 b2, Rat.add_assoc (a + b1) b2 (c1 + c2),
            ← Rat.add_assoc b2 c1 c2, Rat.add_comm b2 c1, Rat.add_assoc c1 b2 c2,
            ← Rat.add_assoc (a + b1) c1 (b2 + c2), Rat.add_assoc (a + b1 + c1) (b2 + c2) d]
      calc 1 + x + (x * x) / 2 + (x * x * x) / 6
          = 1 + (x / 2 + x / 2) + ((x * x) / 6 + (x * x) / 3) + (x * x * x) / 6 := by
            rw [← hhalf, ← hsq]
        _ = (1 + x / 2 + (x * x) / 6) + (x / 2 + (x * x) / 3 + (x * x * x) / 6) := hrearr _ _ _ _ _ _
    have hrem_pos : (0 : Rat) < x / 2 + (x * x) / 3 + (x * x * x) / 6 := by
      have hx2 : (0 : Rat) ≺ x / 2 := OGMR.div_pos (α := Rat) hfx (rat_fpos_of_lt (by decide +kernel))
      have hx3 : (0 : Rat) ≺ (x * x) / 3 := OGMR.div_pos (α := Rat) (OGMR.mul_pos (α := Rat) hfx hfx) (rat_fpos_of_lt (by decide +kernel))
      have hx6 : (0 : Rat) ≺ (x * x * x) / 6 := OGMR.div_pos (α := Rat) (OGMR.mul_pos (α := Rat) (OGMR.mul_pos (α := Rat) hfx hfx) hfx) (rat_fpos_of_lt (by decide +kernel))
      exact rat_lt_of_fpos (OGMR.add_pos_of_pos_of_nonneg (α := Rat) (OGMR.add_pos_of_pos_of_nonneg (α := Rat) hx2 hx3.1) hx6.1)
    have hlt_den : pade03PolyP x < pade03Den x := by
      rw [hdiff_eq]
      have h := (Rat.add_lt_add_left (c := pade03PolyP x)).mpr hrem_pos
      rwa [Rat.add_zero] at h
    have hmul := OGMR.mul_lt_mul_of_pos_right (α := Rat) (rat_fpos_of_lt hlt_den) (OGMR.inv_pos (α := Rat) (rat_fpos_of_lt hden_pos))
    change pade03PolyP x * (pade03Den x)⁻¹ ≺ pade03Den x * (pade03Den x)⁻¹ at hmul
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hden_pos), ← Rat.div_def] at hmul
    exact rat_lt_of_fpos hmul
  exact ⟨by rw [pade03Alpha_eq_field hx]; exact rat_lt_of_fpos h1.1, ha_lt_one,
         by rw [hb_eq]; exact rat_lt_of_fpos h1.2.2.1, hb_lt_one⟩

private theorem rat_add_pos_of_pos_of_nonneg {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) ≤ b) : (0 : Rat) < a + b :=
  rat_lt_of_fpos (OGMR.add_pos_of_pos_of_nonneg (α := Rat) (rat_fpos_of_lt ha) hb)

private theorem rat_add_lt_add_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  have ha : a + c ≺ b + c := by
    have h := (Rat.add_lt_add_left (c := c)).mpr h1
    rw [Rat.add_comm c a, Rat.add_comm c b] at h
    exact rat_fpos_of_lt h
  have hb : b + c ≤ b + d := (Rat.add_le_add_left (c := b)).mpr h2
  exact rat_lt_of_fpos (OGMR.lt_of_lt_of_le (α := Rat) ha hb)

private theorem rat_div_lt_div_iff_pos {a b c d : Rat}
    (hb : (0 : Rat) < b) (hd : (0 : Rat) < d) (hcross : a * d < c * b) :
    a / b < c / d := by
  have hinv := OGMR.mul_pos (α := Rat) (OGMR.inv_pos (α := Rat) (rat_fpos_of_lt hb)) (OGMR.inv_pos (α := Rat) (rat_fpos_of_lt hd))
  have hmul := OGMR.mul_lt_mul_of_pos_right (α := Rat) (rat_fpos_of_lt hcross) hinv
  change (a * d) * (b⁻¹ * d⁻¹) ≺ (c * b) * (b⁻¹ * d⁻¹) at hmul
  have had : (a * d) * (b⁻¹ * d⁻¹) = a / b := by
    rw [Rat.mul_comm b⁻¹ d⁻¹, ← Rat.mul_assoc (a * d) d⁻¹ b⁻¹, Rat.mul_assoc a d d⁻¹,
        Rat.mul_inv_cancel d (Rat.ne_of_gt hd), Rat.mul_one, ← Rat.div_def]
  have hcb : (c * b) * (b⁻¹ * d⁻¹) = c / d := by
    rw [← Rat.mul_assoc (c * b) b⁻¹ d⁻¹, Rat.mul_assoc c b b⁻¹,
        Rat.mul_inv_cancel b (Rat.ne_of_gt hb), Rat.mul_one, ← Rat.div_def]
  rw [had, hcb] at hmul
  exact rat_lt_of_fpos hmul

private theorem pade03Den_pos {x : Rat} (hx : (0 : Rat) < x) : (0 : Rat) < pade03Den x :=
  rat_lt_of_fpos (OGMR.expTaylor3_pos (α := Rat) (Rat.le_of_lt hx))

theorem pade03Beta_strictAnti {x y : Rat} (hx : (0 : Rat) < x) (hxy : x < y) :
    pade03Beta y < pade03Beta x := by
  have hy : (0 : Rat) < y := rat_lt_trans hx hxy
  rw [pade03Beta_eq_polyP_div_den hy, pade03Beta_eq_polyP_div_den hx]
  have hdx0 : (0 : Rat) < pade03Den x := pade03Den_pos hx
  have hdy0 : (0 : Rat) < pade03Den y := pade03Den_pos hy
  apply rat_div_lt_div_iff_pos hdy0 hdx0
  rw [pade03Den_eq_one_add_mul_P x, pade03Den_eq_one_add_mul_P y]
  have hyx_pos : (0 : Rat) < y - x :=
    rat_lt_of_le_ne (r_sub_nonneg (Rat.le_of_lt hxy)) (fun h => Rat.ne_of_lt hxy (by
      have := congrArg (· + x) h
      rw [Rat.zero_add, r_sub_add_cancel] at this; exact this))
  have hPdiff : pade03PolyP y - pade03PolyP x = (y - x) * ((1 : Rat) / 2 + (y + x) / 6) := by
    rw [pade03PolyP_rat, pade03PolyP_rat]
    have hlin : (1 + y / 2) - (1 + x / 2) = (y - x) * ((1 : Rat) / 2) := by
      calc (1 + y / 2) - (1 + x / 2)
          = (y / 2 + 1) + (-1 + -(x / 2)) := by
              rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_comm 1 (y / 2)]
        _ = y / 2 + (1 + -1) + -(x / 2) := by
              rw [← Rat.add_assoc (y / 2 + 1) (-1) (-(x / 2)), Rat.add_assoc (y / 2) 1 (-1)]
        _ = y / 2 - x / 2 := by
              rw [Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
        _ = (y - x) * ((1 : Rat) / 2) := by
              rw [Rat.div_def y, Rat.div_def x, Rat.div_def 1, Rat.one_mul,
                  Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
    have hquad : (y * y) / 6 - (x * x) / 6 = (y - x) * ((y + x) / 6) := by
      have hdiff_sq : y * y - x * x = (y - x) * (y + x) := by
        symm
        calc (y - x) * (y + x)
            = (y * y + -(x * y)) + (y * x + -(x * x)) := by
                rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.add_mul, Rat.add_mul, Rat.neg_mul, Rat.neg_mul]
          _ = y * y + (-(y * x) + y * x) + -(x * x) := by
                rw [Rat.mul_comm x y, ← Rat.add_assoc (y * y + -(y * x)) (y * x) (-(x * x)),
                    Rat.add_assoc (y * y) (-(y * x)) (y * x)]
          _ = y * y - x * x := by
                rw [Rat.add_comm (-(y * x)) (y * x), Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
      rw [Rat.div_def (y * y), Rat.div_def (x * x), Rat.sub_eq_add_neg, ← Rat.neg_mul,
          ← Rat.add_mul, ← Rat.sub_eq_add_neg, hdiff_sq, Rat.div_def (y + x), Rat.mul_assoc]
    have hsplit : (1 + y / 2 + (y * y) / 6) - (1 + x / 2 + (x * x) / 6) =
        ((1 + y / 2) - (1 + x / 2)) + ((y * y) / 6 - (x * x) / 6) := by
      let A := 1 + y / 2; let B := (y * y) / 6; let C := 1 + x / 2; let D := (x * x) / 6
      change (A + B) - (C + D) = (A - C) + (B - D)
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc A B (-C + -D),
          ← Rat.add_assoc B (-C) (-D), Rat.add_comm B (-C), Rat.add_assoc (-C) B (-D),
          ← Rat.add_assoc A (-C) (B + -D), ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
    rw [hsplit, hlin, hquad, ← Rat.mul_add]
  have hPx_ge : 1 + x / 2 ≤ pade03PolyP x := by
    rw [pade03PolyP_rat]
    have hsq0 : (0 : Rat) ≤ (x * x) / 6 := Rat.le_of_lt (rat_div_pos (rat_mul_pos hx hx) (by decide +kernel))
    have h := (Rat.add_le_add_left (c := 1 + x / 2)).mpr hsq0
    rwa [Rat.add_zero] at h
  have hPy_ge : 1 + y / 2 ≤ pade03PolyP y := by
    rw [pade03PolyP_rat]
    have hsq0 : (0 : Rat) ≤ (y * y) / 6 := Rat.le_of_lt (rat_div_pos (rat_mul_pos hy hy) (by decide +kernel))
    have h := (Rat.add_le_add_left (c := 1 + y / 2)).mpr hsq0
    rwa [Rat.add_zero] at h
  have hProd_gt : (1 : Rat) / 2 + (y + x) / 6 < pade03PolyP x * pade03PolyP y := by
    have h1x_pos : (0 : Rat) ≤ 1 + x / 2 :=
      Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg (by decide +kernel) (Rat.le_of_lt (rat_div_pos hx (by decide +kernel))))
    have hPy_pos : (0 : Rat) ≤ pade03PolyP y := Rat.le_trans
      (Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg (by decide +kernel) (Rat.le_of_lt (rat_div_pos hy (by decide +kernel)))))
      hPy_ge
    have hm1 : (1 + x / 2) * (1 + y / 2) ≤ pade03PolyP x * pade03PolyP y :=
      Rat.le_trans (mul_le_mul_of_nonneg_left (α := Rat) hPy_ge h1x_pos)
                   (mul_le_mul_of_nonneg_right (α := Rat) hPx_ge hPy_pos)
    have hm2 : 1 + (y + x) / 2 ≤ (1 + x / 2) * (1 + y / 2) := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc]
      have hxy4 : (0 : Rat) ≤ (x / 2) * (y / 2) :=
        Rat.le_of_lt (rat_mul_pos (rat_div_pos hx (by decide +kernel)) (rat_div_pos hy (by decide +kernel)))
      have hsum_half : 1 + x / 2 + y / 2 = 1 + (y + x) / 2 := by
        rw [Rat.add_assoc 1 (x / 2) (y / 2), Rat.add_comm (x / 2) (y / 2),
            Rat.div_def y, Rat.div_def x, ← Rat.add_mul, ← Rat.div_def]
      rw [hsum_half]
      have h := (Rat.add_le_add_left (c := 1 + (y + x) / 2)).mpr hxy4
      rwa [Rat.add_zero] at h
    have hlt_lin : (1 : Rat) / 2 + (y + x) / 6 < 1 + (y + x) / 2 := by
      have h12 : ((1 : Rat) / 2 : Rat) < 1 := by decide +kernel
      have h62 : (y + x) / 6 ≤ (y + x) / 2 := by
        rw [Rat.div_def, Rat.div_def]
        exact mul_le_mul_of_nonneg_left (α := Rat) (show ((6 : Rat)⁻¹ : Rat) ≤ (2 : Rat)⁻¹ by decide +kernel)
          (Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg hy (Rat.le_of_lt hx)))
      exact rat_add_lt_add_of_lt_of_le h12 h62
    exact rat_lt_of_le_ne (Rat.le_trans (Rat.le_of_lt hlt_lin) (Rat.le_trans hm2 hm1))
      (fun heq => Rat.ne_of_lt hlt_lin (Rat.le_antisymm (Rat.le_of_lt hlt_lin) (heq ▸ Rat.le_trans hm2 hm1)))
  have hmul_lt : pade03PolyP y - pade03PolyP x < (y - x) * (pade03PolyP x * pade03PolyP y) := by
    rw [hPdiff]
    have hd_pos : (0 : Rat) < (y - x) * (pade03PolyP x * pade03PolyP y - ((1 : Rat) / 2 + (y + x) / 6)) :=
      rat_mul_pos hyx_pos (rat_lt_of_le_ne (r_sub_nonneg (Rat.le_of_lt hProd_gt))
        (fun h => Rat.ne_of_lt hProd_gt (by
          have := congrArg (· + ((1 : Rat) / 2 + (y + x) / 6)) h
          rw [Rat.zero_add, r_sub_add_cancel] at this; exact this)))
    rw [Rat.sub_eq_add_neg (pade03PolyP x * pade03PolyP y), Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg] at hd_pos
    have h := (Rat.add_lt_add_left (c := (y - x) * ((1 : Rat) / 2 + (y + x) / 6))).mpr hd_pos
    rwa [Rat.add_zero, Rat.add_comm ((y - x) * _), r_sub_add_cancel] at h
  have hadd1 := (Rat.add_lt_add_left (c := pade03PolyP x + x * (pade03PolyP x * pade03PolyP y))).mpr hmul_lt
  have hlhs : (pade03PolyP x + x * (pade03PolyP x * pade03PolyP y)) + (pade03PolyP y - pade03PolyP x) =
      pade03PolyP y * (1 + x * pade03PolyP x) := by
    let Px := pade03PolyP x; let Py := pade03PolyP y
    calc (Px + x * (Px * Py)) + (Py - Px)
        = x * (Px * Py) + (Py - Px + Px) := by
            rw [Rat.add_comm Px (x * _), Rat.add_assoc, Rat.add_comm (Py - Px) Px]
      _ = Py * 1 + Py * (x * Px) := by
            rw [r_sub_add_cancel, Rat.mul_one, Rat.add_comm (x * (Px * Py)) Py,
                ← Rat.mul_assoc x Px Py, Rat.mul_comm (x * Px) Py]
      _ = Py * (1 + x * Px) := (Rat.mul_add Py 1 (x * Px)).symm
  have hrhs : (pade03PolyP x + x * (pade03PolyP x * pade03PolyP y)) + (y - x) * (pade03PolyP x * pade03PolyP y) =
      pade03PolyP x * (1 + y * pade03PolyP y) := by
    let Px := pade03PolyP x; let Py := pade03PolyP y
    calc (Px + x * (Px * Py)) + (y - x) * (Px * Py)
        = Px * 1 + (y - x + x) * (Px * Py) := by
            rw [Rat.mul_one, Rat.add_assoc, ← Rat.add_mul x (y - x), Rat.add_comm x (y - x)]
      _ = Px * 1 + Px * (y * Py) := by
            rw [r_sub_add_cancel, ← Rat.mul_assoc y Px Py, Rat.mul_comm y Px, Rat.mul_assoc]
      _ = Px * (1 + y * Py) := (Rat.mul_add Px 1 (y * Py)).symm
  rwa [hlhs, hrhs] at hadd1

/-! ## `normalizeMatches` Exact Preservation & Unity Saturation -/

theorem normalizeMatches_loci_eq {Locus : Type} (ms : List (MatchReport Locus)) :
    (normalizeMatches ms).map (·.hitLocus) = ms.map (·.hitLocus) := by
  unfold normalizeMatches; dsimp only; split
  · rw [List.map_map]; rfl
  · rw [List.map_map, List.map_map]; rfl

theorem normalizeMatches_eq_self {Locus : Type} (ms : List (MatchReport Locus))
    (hnn : ∀ r ∈ ms, (0 : Rat) ≤ r.gain)
    (hsum : sumList (ms.map (·.gain)) ≤ 1) :
    normalizeMatches ms = ms := by
  unfold normalizeMatches
  have hcl : ms.map (fun r => { r with gain := clampNonneg r.gain }) = ms := by
    induction ms with
    | nil => rfl
    | cons r rs ih =>
      have hr0 : (0 : Rat) ≤ r.gain := hnn r (List.Mem.head _)
      have hrc : clampNonneg r.gain = r.gain := clampNonneg_of_nonneg hr0
      simp only [List.map_cons, hrc]
      congr 1
      exact ih (fun x hx => hnn x (List.Mem.tail _ hx))
        (by
          simp only [List.map_cons, sumList] at hsum
          have h1 : (0 : Rat) + sumList (rs.map (·.gain)) ≤ r.gain + sumList (rs.map (·.gain)) := by
            rw [Rat.add_comm 0, Rat.add_comm r.gain]
            exact (Rat.add_le_add_left (c := sumList (rs.map (·.gain)))).mpr hr0
          rw [Rat.zero_add] at h1
          exact Rat.le_trans h1 hsum)
  dsimp only
  simp only [hcl, hsum, ↓reduceIte]

theorem normalizeMatches_sum_eq_one_of_gt_one {Locus : Type} (ms : List (MatchReport Locus))
    (hgt : (1 : Rat) < sumList ((ms.map (fun r => { r with gain := clampNonneg r.gain })).map (·.gain))) :
    sumList ((normalizeMatches ms).map (·.gain)) = 1 := by
  unfold normalizeMatches; dsimp only
  let nonneg := ms.map (fun r => { r with gain := clampNonneg r.gain })
  let total := sumList (nonneg.map (·.gain))
  have hnotle : ¬ (total ≤ 1) := Rat.not_le.mpr hgt
  have hne0 : total ≠ 0 := fun h0 => hnotle (by rw [h0]; decide +kernel)
  change sumList ((if total ≤ 1 then nonneg else nonneg.map (fun r => { r with gain := r.gain / total })).map (·.gain)) = 1
  simp only [hnotle, ↓reduceIte]
  have hmap : ∀ (xs : List (MatchReport Locus)),
      (xs.map (fun r => { r with gain := r.gain / total })).map (·.gain) =
      (xs.map (·.gain)).map (fun g => g * total⁻¹) := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons]; rw [ih, Rat.div_def]
  rw [hmap nonneg]
  have hsm := sumList_map_mul (α := Rat) (nonneg.map (·.gain)) total⁻¹
  change sumList ((nonneg.map (·.gain)).map (fun g => g * total⁻¹)) = total * total⁻¹ at hsm
  rw [hsm, Rat.mul_inv_cancel total hne0]

/-! ## Universal Zero-Held Conservation, Terminal Rejection, Firewalls & Boundary Liveness -/

theorem engine_finished_zero_held {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (hwas : vr.run.status = .active)
    (hfin : (vrCheckTerminationAndFlush adp vr).run.status = .finished) :
    ∀ m : Fin nM,
      physicalHeld cg (vrCheckTerminationAndFlush adp vr).run m = 0 ∧
      ((vrCheckTerminationAndFlush adp vr).run.ledger m).inflow +
        ((vrCheckTerminationAndFlush adp vr).run.ledger m).convIn =
      ((vrCheckTerminationAndFlush adp vr).run.ledger m).absorbed +
        ((vrCheckTerminationAndFlush adp vr).run.ledger m).unhandled +
        ((vrCheckTerminationAndFlush adp vr).run.ledger m).convOut := by
  let res := vrCheckTerminationAndFlush adp vr
  have hInv := res.inv
  unfold vrCheckTerminationAndFlush at hfin
  dsimp only at hfin
  split at hfin
  · rw [hwas] at hfin; cases hfin
  · rename_i hcond
    have hnoOut : vr.run.outChannels.any (fun c => !c.closed) = false := by
      cases h1 : vr.run.outChannels.any (fun c => !c.closed)
      · rfl
      · simp [h1] at hcond
    have hnoInt : vr.run.intBufs.any (fun b => decide (b.q > 0)) = false := by
      cases h1 : vr.run.intBufs.any (fun b => decide (b.q > 0))
      · rfl
      · simp [h1] at hcond
    have hnoPend : (!vr.run.pendingTokens.isEmpty) = false := by
      cases h1 : vr.run.pendingTokens.isEmpty
      · simp [h1] at hcond
      · rfl
    have hpendNil : vr.run.pendingTokens = [] :=
      List.isEmpty_iff.mp (by cases h1 : vr.run.pendingTokens.isEmpty <;> simp_all)
    have hnc : vr.run.status ≠ .cancelled := by rw [hwas]; decide
    have houtZero : ∀ c ∈ vr.run.outChannels, c.q = 0 := by
      intro c hc
      have hm := List.any_eq_false.mp hnoOut c hc
      have hcl : c.closed = true := by cases hcc : c.closed <;> simp_all
      exact vr.inv.2.2.1 hnc c hc hcl
    have hintZero : ∀ b ∈ vr.run.intBufs, b.q = 0 := by
      intro b hb
      have hm := List.any_eq_false.mp hnoInt b hb
      have hnotgt : ¬ (b.q > 0) := fun hgt => hm (decide_eq_true hgt)
      exact Rat.le_antisymm (Rat.not_lt.mp hnotgt) (vr.inv.2.1.2.1 b hb)
    let flushStep (cur : VerifiedRun cg W Locus) (v : Fin nCV) : VerifiedRun cg W Locus :=
      let a := cur.run.nodeAcc v
      if a > 0 then vrLeakNode adp cur v a 0 false else cur
    have hflushOne : ∀ (cur : VerifiedRun cg W Locus) (v : Fin nCV),
        (flushStep cur v).run.nodeAcc v = 0 ∧
        (∀ u : Fin nCV, u ≠ v → (flushStep cur v).run.nodeAcc u = cur.run.nodeAcc u) ∧
        (flushStep cur v).run.intBufs = cur.run.intBufs ∧
        (flushStep cur v).run.outChannels = cur.run.outChannels ∧
        (flushStep cur v).run.pendingTokens = cur.run.pendingTokens := by
      intro cur v
      dsimp only [flushStep]
      split
      · rename_i hgt
        have hclamp_self : fclamp (cur.run.nodeAcc v) 0 (cur.run.nodeAcc v) = cur.run.nodeAcc v :=
          fclamp_eq_self (α := Rat) (Rat.le_of_lt hgt) Rat.le_refl
        have hnotle : ¬ (fclamp (cur.run.nodeAcc v) 0 (cur.run.nodeAcc v) ≤ 0) := by
          rw [hclamp_self]; exact Rat.not_le.mpr hgt
        have hleak_run :
            (vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false).run.nodeAcc =
              (fun u => if u = v then cur.run.nodeAcc u + (-(fclamp (cur.run.nodeAcc v) 0 (cur.run.nodeAcc v))) else cur.run.nodeAcc u) ∧
            (vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false).run.intBufs = cur.run.intBufs ∧
            (vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false).run.outChannels = cur.run.outChannels ∧
            (vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false).run.pendingTokens = cur.run.pendingTokens := by
          unfold vrLeakNode; dsimp only; split
          · rename_i hbad; exact False.elim (hnotle hbad)
          · exact ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨?_, ?_, hleak_run.2.1, hleak_run.2.2.1, hleak_run.2.2.2⟩
        · rw [hleak_run.1]; simp [hclamp_self, Rat.add_neg_cancel]
        · intro u hu; rw [hleak_run.1]; simp [hu]
      · rename_i hnotgt
        have h0 : cur.run.nodeAcc v = 0 := Rat.le_antisymm (Rat.not_lt.mp hnotgt) (cur.inv.2.1.1 v).1
        exact ⟨h0, fun _ _ => rfl, rfl, rfl, rfl⟩
    have hflushAll :
        (∀ v : Fin nCV, ((List.finRange nCV).foldl flushStep vr).run.nodeAcc v = 0) ∧
        ((List.finRange nCV).foldl flushStep vr).run.intBufs = vr.run.intBufs ∧
        ((List.finRange nCV).foldl flushStep vr).run.outChannels = vr.run.outChannels ∧
        ((List.finRange nCV).foldl flushStep vr).run.pendingTokens = vr.run.pendingTokens := by
      have hgen : ∀ (l : List (Fin nCV)) (cur : VerifiedRun cg W Locus),
          (∀ u : Fin nCV, (u ∈ l → (l.foldl flushStep cur).run.nodeAcc u = 0) ∧
                          (u ∉ l → (l.foldl flushStep cur).run.nodeAcc u = cur.run.nodeAcc u)) ∧
          (l.foldl flushStep cur).run.intBufs = cur.run.intBufs ∧
          (l.foldl flushStep cur).run.outChannels = cur.run.outChannels ∧
          (l.foldl flushStep cur).run.pendingTokens = cur.run.pendingTokens := by
        intro l; induction l with
        | nil =>
          intro cur
          exact ⟨fun _ => ⟨(fun h => by cases h), fun _ => rfl⟩, rfl, rfl, rfl⟩
        | cons v vs ih =>
          intro cur
          simp only [List.foldl_cons]
          have h1 := hflushOne cur v
          have h2 := ih (flushStep cur v)
          refine ⟨?_, h2.2.1.trans h1.2.2.1, h2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.trans h1.2.2.2.2⟩
          intro u
          refine ⟨?_, ?_⟩
          · intro hu
            rw [List.mem_cons] at hu
            cases hu with
            | inl heq =>
              by_cases hm : u ∈ vs
              · exact (h2.1 u).1 hm
              · rw [(h2.1 u).2 hm, heq]; exact h1.1
            | inr hm => exact (h2.1 u).1 hm
          · intro hunot
            have huv : u ≠ v := fun he => hunot (he ▸ List.Mem.head _)
            have hunvs : u ∉ vs := fun hm => hunot (List.Mem.tail _ hm)
            rw [(h2.1 u).2 hunvs, h1.2.1 u huv]
      have hf := hgen (List.finRange nCV) vr
      exact ⟨fun v => (hf.1 v).1 (List.mem_finRange v), hf.2.1, hf.2.2.1, hf.2.2.2⟩
    intro m
    have hphys0 : physicalHeld cg res.run m = 0 := by
      dsimp only [res, vrCheckTerminationAndFlush]
      simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
      change physicalHeld cg { ((List.finRange nCV).foldl flushStep vr).run with status := .finished } m = 0
      unfold physicalHeld
      dsimp only
      rw [hflushAll.2.1, hflushAll.2.2.1, hflushAll.2.2.2, hpendNil]
      have hN0 : sumNodesAcc cg ((List.finRange nCV).foldl flushStep vr).run.nodeAcc m = 0 := by
        unfold sumNodesAcc
        have hz : ∀ (l : List (Fin nCV)),
            l.foldl (fun acc v => if (cg.nodes v).measure = m then acc + ((List.finRange nCV).foldl flushStep vr).run.nodeAcc v else acc) 0 = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons v vs ih =>
            simp only [List.foldl_cons, hflushAll.1 v, Rat.add_zero]
            split <;> exact ih
        exact hz (List.finRange nCV)
      have hI0 : sumIntBufs vr.run.intBufs m = 0 := by
        unfold sumIntBufs
        have hz : ∀ (bs : List (IntBuf nM nCV Locus)), (∀ b ∈ bs, b.q = 0) →
            bs.foldl (fun acc b => if b.measureId = m then acc + b.q else acc) 0 = 0 := by
          intro bs; induction bs with
          | nil => intro _; rfl
          | cons b bs ih =>
            intro hbs; simp only [List.foldl_cons, hbs b (List.Mem.head _), Rat.add_zero]
            split <;> exact ih (fun x hx => hbs x (List.Mem.tail _ hx))
        exact hz vr.run.intBufs hintZero
      have hO0 : sumOutBufs vr.run.outChannels m = 0 := by
        unfold sumOutBufs
        have hz : ∀ (cs : List (OutChState nM nC nCV Locus)), (∀ c ∈ cs, c.q = 0) →
            cs.foldl (fun acc c => if c.measureId = m then acc + c.q else acc) 0 = 0 := by
          intro cs; induction cs with
          | nil => intro _; rfl
          | cons c cs ih =>
            intro hcs; simp only [List.foldl_cons, hcs c (List.Mem.head _), Rat.add_zero]
            split <;> exact ih (fun x hx => hcs x (List.Mem.tail _ hx))
        exact hz vr.run.outChannels houtZero
      have hT0 : sumTokens ([] : List (Token nM nCV Locus)) m = 0 := rfl
      rw [hN0, hI0, hO0, hT0]
      decide +kernel
    have hbal := hInv.1 m
    unfold LedgerBalanced at hbal
    change (res.run.ledger m).inflow + (res.run.ledger m).convIn =
           (((res.run.ledger m).absorbed + physicalHeld cg res.run m) + (res.run.ledger m).unhandled) +
           (res.run.ledger m).convOut at hbal
    rw [hphys0, Rat.add_zero] at hbal
    exact ⟨hphys0, hbal⟩

private theorem vrSettleOutChAt_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus)
    (cid : Nat) (dt0 : Rat) (fc wz : Bool) (crd : Rat) :
    (vrSettleOutChAt adp cur cid dt0 fc wz crd).run.status = cur.run.status := by
  unfold vrSettleOutChAt; split <;> rfl

private theorem vrLeakNode_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (v : Fin nCV) (d dt0 : Rat) (ic : Bool) :
    (vrLeakNode adp cur v d dt0 ic).run.status = cur.run.status := by
  unfold vrLeakNode; dsimp only; split <;> rfl

private theorem vrFireWhileReady_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (v : Fin nCV) (th rdt : Rat) (cur : VerifiedRun cg W Locus) (fl : Nat) :
    (vrFireWhileReady adp v th rdt cur fl).1.run.status = cur.run.status := by
  induction fl generalizing cur with
  | zero => rfl
  | succ fl ih =>
    unfold vrFireWhileReady; split
    · rw [ih]; rfl
    · rfl

private theorem vrConvertHeadHop_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (e : ConvEdge nM Rat) (dt0 : Rat) (ht) :
    (vrConvertHeadHop adp cur e dt0 ht).run.status = cur.run.status := by
  unfold vrConvertHeadHop; split
  · rename_i hnil; rcases ht with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
  · rfl

private theorem vrConvertHeadAlong_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (rt : List (ConvEdge nM Rat)) (cur : VerifiedRun cg W Locus) (dt0 : Rat) :
    (vrConvertHeadAlong adp cur rt dt0).run.status = cur.run.status := by
  induction rt generalizing cur with
  | nil => rfl
  | cons e es ih =>
    unfold vrConvertHeadAlong; split
    · rfl
    · dsimp only; split
      · rw [ih]; exact vrConvertHeadHop_status adp cur e dt0 _
      · rfl

private theorem vrAccumulateHeadToNode_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (dm : DecayModel) (cur : VerifiedRun cg W Locus) (gm : Rat) (ht) :
    (vrAccumulateHeadToNode adp dm cur gm ht).run.status = cur.run.status := by
  unfold vrAccumulateHeadToNode; split
  · rename_i hnil; rcases ht with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
  · rfl

private theorem vrRouteHeadInternal_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt0 qe : Rat) (ht) :
    (vrRouteHeadInternal adp cur dt0 qe ht).run.status = cur.run.status := by
  unfold vrRouteHeadInternal; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · dsimp only; split <;> rfl

private theorem vrFeedHeadToOutCh_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (ht)
    (cid0 : Fin nC) (ps : List Rat) (tb : Bandwidth Rat) (tdt : Rat) :
    (vrFeedHeadToOutCh adp cur ht cid0 ps tb tdt).run.status = cur.run.status := by
  unfold vrFeedHeadToOutCh; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · split
    · rfl
    unfold vrFeedHeadToOutChWorldRun; dsimp only; split
    · rfl
    · split <;> rfl

private theorem vrSplitHeadToken_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (cur : VerifiedRun cg W Locus) (a1 t0 r2 : Rat) (ht) :
    (vrSplitHeadToken cur a1 t0 r2 ht).run.status = cur.run.status := by
  unfold vrSplitHeadToken; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · rfl

private theorem vrDecaySingleLifNode_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (cur : VerifiedRun cg W Locus)
    (v : Fin nCV) (th gm t0 tdt : Rat) :
    (vrDecaySingleLifNode adp cfg cur v th gm t0 tdt).run.status = cur.run.status := by
  unfold vrDecaySingleLifNode; dsimp only; split
  · rfl
  · split
    · exact vrLeakNode_status adp _ _ _ _ _
    · rfl

private theorem vrPromoteByPred_status {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (pred : Token nM nCV Locus → Bool) (cur : VerifiedRun cg W Locus) :
    (vrPromoteByPred cg pred cur).run.status = cur.run.status := by
  unfold vrPromoteByPred; split <;> rfl

private theorem vrPromotePassThrough_status {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (cur : VerifiedRun cg W Locus) :
    (vrPromotePassThrough cg cur).run.status = cur.run.status :=
  vrPromoteByPred_status cg (isPassThroughToken cg) cur

private theorem vrCoalesceWithHead_status {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (cur : VerifiedRun cg W Locus) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : cur.run.pendingTokens = t :: ts) :
    (vrCoalesceWithHead cg cur t ts h).run.status = cur.run.status := rfl

private theorem vrFlushPersistentUnhandled_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) :
    (vrFlushPersistentUnhandled adp cur).run.status = cur.run.status := rfl

private theorem vrAccumulateLifWindow_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (dm : DecayModel)
    (head : Token nM nCV Locus) (vr : VerifiedRun cg W Locus) (gm : Rat) (ht) :
    (vrAccumulateLifWindow adp dm head vr gm ht).run.status = vr.run.status := by
  have ha := vrAccumulateHeadToNode_status adp dm vr gm ht
  unfold vrAccumulateLifWindow; dsimp only
  split
  · exact ha
  · split
    · rw [vrAccumulateHeadToNode_status, vrCoalesceWithHead_status]
      unfold vrPromoteByPred; split <;> exact ha
    · exact ha

private theorem vrResolveLifExactStep_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vrC : VerifiedRun cg W Locus)
    (v : Fin nCV) (theta gamma tickDt : Rat) (tC : Token nM nCV Locus) (tsC : List (Token nM nCV Locus))
    (hC : vrC.run.pendingTokens = tC :: tsC) (hmC : tC.measureId = (cg.nodes tC.targetNode).measure)
    (fl' : Nat) :
    (vrResolveLifExactStep adp cfg vrC v theta gamma tickDt tC tsC hC hmC fl').1.run.status =
      vrC.run.status := by
  have hite : ∀ {α : Type} (P : α → Prop) (c : Prop) [Decidable c] (a b : α),
      P a → P b → P (if c then a else b) := by
    intro α P c _ a b ha hb; by_cases hc : c <;> simp [hc, ha, hb]
  unfold vrResolveLifExactStep; dsimp only
  apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.status = vrC.run.status)
  · exact vrFireWhileReady_status adp _ _ _ _ _
  · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.status = vrC.run.status)
    · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.status = vrC.run.status)
      · rw [vrFireWhileReady_status, vrAccumulateHeadToNode_status, vrDecaySingleLifNode_status,
            vrSplitHeadToken_status, vrDecaySingleLifNode_status]
      · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.status = vrC.run.status)
        · rw [vrFireWhileReady_status, vrAccumulateLifWindow_status, vrDecaySingleLifNode_status,
              vrSplitHeadToken_status, vrDecaySingleLifNode_status]
        · rw [vrFireWhileReady_status, vrAccumulateLifWindow_status, vrDecaySingleLifNode_status,
              vrDecaySingleLifNode_status]
    · rw [vrFireWhileReady_status, vrAccumulateHeadToNode_status, vrDecaySingleLifNode_status]

private theorem vrPromoteEarliestLifEvent_status {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
    (cfg : RunConfig) (defOpt : Option (List Nat)) (tickDt : Rat) (vr : VerifiedRun cg W Locus) :
    (vrPromoteEarliestLifEvent cg cfg defOpt tickDt vr).run.status = vr.run.status := by
  unfold vrPromoteEarliestLifEvent
  split
  · split
    · rfl
    · split
      · split
        · rfl
        · dsimp only
          split
          · rfl
          · exact vrPromoteByPred_status cg _ vr
      · rfl
  · rfl

private theorem vrPromoteEarliestLifWindow_status {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
    (cfg : RunConfig) (defOpt : Option (List Nat)) (vr : VerifiedRun cg W Locus) :
    (vrPromoteEarliestLifWindow cg cfg defOpt vr).run.status = vr.run.status := by
  unfold vrPromoteEarliestLifWindow
  split
  · split
    · rfl
    · dsimp only
      split
      · split
        · rfl
        · exact vrPromoteByPred_status cg _ vr
      · rfl
  · rfl

private theorem vrResolveCascade_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (fl : Nat) (cur : VerifiedRun cg W Locus) (tdt : Rat) (defOpt : Option (List Nat)) :
    (vrResolveCascade clex adp cfg cur tdt fl defOpt).1.run.status = cur.run.status := by
  induction fl using Nat.strongRecOn generalizing cur with
  | ind fl ih =>
    cases fl with
    | zero => unfold vrResolveCascade; rfl
    | succ fl' =>
      unfold vrResolveCascade
      have hpst : (vrPromoteCascadeReady cg cfg defOpt tdt cur).run.status = cur.run.status := by
        unfold vrPromoteCascadeReady; dsimp only
        unfold vrAlignLifInputs; dsimp only
        rw [vrPromoteEarliestLifWindow_status, vrPromoteEarliestLifEvent_status]
        have hP2 : ∀ vr1 : VerifiedRun cg W Locus,
            (match cfg.stepMode with
             | .exactSubstep =>
               vrPromoteByPred cg (fun tok =>
                 !isCascadeTokenDeferred cg cfg defOpt vr1.run tok &&
                 !hasStrictUpstreamPendingTok cg vr1.run tok) vr1
             | .fixed => vr1).run.status = vr1.run.status := by
          intro vr1; cases cfg.stepMode with
          | fixed => rfl
          | exactSubstep => exact vrPromoteByPred_status cg _ vr1
        refine (hP2 _).trans ?_
        split
        · rw [vrPromoteByPred_status]; exact vrPromotePassThrough_status cg cur
        · exact vrPromotePassThrough_status cg cur
      let P : Sum (VerifiedRun cg W Locus) (VerifiedRun cg W Locus × Nat) → Prop :=
        fun x => match x with | .inl d => d.run.status = cur.run.status | .inr (n, _) => n.run.status = cur.run.status
      have hstep : P (vrResolveCascadeStep clex adp cfg cur tdt fl' defOpt) := by
        unfold vrResolveCascadeStep
        split
        · unfold vrResolvePendingStep; dsimp only
          split
          · exact hpst
          · split
            · exact hpst
            · split
              · split
                · dsimp only [P]; rw [vrConvertHeadAlong_status]; exact hpst
                · exact hpst
              · split
                · dsimp only [P]; rw [vrRouteHeadInternal_status]; exact hpst
                · split
                  · dsimp only [P]; rw [vrFireWhileReady_status, vrAccumulateHeadToNode_status, vrCoalesceWithHead_status]
                    exact hpst
                  · dsimp only [P]; rw [vrResolveLifExactStep_status, vrCoalesceWithHead_status]; exact hpst
                · split
                  · exact hpst
                  · split
                    · exact hpst
                    · dsimp only [P]; rw [vrFeedHeadToOutCh_status, vrCoalesceWithHead_status]; exact hpst
        · split
          · split
            · rfl
            · rfl
          · rfl
      cases hres : vrResolveCascadeStep clex adp cfg cur tdt fl' defOpt with
      | inl vrDone => rw [hres] at hstep; exact hstep
      | inr p =>
        rw [hres] at hstep; dsimp only [P] at hstep ⊢
        rw [ih (min p.2 fl') (Nat.lt_succ_of_le (Nat.min_le_right _ _))]
        exact hstep

private theorem vrRunStage2Wave_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (wf : Nat) (cur : VerifiedRun cg W Locus) (tdt : Rat) (se : List Nat) (fl : Nat) :
    (vrRunStage2Wave clex adp cfg cur tdt se fl wf).1.run.status = cur.run.status := by
  induction wf generalizing cur se fl with
  | zero => rfl
  | succ wf ih =>
    unfold vrRunStage2Wave; split
    · rfl
    · cases pickNextStage2Item cg cur.run se with
      | none => rfl
      | some choice =>
        cases choice with
        | intBuf eid =>
          dsimp only; split
          · rfl
          · rw [ih, vrResolveCascade_status]; rfl
        | outCh cid =>
          dsimp only; rw [ih, vrResolveCascade_status, vrSettleOutChAt_status]

private theorem vrEnsureInEntriesOpened_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    (vrEnsureInEntriesOpened adp vr).run.status = vr.run.status := by
  unfold vrEnsureInEntriesOpened; split <;> rfl

private theorem vrResetTickFlags_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (dt : Rat) :
    (vrResetTickFlags vr dt).run.status = vr.run.status := rfl

private theorem vrWakeInChannels_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) :
    (vrWakeInChannels adp cur).run.status = cur.run.status := by
  unfold vrWakeInChannels; dsimp only
  generalize (cur.run.inChannels.filterMap (fun c => if (!c.closed && c.woken) = true then some c.channelId else none)) = ids
  induction ids generalizing cur with
  | nil => rfl
  | cons cid ids ih =>
    simp only [List.foldl_cons]; rw [ih]
    cases cur.run.inChannels.find? _ <;> rfl

private theorem vrStepInChannels_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt0 : Rat) :
    (vrStepInChannels adp cur dt0).run.status = cur.run.status := by
  unfold vrStepInChannels; dsimp only
  generalize (cur.run.inChannels.filterMap (fun c => if (!c.closed) = true then some c.channelId else none)) = ids
  induction ids generalizing cur with
  | nil => rfl
  | cons cid ids ih =>
    simp only [List.foldl_cons]; rw [ih]
    cases cur.run.inChannels.find? _ with
    | none => rfl
    | some ch =>
      have hdite : ∀ (p : Prop) [Decidable p] (c2 : VerifiedRun cg W Locus)
          (tn : Fin nCV) (m0 : Fin nM) (sup : Rat) (loc : Locus) (ic : Bool) (sk : StreamKey) (dt1 : Rat)
          (hfn : p → (0 : Rat) ≤ sup),
          (if h : p then vrInflow c2 tn m0 sup loc ic sk dt1 (hfn h) else c2).run.status = c2.run.status := by
        intros; split <;> rfl
      dsimp only
      rw [hdite]

private theorem vrDecayAllNodes_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (cur : VerifiedRun cg W Locus) (dt0 : Rat) (ou : Bool) :
    (vrDecayAllNodes adp cfg cur dt0 ou).run.status = cur.run.status := by
  unfold vrDecayAllNodes decayVisit; split
  · rfl
  · dsimp only
    generalize List.finRange nCV = vs
    induction vs generalizing cur with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.foldl_cons]; rw [ih]
      generalize (if ou then clampNonneg (dt0 - cur.run.nodeDecayedDt v) else dt0) = effDt
      split
      · cases cg.nodes v with
        | router _ => rfl
        | worldOut _ _ _ _ => rfl
        | lif _ _ _ =>
          dsimp only
          split
          · exact vrLeakNode_status adp cur v _ _ true
          · rfl
      · cases cg.nodes v with
        | router _ => rfl
        | worldOut _ _ _ _ => rfl
        | lif _ th gm =>
          by_cases hcond : gm > 0 ∧ cur.run.nodeAcc v > 0 ∧ cur.run.nodeAcc v < th
          · simp only [hcond]
            exact vrLeakNode_status adp cur v _ _ true
          · simp only [hcond, ↓reduceIte]

private theorem foldSettleOutCh_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (ids : List Nat) (cur : VerifiedRun cg W Locus)
    (dt0 : Rat) (fc wz : Bool) (crd : Rat) :
    (ids.foldl (fun c1 cid => vrSettleOutChAt adp c1 cid dt0 fc wz crd) cur).run.status = cur.run.status := by
  induction ids generalizing cur with
  | nil => rfl
  | cons cid ids ih =>
    simp only [List.foldl_cons]; rw [ih, vrSettleOutChAt_status]

private theorem vrCloseDrainedChannels_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt0 : Rat) (hl : Bool) :
    (vrCloseDrainedChannels adp cur dt0 hl).run.status = cur.run.status := by
  unfold vrCloseDrainedChannels; dsimp only
  exact foldSettleOutCh_status adp _ cur 0 true false 0

private theorem vrWakeOutChannels_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt : Rat) :
    (vrWakeOutChannels adp cur dt).run.status = cur.run.status :=
  foldSettleOutCh_status adp _ cur 0 false true dt

private theorem vrEmitMaxActDiag_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (se : List Nat) (ff : Nat) (vraw : VerifiedRun cg W Locus) :
    (vrEmitMaxActDiag adp cfg se ff vraw).1.run.status = vraw.run.status := by
  unfold vrEmitMaxActDiag hasUnfinishedWork; dsimp only; split <;> rfl

private theorem stepRunStage0_status {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus) (dt : Rat) :
    (stepRunStage0 clex adp cfg vr dt).1.run.status = vr.run.status := by
  unfold stepRunStage0
  rw [vrResolveCascade_status, vrWakeOutChannels_status, vrWakeInChannels_status,
      vrResetTickFlags_status, vrEnsureInEntriesOpened_status]

private theorem stepRunStage1_status {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig) (p0 : VerifiedRun cg W Locus × Nat) (dt : Rat) :
    (stepRunStage1 clex adp cfg p0 dt).1.run.status = p0.1.run.status := by
  unfold stepRunStage1
  cases cfg.stepMode with
  | fixed =>
    rw [vrResolveCascade_status, vrDecayAllNodes_status, vrStepInChannels_status]
  | exactSubstep =>
    rw [vrResolveCascade_status, vrStepInChannels_status]

private theorem stepRunStage2_status {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig) (p1 : VerifiedRun cg W Locus × Nat) (dt : Rat) :
    (stepRunStage2 clex adp cfg p1 dt).1.run.status = p1.1.run.status := by
  unfold stepRunStage2; dsimp only
  rw [vrEmitMaxActDiag_status, vrFlushPersistentUnhandled_status]
  cases cfg.stepMode with
  | fixed =>
    rw [vrResolveCascade_status, vrRunStage2Wave_status]
  | exactSubstep =>
    rw [vrDecayAllNodes_status, vrResolveCascade_status, vrRunStage2Wave_status]

/-- Whenever an active Run finishes naturally (`status = .finished`), **every** boundary channel
(`IN`, `OUT(concept)`, and `OUT(NONE)`) is closed, all physical buffers and accumulators are
strictly empty (`held = 0`), and the open-system ledger closes with zero residual:

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

for every measure $m$ in the Lexicon. -/
@[ogmr_unit runtimeLifecycle 30 lifecycle_termination "Normal Termination, Keep-Alive, Trickle Protection, and Cycle Cutoff"]
theorem engine_stepRunCore_finished_exact_conservation
    {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat)
    (hact : vr.run.status = .active)
    (hfin : (stepRunCore clex cg adp cfg vr dTau).run.status = .finished) :
    let res := stepRunCore clex cg adp cfg vr dTau
    AllBoundaryClosed res.run ∧
    ∀ m : Fin nM,
      physicalHeld cg res.run m = 0 ∧
      (res.run.ledger m).inflow + (res.run.ledger m).convIn =
        (res.run.ledger m).absorbed + (res.run.ledger m).unhandled + (res.run.ledger m).convOut := by
  dsimp only
  unfold stepRunCore at hfin ⊢
  have hne : ¬ (vr.run.status ≠ .active) := fun h => h hact
  simp only [hne, ↓reduceIte, letIn] at hfin ⊢
  generalize hst2 : stepRunStage2 clex adp cfg (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau) = st2 at hfin ⊢
  have hst2_st : st2.1.run.status = .active := by
    rw [← hst2, stepRunStage2_status, stepRunStage1_status, stepRunStage0_status, hact]
  have h7 : (vrCloseDrainedChannels adp st2.1 (clampNonneg dTau) st2.2).run.status = .active := by
    rw [vrCloseDrainedChannels_status, hst2_st]
  exact ⟨engine_finished_all_closed adp _ h7 hfin, engine_finished_zero_held adp _ h7 hfin⟩

theorem engine_terminal_state_rejects_invalid_state {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (hterm : vr.run.status ≠ .active)
    (dTau : Rat) (hd : 0 ≤ dTau) (ch : ChannelHandle)
    (hslot : ch.slotId ≠ 0) (hrun : ch.runId = vr.run.runId) :
    stepRunChecked clex cg adp cfg vr dTau = .error .invalidState ∧
    cancelRunChecked cg adp vr = .error .invalidState ∧
    wakeChannelChecked vr (some ch) = .error .invalidState ∧
    stepRunCore clex cg adp cfg vr dTau = vr ∧
    wakeChannelCore vr ch = vr ∧
    cancelRunCore cg adp vr = vr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stepRunChecked; simp [Rat.not_lt.mpr hd, hterm]
  · unfold cancelRunChecked; simp [hterm]
  · unfold wakeChannelChecked; simp [hslot, hrun, hterm]
  · unfold stepRunCore; simp [hterm]
  · unfold wakeChannelCore; simp [hterm]
  · unfold cancelRunCore; simp [hterm]

/-- Creating a fresh Run via `createRunCore` invokes zero Adapter callbacks (`world = w0`),
initializes `status = .active`, `inEntriesOpened = false`, `nextChannelId = 1`, records `runId`
and `sourceTag`, and sets every measure's ledger to `zeroLedger`. -/
@[ogmr_prop lifecycle_ledger 40 "Zero-Callback Run Creation and Initial State"]
theorem engine_createRunCore_zero_callbacks {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (w0 : W) (initLocus : Locus) (tag : Nat := 0) (runId : Nat := 1) :
    let vr0 := createRunCore cg w0 initLocus tag runId
    vr0.world = w0 ∧
    vr0.run.runId = runId ∧
    vr0.run.status = .active ∧
    vr0.run.inEntriesOpened = false ∧
    vr0.run.nextChannelId = 1 ∧
    vr0.run.sourceTag = tag ∧
    (∀ m : Fin nM, vr0.run.ledger m = zeroLedger) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Terminal `OUT(NONE)` channels (`conceptId = none`) form an unrefusable dissipation firewall:
regardless of what raw bandwidth, amount, locus update, match reports, or close requests any two
Adapters return during `emitUnhandled`, the Core's channel slot counter and `unhandledChs` state
(IDs, keys, measures, closed flags, and pending amounts) are identically invariant. -/
@[ogmr_prop lifecycle_firewall 10 "Unrefusable emitUnhandled Reply Independence"]
theorem engine_unhandled_unrefusable_firewall {nM nC : Nat} {W1 W2 Locus : Type}
    (adp1 : Adapter nM nC W1 Locus) (w1 : W1)
    (adp2 : Adapter nM nC W2 Locus) (w2 : W2)
    (nextId : Nat) (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dTau amt : Rat) (locus : Locus)
    (persistKey : Option UnhandledKey) (srcTag : Nat := 0) (ctxId : Nat := 0) (runId : Nat := 1) :
    let r1 := emitUnhandled adp1 w1 nextId chs m dTau amt locus persistKey srcTag ctxId runId
    let r2 := emitUnhandled adp2 w2 nextId chs m dTau amt locus persistKey srcTag ctxId runId
    r1.2.1 = r2.2.1 ∧
    r1.2.2.map (fun u => (u.channelId, u.key, u.measureId, u.fedThisTick, u.closed, u.pendingAmt, u.pendingDt)) =
    r2.2.2.map (fun u => (u.channelId, u.key, u.measureId, u.fedThisTick, u.closed, u.pendingAmt, u.pendingDt)) := by
  dsimp only
  unfold emitUnhandled
  split
  · exact ⟨rfl, rfl⟩
  · cases persistKey with
    | none => exact ⟨rfl, rfl⟩
    | some key =>
      dsimp only; split
      · refine ⟨rfl, ?_⟩
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro c _; dsimp only [Function.comp]
        split <;> rfl
      · exact ⟨rfl, rfl⟩

private theorem mem_map_nodup_unique {α β : Type} (f : α → β) {xs : List α} (hnd : (xs.map f).Nodup)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (heq : f a = f b) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases hnd with ⟨hnot, htail⟩
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hbm => exact False.elim (hnot ⟨b, hbm, heq.symm⟩)
    | tail _ ham =>
      cases hb with
      | head => exact False.elim (hnot ⟨a, ham, heq⟩)
      | tail _ hbm => exact ih htail ham hbm

/-- Under `ChannelIdInv`, any closed `IN` channel, any closed `OUT(concept)` channel, and **any**
terminal `OUT(NONE)` channel (whether open or closed) satisfies `isOpenWakeTarget r cid = false`,
guaranteeing strict rejection by `Channel.Wake`. -/
@[ogmr_prop lifecycle_firewall 60 "Closed and Terminal-Sink Channel Wake Exclusion"]
theorem isOpenWakeTarget_false_of_closed_or_unhandled {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) (hcid : ChannelIdInv r) :
    (∀ c ∈ r.inChannels, c.closed = true → isOpenWakeTarget r c.channelId = false) ∧
    (∀ c ∈ r.outChannels, c.closed = true → isOpenWakeTarget r c.channelId = false) ∧
    (∀ u ∈ r.unhandledChs, isOpenWakeTarget r u.channelId = false) := by
  have hnd := hcid.2.2
  unfold allRunChannelIds at hnd
  rw [List.nodup_append] at hnd
  rcases hnd with ⟨hInOut, _, hDisjUnh⟩
  rw [List.nodup_append] at hInOut
  rcases hInOut with ⟨hInNd, hOutNd, hDisjInOut⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hcl
    unfold isOpenWakeTarget
    simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
               Bool.not_eq_true', not_and]
    refine ⟨?_, ?_⟩
    · intro x hx heq
      have hxc : x = c := mem_map_nodup_unique InChState.channelId hInNd hx hc heq
      subst hxc; simp [hcl]
    · intro x hx heq
      have h1 : x.channelId ∈ r.inChannels.map InChState.channelId :=
        List.mem_map.mpr ⟨c, hc, heq.symm⟩
      have h2 : x.channelId ∈ r.outChannels.map OutChState.channelId :=
        List.mem_map.mpr ⟨x, hx, rfl⟩
      exact False.elim (hDisjInOut x.channelId h1 x.channelId h2 rfl)
  · intro c hc hcl
    unfold isOpenWakeTarget
    simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
               Bool.not_eq_true', not_and]
    refine ⟨?_, ?_⟩
    · intro x hx heq
      have h1 : x.channelId ∈ r.inChannels.map InChState.channelId :=
        List.mem_map.mpr ⟨x, hx, rfl⟩
      have h2 : x.channelId ∈ r.outChannels.map OutChState.channelId :=
        List.mem_map.mpr ⟨c, hc, heq.symm⟩
      exact False.elim (hDisjInOut x.channelId h1 x.channelId h2 rfl)
    · intro x hx heq
      have hxc : x = c := mem_map_nodup_unique OutChState.channelId hOutNd hx hc heq
      subst hxc; simp [hcl]
  · intro u hu
    unfold isOpenWakeTarget
    simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
               Bool.not_eq_true', not_and]
    have huMem : u.channelId ∈ r.unhandledChs.map UnhandledChState.channelId :=
      List.mem_map.mpr ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x hx heq
      have hxMem : x.channelId ∈ r.inChannels.map InChState.channelId ++ r.outChannels.map OutChState.channelId :=
        List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
      exact False.elim (hDisjUnh x.channelId hxMem u.channelId huMem heq)
    · intro x hx heq
      have hxMem : x.channelId ∈ r.inChannels.map InChState.channelId ++ r.outChannels.map OutChState.channelId :=
        List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
      exact False.elim (hDisjUnh x.channelId hxMem u.channelId huMem heq)

/-- Runtime entry points enforce strict status discrimination before mutating any state or invoking
any Adapter callback:

- Passing a negative time increment ($\Delta\tau < 0$) to `stepRunChecked`, or passing `none`, a
  sentinel-zero `slotId = 0`, or a different Run's handle in the same context to `wakeChannelChecked`,
  returns `INVALID_ARGUMENT`.
- A nonzero slot from another context returns `INVALID_STATE`, even if the Run and slot numbers coincide.
- The applicable `REENTRANT_CALL` and `INVALID_ARGUMENT` checks take precedence. With valid
  arguments and no reentrancy, `stepRunChecked`, `cancelRunChecked`, and `wakeChannelChecked`
  return `INVALID_STATE` without side effects on a `FINISHED` or `CANCELLED` Run.
- For a matching context, Run and nonzero slot, `wakeChannelChecked` on an `ACTIVE` Run
  succeeds exactly when `isOpenWakeTarget` holds. Otherwise it returns `INVALID_STATE`. -/
@[ogmr_prop lifecycle_firewall 50 "Runtime Status Validation and Terminal-Run Rejection"]
theorem engine_status_checks_exact {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) :
    (∀ dTau : Rat, dTau < 0 → stepRunChecked clex cg adp cfg vr dTau = .error .invalidArgument) ∧
    (vr.run.status = .active → ∀ dTau : Rat, 0 ≤ dTau →
      stepRunChecked clex cg adp cfg vr dTau = .ok (stepRunCore clex cg adp cfg vr dTau)) ∧
    (vr.run.status = .active → cancelRunChecked cg adp vr = .ok (cancelRunCore cg adp vr)) ∧
    (vr.run.status ≠ .active →
      (∀ dTau : Rat, 0 ≤ dTau → stepRunChecked clex cg adp cfg vr dTau = .error .invalidState) ∧
      cancelRunChecked cg adp vr = .error .invalidState ∧
      (∀ ch : ChannelHandle, ch.slotId ≠ 0 → ch.runId = vr.run.runId →
        wakeChannelChecked vr (some ch) = .error .invalidState)) ∧
    (wakeChannelChecked vr none = .error .invalidArgument) ∧
    (∀ ch : ChannelHandle, (ch.slotId = 0 ∨ (ch.contextId = vr.run.contextId ∧ ch.runId ≠ vr.run.runId)) →
      wakeChannelChecked vr (some ch) = .error .invalidArgument) ∧
    (vr.run.status = .active → ∀ ch : ChannelHandle, ch.slotId ≠ 0 → ch.contextId = vr.run.contextId → ch.runId = vr.run.runId →
      wakeChannelChecked vr (some ch) =
        if isOpenWakeTarget vr.run ch.slotId then .ok (wakeChannelCore vr ch) else .error .invalidState) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dTau hneg; unfold stepRunChecked; simp [hneg]
  · intro hact dTau hnn; unfold stepRunChecked; simp [Rat.not_lt.mpr hnn, hact]
  · intro hact; unfold cancelRunChecked; simp [hact]
  · intro hterm
    refine ⟨?_, ?_, ?_⟩
    · intro dTau hnn; unfold stepRunChecked; simp [Rat.not_lt.mpr hnn, hterm]
    · unfold cancelRunChecked; simp [hterm]
    · intro ch hslot hrun; unfold wakeChannelChecked; simp [hslot, hrun, hterm]
  · rfl
  · intro ch hbad; unfold wakeChannelChecked
    cases hbad with
    | inl hz => simp [hz]
    | inr hne => simp [hne.1, hne.2]
  · intro hact ch hslot hctx hrun; unfold wakeChannelChecked; simp [hslot, hctx, hrun, hact]
    cases isOpenWakeTarget vr.run ch.slotId <;> rfl

theorem engine_dt_zero_no_decay_or_finite_drain {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (dTau : Rat) (hd0 : dTau ≤ 0) (onlyUnvisited : Bool) (q b : Rat) (hq : 0 ≤ q) :
    vrDecayAllNodes adp cfg vr dTau onlyUnvisited = vr ∧
    sliceQty q 0 (Bandwidth.finite b) = 0 := by
  refine ⟨?_, ?_⟩
  · unfold vrDecayAllNodes decayVisit; simp [hd0]
  · change fmin q (b * 0) = 0
    rw [Rat.mul_zero]
    exact fmin_eq_right (α := Rat) hq

/-- Only a pipe step adds its edge ID to the wave's accumulator. Even with a
    stale positive allowance in the input state, a zero-time wave adds no IDs. -/
theorem vrRunStage2Wave_zero_edges {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus)
    (cfg : RunConfig) (vr : VerifiedRun cg W Locus) (se : List Nat) (fuel bound : Nat) :
    (vrRunStage2Wave clex adp cfg vr 0 se fuel bound).2.2 = se := by
  induction bound generalizing vr fuel with
  | zero => rfl
  | succ bound ih =>
    unfold vrRunStage2Wave
    split
    · rfl
    · cases pickNextStage2Item cg vr.run se with
      | none => rfl
      | some choice =>
        cases choice with
        | intBuf eid => dsimp only; rw [ite_eq_left (Rat.le_refl (a := 0))]
        | outCh cid => exact ih _ _

/-- A zero-duration step from any active Run, including one suspended at its
    activation limit, executes no internal pipe transfer. The complete Stage 2
    wave records no stepped edges and each finite pipe has zero slice capacity.
    Instantaneous routing may still enqueue measure during the step. -/
@[ogmr_prop lifecycle_pipeline 75 "Zero-Time Resumption After Activation Truncation"]
theorem engine_zero_step_no_internal_transfer {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus)
    (cfg : RunConfig) (vr : VerifiedRun cg W Locus) (hactive : vr.run.status = .active) :
    let p := stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr 0) 0
    let wave := vrRunStage2Wave clex adp cfg p.1 0 [] p.2
      (p.1.run.intBufs.length + cg.edges.length + p.2 + 16)
    let after := vrResolveCascade clex adp cfg wave.1 0 wave.2.1
    let flushed := vrFlushPersistentUnhandled adp (match cfg.stepMode with
      | .fixed => after.1
      | .exactSubstep => vrDecayAllNodes adp cfg after.1 0 true)
    let st := vrEmitMaxActDiag adp cfg [] after.2 flushed
    wave.2.2 = [] ∧
    (∀ ib ∈ p.1.run.intBufs, ∀ b, ib.bandwidth = .finite b →
      sliceQty ib.q 0 (clampBandwidth ib.bandwidth) = 0) ∧
    stepRunCore clex cg adp cfg vr 0 =
      vrCheckTerminationAndFlush adp (vrCloseDrainedChannels adp st.1 0 st.2) := by
  dsimp only
  refine ⟨vrRunStage2Wave_zero_edges .., ?_, ?_⟩
  · intro ib hmem b hb
    rw [hb]
    exact (engine_dt_zero_no_decay_or_finite_drain adp cfg vr 0 Rat.le_refl false ib.q
      (clampNonneg b) ((stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr 0) 0).1.inv.2.1.2.1 ib hmem)).2
  · unfold stepRunCore
    rw [ite_eq_right (fun h => h hactive), clampNonneg_of_nonneg Rat.le_refl]
    dsimp only [letIn, stepRunStage2]
    rw [vrRunStage2Wave_zero_edges]
    cases cfg.stepMode <;> rfl

/-- Replace `adp.stepChannel` on all concept channels (`conceptId = some c`) with a pure no-op. -/
def adapterNoConceptStep {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) : Adapter nM nC W Locus :=
  { adp with stepChannel := fun w info => if info.conceptId.isSome then (w, {}) else adp.stepChannel w info }

/-- Helper lemma: `vrFeedHeadToOutCh` never invokes concept `stepChannel` during the immediate
    open phase and leaves `(ledger m).absorbed` unchanged. (The full non-vacuous Stage-2 skip and
    zero-bandwidth `IN` termination theorem lives in `OGMR.Runtime.Engine.GlobalTheorems`.) -/
theorem engine_openClose_skips_concept_step {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts)
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat) :
    let res := vrFeedHeadToOutCh adp vr htok conceptId params topoB tickDt
    let resNoStep := vrFeedHeadToOutCh (adapterNoConceptStep adp) vr htok conceptId params topoB tickDt
    res.world = resNoStep.world ∧
    res.run = resNoStep.run ∧
    ∀ m : Fin nM, (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed := by
  have hEmitEq : ∀ (w : W) (nid : Nat) (chs : List (UnhandledChState nM Locus))
      (m0 : Fin nM) (dt amt : Rat) (loc : Locus) (pk : Option UnhandledKey) (st ctxId rid : Nat),
      emitUnhandled adp w nid chs m0 dt amt loc pk st ctxId rid =
      emitUnhandled (adapterNoConceptStep adp) w nid chs m0 dt amt loc pk st ctxId rid := by
    intro w nid chs m0 dt amt loc pk st ctxId rid
    unfold emitUnhandled adapterNoConceptStep
    split
    · rfl
    · cases pk with
      | none => rfl
      | some key => rfl
  have hAddBufEq : ∀ (w : W) (eid : Nat) (m0 : Fin nM) (sh : Rat) (loc : Locus) (rdt span : Rat) (bs : List (IntBuf nM nCV Locus)),
      addToIntBuf adp w eid m0 sh loc rdt span bs = addToIntBuf (adapterNoConceptStep adp) w eid m0 sh loc rdt span bs := by
    intro w eid m0 sh loc rdt span bs
    induction bs generalizing w with
    | nil => rfl
    | cons ib ibs ih =>
      unfold addToIntBuf; split
      · rfl
      · rw [ih]
  have hRouteEq : ∀ (w : W) (m0 : Fin nM) (loc : Locus) (ic : Bool) (sk : StreamKey) (rdt : Rat)
      (al : List (CoreEdge nCV × Rat)) (bs : List (IntBuf nM nCV Locus)) (ts : List (Token nM nCV Locus))
      (zh : Nat) (rs : Rat) (zr : List (ZeroVisit nCV Locus)) (span : Option Rat) (credit : Bool),
      routeAllocated adp w m0 loc ic sk rdt al bs ts zh rs zr span credit =
      routeAllocated (adapterNoConceptStep adp) w m0 loc ic sk rdt al bs ts zh rs zr span credit := by
    intro w m0 loc ic sk rdt al
    induction al generalizing w with
    | nil => intros; rfl
    | cons p rest ih =>
      intro bs ts zh rs zr span credit; rcases p with ⟨e, sh⟩
      simp only [routeAllocated]; split
      · exact ih w bs ts zh rs zr span credit
      · cases e.bandwidth with
        | infinite => exact ih w bs _ zh rs zr span credit
        | finite _ =>
          rw [hAddBufEq]
          cases addToIntBuf (adapterNoConceptStep adp) w e.edgeId m0 sh loc rdt (arrivalSpan ic rdt span) bs <;> exact ih _ _ _ zh rs zr span credit
  have hPoolEq : ∀ (w : W) (fb : Locus) (ex : Option (Locus × Rat)) (inc : List (Locus × Rat)),
      resolvePoolLocus adp w fb ex inc = resolvePoolLocus (adapterNoConceptStep adp) w fb ex inc := by
    intro w fb ex inc; unfold resolvePoolLocus; rfl
  have hRefillEq : ∀ (w : W) (t : Token nM nCV Locus) (td : Rat) (cs : List (OutChState nM nC nCV Locus)),
      refillOutCh adp w t td cs = refillOutCh (adapterNoConceptStep adp) w t td cs := by
    intro w t td cs; induction cs with
    | nil => rfl
    | cons c cs ih =>
      unfold refillOutCh; split
      · rw [hPoolEq]
      · rw [ih]
  dsimp only
  unfold vrFeedHeadToOutCh
  split
  · rename_i hnil; rcases htok with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · rename_i t ts h
    split
    · simp only [vrDropBlockedOutHead, vrDropHeadUnhandled, hEmitEq, true_and]
      intro m; unfold ledgerUnhandled; split <;> rfl
    have hWR :
        vrFeedHeadToOutChWorldRun adp vr t ts conceptId params topoB tickDt =
        vrFeedHeadToOutChWorldRun (adapterNoConceptStep adp) vr t ts conceptId params topoB tickDt := by
      unfold vrFeedHeadToOutChWorldRun
      have hRef : refillOutCh (adapterNoConceptStep adp) vr.world t tickDt vr.run.outChannels =
                  refillOutCh adp vr.world t tickDt vr.run.outChannels := (hRefillEq _ _ _ _).symm
      rw [hRef]
      cases refillOutCh adp vr.world t tickDt vr.run.outChannels with
      | some _ => rfl
      | none =>
        have hOpenEq : (adapterNoConceptStep adp).openChannel = adp.openChannel := rfl
        have hDiagEq : (adapterNoConceptStep adp).onDiagnostic = adp.onDiagnostic := rfl
        have hCloseEq : (adapterNoConceptStep adp).closeChannel = adp.closeChannel := rfl
        have hPool : resolvePoolLocus (adapterNoConceptStep adp) vr.world t.locus none (tokenWeightedLoci t 1) =
                     resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1) := (hPoolEq _ _ _ _).symm
        dsimp only
        simp only [hPool, hOpenEq, hDiagEq, hCloseEq]
        split
        · simp only [hRouteEq, hEmitEq]
        · rfl
    refine ⟨congrArg Prod.fst hWR, congrArg Prod.snd hWR, ?_⟩
    · intro m
      unfold vrFeedHeadToOutChWorldRun
      dsimp only
      cases refillOutCh adp vr.world t tickDt vr.run.outChannels with
      | some _ => rfl
      | none =>
        dsimp only
        cases (adp.openChannel (resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1)).1
          { channel := mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId, direction := .out
          , measureId := t.measureId, conceptId := some conceptId
          , params := params, topologyBandwidth := topoB
          , locus := (resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1)).2
          , sourceTag := vr.run.sourceTag }).2.shouldClose with
        | false => rfl
        | true =>
          simp only [↓reduceIte, ledgerUnhandled]
          by_cases hm : m = t.measureId <;> simp [hm]

theorem engine_inZeroBandwidth_immediate_close {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (hnot : vr.run.inEntriesOpened = false)
    (hzero : ∀ (w : W) (info : ChannelOpenInfo nM nC Locus), info.direction = .inp →
      clampBandwidth (adp.openChannel w info).2.effectiveB = .finite 0) :
    ∀ c ∈ (vrEnsureInEntriesOpened adp vr).run.inChannels, c.closed = true := by
  unfold vrEnsureInEntriesOpened
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  have hfold : ∀ (es : List (InEntryDef nM nCV)) (acc : W × List (InChState nM nCV Locus) × Nat),
      (∀ c ∈ acc.2.1, c.closed = true) →
      ∀ c ∈ (es.foldl (fun (a : W × List (InChState nM nCV Locus) × Nat) p =>
        let cid := a.2.2
        let chHandle := mkCh vr.run.contextId vr.run.runId cid
        let openInfo : ChannelOpenInfo nM nC Locus :=
          { channel := chHandle, direction := .inp
          , measureId := p.measure, conceptId := none, params := []
          , topologyBandwidth := p.topoB, locus := vr.run.initLocus, sourceTag := vr.run.sourceTag }
        let (w1raw, rep) := adp.openChannel a.1 openInfo
        let w1 := match rep.effectiveB with
          | .finite b => if b < 0 then adp.onDiagnostic w1raw { code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 } else w1raw
          | .infinite => w1raw
        let effB := clampBandwidth rep.effectiveB
        let loc1 := rep.newLocus.getD vr.run.initLocus
        let closed0 := rep.shouldClose || decide (effB = .finite 0)
        let w2 := if closed0 then adp.closeChannel w1
          { channel := chHandle, direction := .inp, measureId := p.measure
          , conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr.run.sourceTag } else w1
        let ch : InChState nM nCV Locus :=
          { channelId := cid, targetNode := p.targetNode, measureId := p.measure
          , effB := effB, locus := loc1, closed := closed0 }
        (w2, a.2.1 ++ [ch], cid + 1)) acc).2.1, c.closed = true := by
    intro es; induction es with
    | nil => intro acc hacc; exact hacc
    | cons p ps ih =>
      intro acc hacc; simp only [List.foldl_cons]
      apply ih
      intro c hc
      rw [List.mem_append, List.mem_singleton] at hc
      cases hc with
      | inl hm => exact hacc c hm
      | inr heq =>
        rw [heq]; dsimp only
        have hz := hzero acc.1
          { channel := mkCh vr.run.contextId vr.run.runId acc.2.2, direction := .inp
          , measureId := p.measure, conceptId := none, params := []
          , topologyBandwidth := p.topoB, locus := vr.run.initLocus, sourceTag := vr.run.sourceTag } rfl
        simp [hz]
  exact hfold cg.inEntries (vr.world, [], vr.run.nextChannelId) (fun _ h => by cases h)

end OGMR
