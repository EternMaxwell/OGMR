import OGMR.Runtime.Engine.Theorems
import OGMR.Theory.ContinuousFlow
import OGMR.Spec.Attr

/-!
  # OGMR.Runtime.Engine.GlobalTheorems — End-to-End Engine Proofs

  Machine-checked universal theorems over the complete executable OGMR runtime engine (`stepRunCore`,
  `runStepsCore`, `vrFeedHeadToOutCh`, `vrEnsureInEntriesOpened`, `bisectLifCrossing`, and diagnostics):
  1. End-to-end Global Thermodynamic Lyapunov Bound on `stepRunCore` / `runStepsCore`, directly
     connecting `CompiledLexicon` no-arbitrage valuation (`bf`) to `OGMR.Theory.continuous_global_lyapunov_bound`;
  2. Non-vacuous Immediate Close on `OUT(concept)` Open (including Stage-2 skip) & Zero-Bandwidth `IN`
     Immediate Closure + full `stepRunCore` zero-zombie termination (`runtimeLifecycle 70`);
  3. `UnhandledNonneg` inductive invariant across `stepRunCore` and exact `u.pendingAmt = 0` flush;
  4. Universal `bisectLifCrossing` interval bounds `[0, clampNonneg dTau]` and exact zero-leak crossing;
  5. Universal exact firing theorems for all 5 `DiagnosticCode`s with exact `(reported, clamped)` payloads.
-/

namespace OGMR
open scoped FieldOps

private theorem foldl_preserves {α β : Type} (P : α → Prop) (f : α → β → α)
    (hf : ∀ a b, P a → P (f a b)) : ∀ (l : List β) (a : α), P a → P (l.foldl f a) := by
  intro l; induction l with
  | nil => intro a h; exact h
  | cons x xs ih => intro a h; exact ih (f a x) (hf a x h)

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
  have hrate_eq : clampNonneg e.rate = e.rate := by
    unfold clampNonneg; simp [Rat.not_lt.mpr hrate_nn]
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
  have hstep : e.rate * V e.v ≤ (1 - e.loss) * V e.u := by
    have h1 := add_le_add_right (α := Rat) (-(e.loss * V e.u)) hve
    have h1' : e.rate * V e.v ≤ V e.u - e.loss * V e.u := by
      change (e.loss * V e.u + e.rate * V e.v) + -(e.loss * V e.u) ≤ V e.u + -(e.loss * V e.u) at h1
      rw [Rat.add_comm (e.loss * V e.u), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1
      rwa [Rat.sub_eq_add_neg]
    have h2 : (1 - e.loss) * V e.u = V e.u - e.loss * V e.u := by
      change ((1 : Rat) ⊟ e.loss) ⊠ V e.u = V e.u ⊟ (e.loss ⊠ V e.u)
      rw [sub_mul (α := Rat)]; change 1 * V e.u - e.loss * V e.u = V e.u - e.loss * V e.u
      rw [Rat.one_mul]
    rwa [h2]
  have hdelta : V e.v * (e.rate * mu) ≤ V e.u * ((1 - e.loss) * mu) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hstep hmu
    have hl : V e.v * (e.rate * mu) = (e.rate * V e.v) * mu := by
      rw [← Rat.mul_assoc, Rat.mul_comm (V e.v) e.rate]
    have hr : V e.u * ((1 - e.loss) * mu) = ((1 - e.loss) * V e.u) * mu := by
      rw [← Rat.mul_assoc, Rat.mul_comm (V e.u) (1 - e.loss)]
    rw [hl, hr]; exact hm
  exact add_le_add (α := Rat) hlyap hdelta

private theorem ledgerInflow_conv_eq {nM : Nat} (L : Fin nM → MeasureLedger Rat) (m0 : Fin nM) (s : Rat) :
    ∀ m, (ledgerInflow L m0 s m).convIn = (L m).convIn ∧ (ledgerInflow L m0 s m).convOut = (L m).convOut := by
  intro m; unfold ledgerInflow; split <;> exact ⟨rfl, rfl⟩

private theorem ledgerUnhandled_conv_eq {nM : Nat} (L : Fin nM → MeasureLedger Rat) (m0 : Fin nM) (d : Rat) :
    ∀ m, (ledgerUnhandled L m0 d m).convIn = (L m).convIn ∧ (ledgerUnhandled L m0 d m).convOut = (L m).convOut := by
  intro m; unfold ledgerUnhandled; split <;> exact ⟨rfl, rfl⟩

private theorem ledgerWorldSettle_conv_eq {nM : Nat} (L : Fin nM → MeasureLedger Rat) (m0 : Fin nM) (c u : Rat) :
    ∀ m, (ledgerWorldSettle L m0 c u m).convIn = (L m).convIn ∧ (ledgerWorldSettle L m0 c u m).convOut = (L m).convOut := by
  intro m; unfold ledgerWorldSettle; split <;> exact ⟨rfl, rfl⟩

private theorem vrAccumulateHeadToNode_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (dm : DecayModel) (vr : VerifiedRun cg W Locus) (g : Rat) (htok) :
    ∀ m, ((vrAccumulateHeadToNode adp dm vr g htok).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrAccumulateHeadToNode adp dm vr g htok).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrAccumulateHeadToNode; split
  · rename_i hnil; rcases htok with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
  · exact ledgerUnhandled_conv_eq _ _ _ m

private theorem vrLeakNode_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (v : Fin nCV) (d dt : Rat) (p : Bool) :
    ∀ m, ((vrLeakNode adp vr v d dt p).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrLeakNode adp vr v d dt p).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrLeakNode; dsimp only; split
  · exact ⟨rfl, rfl⟩
  · exact ledgerUnhandled_conv_eq _ _ _ m

private theorem vrFireFromNode_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (v : Fin nCV) (th dt : Rat)
    (loc : Locus) (es : List (CoreEdge nCV)) (h) :
    ∀ m, ((vrFireFromNode adp vr v th dt loc es h).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrFireFromNode adp vr v th dt loc es h).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrFireFromNode; exact ledgerUnhandled_conv_eq _ _ _ m

private theorem vrFireWhileReady_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (v : Fin nCV) (th dt : Rat) (fl : Nat) (cur : VerifiedRun cg W Locus) :
    ∀ m, ((vrFireWhileReady adp v th dt cur fl).1.run.ledger m).convIn = (cur.run.ledger m).convIn ∧
         ((vrFireWhileReady adp v th dt cur fl).1.run.ledger m).convOut = (cur.run.ledger m).convOut := by
  induction fl generalizing cur with
  | zero => intro m; exact ⟨rfl, rfl⟩
  | succ fl' ih =>
    intro m; unfold vrFireWhileReady; split
    · rename_i hready
      let next := vrFireFromNode adp cur v th dt ((cur.run.nodeLocus v).getD cur.run.initLocus) (coreOutEdges cg v) ⟨Rat.le_of_lt hready.1, hready.2⟩
      have h1 := ih next m
      have h2 := vrFireFromNode_conv_eq adp cur v th dt ((cur.run.nodeLocus v).getD cur.run.initLocus) (coreOutEdges cg v) ⟨Rat.le_of_lt hready.1, hready.2⟩ m
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · exact ⟨rfl, rfl⟩

private theorem vrRouteHeadInternal_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dt qEps : Rat) (htok) :
    ∀ m, ((vrRouteHeadInternal adp vr dt qEps htok).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrRouteHeadInternal adp vr dt qEps htok).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrRouteHeadInternal; split
  · rename_i hnil; rcases htok with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · dsimp only; split <;> exact ledgerUnhandled_conv_eq _ _ _ m

private theorem vrFeedHeadToOutCh_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (htok) (cId : Fin nC)
    (ps : List Rat) (tb : Bandwidth Rat) (tdt : Rat) :
    ∀ m, ((vrFeedHeadToOutCh adp vr htok cId ps tb tdt).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrFeedHeadToOutCh adp vr htok cId ps tb tdt).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrFeedHeadToOutCh; split
  · rename_i hnil; rcases htok with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · unfold vrFeedHeadToOutChWorldRun; dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ledgerUnhandled_conv_eq _ _ _ m
      · exact ⟨rfl, rfl⟩

private theorem vrSettleOutChAt_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (cid : Nat) (dt : Rat)
    (fc wz : Bool) (crd : Rat) :
    ∀ m, ((vrSettleOutChAt adp vr cid dt fc wz crd).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrSettleOutChAt adp vr cid dt fc wz crd).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrSettleOutChAt; split
  · exact ⟨rfl, rfl⟩
  · unfold vrSettleOutChWorldRun; dsimp only [letIn]
    exact ledgerWorldSettle_conv_eq _ _ _ _ m

private theorem vrDecaySingleLifNode_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (v : Fin nCV) (th gm tau tdt : Rat) :
    ∀ m, ((vrDecaySingleLifNode adp cfg vr v th gm tau tdt).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrDecaySingleLifNode adp cfg vr v th gm tau tdt).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrDecaySingleLifNode; dsimp only; split
  · exact ⟨rfl, rfl⟩
  · split
    · exact vrLeakNode_conv_eq _ _ _ _ _ _ m
    · exact ⟨rfl, rfl⟩

private theorem vrSplitHeadToken_ledger_unhandled_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (a1 t0 r2 : Rat) (ht) :
    (vrSplitHeadToken vr a1 t0 r2 ht).run.ledger = vr.run.ledger ∧
    (vrSplitHeadToken vr a1 t0 r2 ht).run.unhandledChs = vr.run.unhandledChs := by
  unfold vrSplitHeadToken; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · exact ⟨rfl, rfl⟩

private theorem vrSplitHeadToken_preserves_lyapunov {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (V : Fin nM → Rat) (vr : VerifiedRun cg W Locus) (a1 t0 r2 : Rat) (ht)
    (h : LedgerLyapunov V vr.run.ledger) :
    LedgerLyapunov V (vrSplitHeadToken vr a1 t0 r2 ht).run.ledger := by
  rw [(vrSplitHeadToken_ledger_unhandled_eq vr a1 t0 r2 ht).1]; exact h

private theorem vrDecaySingleLifNode_preserves_lyapunov {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (V : Fin nM → Rat) (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (v : Fin nCV) (th gm tau tdt : Rat) (h : LedgerLyapunov V vr.run.ledger) :
    LedgerLyapunov V (vrDecaySingleLifNode adp cfg vr v th gm tau tdt).run.ledger :=
  ledgerLyapunov_of_conv_eq (vrDecaySingleLifNode_conv_eq adp cfg vr v th gm tau tdt) h

private theorem vrAccumulateHeadToNode_preserves_lyapunov {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (V : Fin nM → Rat) (adp : Adapter nM nC W Locus) (dm : DecayModel) (vr : VerifiedRun cg W Locus)
    (g : Rat) (htok) (h : LedgerLyapunov V vr.run.ledger) :
    LedgerLyapunov V (vrAccumulateHeadToNode adp dm vr g htok).run.ledger :=
  ledgerLyapunov_of_conv_eq (vrAccumulateHeadToNode_conv_eq adp dm vr g htok) h

private theorem vrFireWhileReady_preserves_lyapunov {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (V : Fin nM → Rat) (adp : Adapter nM nC W Locus) (v : Fin nCV) (th dt : Rat) (fl : Nat)
    (cur : VerifiedRun cg W Locus) (h : LedgerLyapunov V cur.run.ledger) :
    LedgerLyapunov V (vrFireWhileReady adp v th dt cur fl).1.run.ledger :=
  ledgerLyapunov_of_conv_eq (vrFireWhileReady_conv_eq adp v th dt fl cur) h

private theorem vrDecayAllNodes_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (dt : Rat) (ur : Bool) :
    ∀ m, ((vrDecayAllNodes adp cfg vr dt ur).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrDecayAllNodes adp cfg vr dt ur).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrDecayAllNodes; split
  · exact ⟨rfl, rfl⟩
  · dsimp only
    apply foldl_preserves (fun (c : VerifiedRun cg W Locus) => ((c.run.ledger m).convIn = (vr.run.ledger m).convIn) ∧ ((c.run.ledger m).convOut = (vr.run.ledger m).convOut))
    · intro cur v hcur
      by_cases heff : (if ur then clampNonneg (dt - cur.run.nodeDecayedDt v) else dt) ≤ 0
      · simp only [heff, ↓reduceIte]; exact hcur
      · simp only [heff, ↓reduceIte]
        cases cg.nodes v with
        | router _ => exact hcur
        | worldOut _ _ _ _ => exact hcur
        | lif _ theta gamma =>
          dsimp only; split
          · refine ⟨(vrLeakNode_conv_eq adp cur v _ _ true m).1.trans hcur.1,
                    (vrLeakNode_conv_eq adp cur v _ _ true m).2.trans hcur.2⟩
          · exact hcur
    · exact ⟨rfl, rfl⟩

private theorem vrStepInChannels_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dt : Rat) :
    ∀ m, ((vrStepInChannels adp vr dt).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrStepInChannels adp vr dt).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrStepInChannels; dsimp only
  apply foldl_preserves (fun (c : VerifiedRun cg W Locus) => ((c.run.ledger m).convIn = (vr.run.ledger m).convIn) ∧ ((c.run.ledger m).convOut = (vr.run.ledger m).convOut))
  · intro cur cid hcur
    cases cur.run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true)) with
    | none => exact hcur
    | some ch =>
      dsimp only
      cases ch.effB with
      | infinite =>
        dsimp only; split
        · refine ⟨(ledgerInflow_conv_eq cur.run.ledger ch.measureId _ m).1.trans hcur.1,
                  (ledgerInflow_conv_eq cur.run.ledger ch.measureId _ m).2.trans hcur.2⟩
        · exact hcur
      | finite b =>
        dsimp only
        by_cases hcap : b * clampNonneg dt > 0
        · simp only [hcap, ↓reduceIte]; split
          · refine ⟨(ledgerInflow_conv_eq cur.run.ledger ch.measureId _ m).1.trans hcur.1,
                    (ledgerInflow_conv_eq cur.run.ledger ch.measureId _ m).2.trans hcur.2⟩
          · exact hcur
        · simp only [hcap, ↓reduceIte]; split
          · refine ⟨(ledgerInflow_conv_eq cur.run.ledger ch.measureId _ m).1.trans hcur.1,
                    (ledgerInflow_conv_eq cur.run.ledger ch.measureId _ m).2.trans hcur.2⟩
          · exact hcur
  · exact ⟨rfl, rfl⟩

private theorem vrConvertHeadAlong_preserves_lyapunov {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (route : List (ConvEdge nM Rat))
    (hmem : ∀ e ∈ route, e ∈ clex.lexicon.converts)
    (vr : VerifiedRun cg W Locus) (dTau : Rat)
    (hlyap : LedgerLyapunov (bf clex.lexicon.converts nM) vr.run.ledger) :
    LedgerLyapunov (bf clex.lexicon.converts nM) (vrConvertHeadAlong adp vr route dTau).run.ledger := by
  have hvl := clex.valid
  unfold validateLexicon at hvl
  simp only [Bool.and_eq_true] at hvl
  have hvs := validateConversions_sound clex.lexicon.converts hvl.1.2
  have hval : IsValidValuation clex.lexicon.converts (bf clex.lexicon.converts nM) := ⟨hvs.2.1, hvs.2.2⟩
  induction route generalizing vr with
  | nil => exact hlyap
  | cons e es ih =>
    unfold vrConvertHeadAlong; split
    · exact hlyap
    · rename_i t ts htok
      split
      · rename_i hmu
        apply ih (fun e' hm' => hmem e' (List.Mem.tail _ hm'))
        unfold vrConvertHeadHop; split
        · rename_i hnil; rw [hnil] at htok; cases htok
        · rename_i t' ts' htok'
          have ht0 : (0 : Rat) ≤ t'.amount := vr.inv.2.1.2.2.2.1 t' (by rw [htok']; exact List.Mem.head _)
          exact ledgerConvertHop_preserves_lyapunov hvs.1 hval (hmem e (List.Mem.head _)) vr.run.ledger t'.amount ht0 hlyap
      · exact hlyap

private theorem walkEdges_mem {nM : Nat} {edges : List (ConvEdge nM Rat)} {u v : Fin nM}
    (w : Walk edges u v) : ∀ e ∈ walkEdges w, e ∈ edges := by
  induction w with
  | nil _ => intro _ h; cases h
  | cons e he _ _ rest ih =>
    intro e' he'
    cases he' with
    | head => exact he
    | tail _ hm => exact ih e' hm

private theorem vrResolveCascade_preserves_lyapunov {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (tdt : Rat) :
    ∀ (fl : Nat) (cur : VerifiedRun cg W Locus),
      LedgerLyapunov (bf clex.lexicon.converts nM) cur.run.ledger →
      LedgerLyapunov (bf clex.lexicon.converts nM) (vrResolveCascade clex adp cfg cur tdt fl).1.run.ledger := by
  intro fl
  induction fl using Nat.strongRecOn with
  | ind fl ih =>
    intro cur hlyap
    cases fl with
    | zero => unfold vrResolveCascade; exact hlyap
    | succ fl' =>
      unfold vrResolveCascade; dsimp only
      have hP : LedgerLyapunov (bf clex.lexicon.converts nM) (vrPromotePassThrough cg cur).run.ledger := by
        unfold vrPromotePassThrough; split <;> exact hlyap
      split
      · split
        · exact hP
        · split
          · split
            · exact ih fl' (Nat.lt_succ_self _) _ (ledgerLyapunov_of_conv_eq (vrFireFromNode_conv_eq adp _ _ _ _ _ _ _) hP)
            · exact hP
          · exact hP
      · rename_i t ts htok
        split
        · cases hrt : clex.routes t.measureId (cg.nodes t.targetNode).measure with
          | none =>
            exact ih fl' (Nat.lt_succ_self _) _ (ledgerLyapunov_of_conv_eq (ledgerUnhandled_conv_eq _ _ _) hP)
          | some route =>
            have hrt_apsp : compileApsp clex.lexicon.converts t.measureId (cg.nodes t.targetNode).measure = some route := by
              rw [← clex.routes_eq]; exact hrt
            rcases compileApsp_sound clex.lexicon.converts _ _ route hrt_apsp with ⟨w, hw⟩
            have hmem : ∀ e ∈ route.edges, e ∈ clex.lexicon.converts := by
              rw [← hw]; exact walkEdges_mem w
            exact ih fl' (Nat.lt_succ_self _) _ (vrConvertHeadAlong_preserves_lyapunov clex adp route.edges hmem _ _ hP)
        · split
          · exact ih fl' (Nat.lt_succ_self _) _ (ledgerLyapunov_of_conv_eq (vrRouteHeadInternal_conv_eq adp _ _ _ _) hP)
          · cases cfg.stepMode with
            | fixed =>
              exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                (vrFireWhileReady_preserves_lyapunov _ adp _ _ _ _ _
                  (vrAccumulateHeadToNode_preserves_lyapunov _ adp _ _ _ _ hP))
            | exactSubstep =>
              have hite : ∀ {α : Type} (P : α → Prop) (c : Prop) [Decidable c] (a b : α),
                  P a → P b → P (if c then a else b) := by
                intro α P c _ a b ha hb; by_cases hc : c <;> simp [hc, ha, hb]
              dsimp only
              apply hite (fun (x : VerifiedRun cg W Locus × Nat) => LedgerLyapunov (bf clex.lexicon.converts nM) x.1.run.ledger)
              · exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                  (vrFireWhileReady_preserves_lyapunov _ adp _ _ _ _ _ hP)
              · split
                · exact ih fl' (Nat.lt_succ_self _) _
                    (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt hP)
                · split
                  · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => LedgerLyapunov (bf clex.lexicon.converts nM) x.1.run.ledger)
                    · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => LedgerLyapunov (bf clex.lexicon.converts nM) x.1.run.ledger)
                      · split
                        · exact ih fl' (Nat.lt_succ_self _) _
                            (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt
                              (vrSplitHeadToken_preserves_lyapunov _ _ _ _ _ _
                                (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt hP)))
                        · split
                          · exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                              (vrFireWhileReady_preserves_lyapunov _ adp _ _ _ _ _
                                (vrAccumulateHeadToNode_preserves_lyapunov _ adp _ _ _ _
                                  (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt
                                    (vrSplitHeadToken_preserves_lyapunov _ _ _ _ _ _
                                      (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt hP)))))
                          · exact ih fl' (Nat.lt_succ_self _) _
                              (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt
                                (vrSplitHeadToken_preserves_lyapunov _ _ _ _ _ _
                                  (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt hP)))
                      · split
                        · exact ih fl' (Nat.lt_succ_self _) _
                            (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt
                              (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt hP))
                        · split
                          · exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                              (vrFireWhileReady_preserves_lyapunov _ adp _ _ _ _ _
                                (vrAccumulateHeadToNode_preserves_lyapunov _ adp _ _ _ _
                                  (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt
                                    (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt hP))))
                          · exact ih fl' (Nat.lt_succ_self _) _
                              (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt
                                (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt hP))
                    · exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                        (vrFireWhileReady_preserves_lyapunov _ adp _ _ _ _ _
                          (vrAccumulateHeadToNode_preserves_lyapunov _ adp _ _ _ _
                            (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt hP)))
                  · exact ih fl' (Nat.lt_succ_self _) _
                      (vrDecaySingleLifNode_preserves_lyapunov _ adp cfg _ _ _ _ _ tdt hP)
          · split
            · exact ih fl' (Nat.lt_succ_self _) _ (ledgerLyapunov_of_conv_eq (ledgerUnhandled_conv_eq _ _ _) hP)
            · exact ih fl' (Nat.lt_succ_self _) _ (ledgerLyapunov_of_conv_eq (vrFeedHeadToOutCh_conv_eq adp _ _ _ _ _ _) hP)

private theorem vrRunStage2Wave_preserves_lyapunov {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (wf : Nat)
    (cur : VerifiedRun cg W Locus) (tdt : Rat) (se : List Nat) (fl : Nat)
    (hlyap : LedgerLyapunov (bf clex.lexicon.converts nM) cur.run.ledger) :
    LedgerLyapunov (bf clex.lexicon.converts nM) (vrRunStage2Wave clex adp cfg cur tdt se fl wf).1.run.ledger := by
  induction wf generalizing cur se fl with
  | zero => exact hlyap
  | succ wf ih =>
    unfold vrRunStage2Wave; split
    · exact hlyap
    · cases pickNextStage2Item cg cur.run se with
      | none => exact hlyap
      | some choice =>
        cases choice with
        | intBuf eid =>
          exact ih _ _ _ (vrResolveCascade_preserves_lyapunov clex adp cfg tdt fl _ hlyap)
        | outCh cid =>
          exact ih _ _ _ (vrResolveCascade_preserves_lyapunov clex adp cfg tdt (fl - 1) _
            (ledgerLyapunov_of_conv_eq (vrSettleOutChAt_conv_eq adp cur cid _ false false _) hlyap))

private theorem foldSettleOutCh_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (ids : List Nat) (cur : VerifiedRun cg W Locus)
    (dt0 : Rat) (fc wz : Bool) (crd : Rat) :
    ∀ m, ((ids.foldl (fun c1 cid => vrSettleOutChAt adp c1 cid dt0 fc wz crd) cur).run.ledger m).convIn = (cur.run.ledger m).convIn ∧
         ((ids.foldl (fun c1 cid => vrSettleOutChAt adp c1 cid dt0 fc wz crd) cur).run.ledger m).convOut = (cur.run.ledger m).convOut := by
  induction ids generalizing cur with
  | nil => intro m; exact ⟨rfl, rfl⟩
  | cons cid ids ih =>
    intro m; simp only [List.foldl_cons]
    have h1 := ih (vrSettleOutChAt adp cur cid dt0 fc wz crd) m
    have h2 := vrSettleOutChAt_conv_eq adp cur cid dt0 fc wz crd m
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem vrCheckTerminationAndFlush_conv_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    ∀ m, ((vrCheckTerminationAndFlush adp vr).run.ledger m).convIn = (vr.run.ledger m).convIn ∧
         ((vrCheckTerminationAndFlush adp vr).run.ledger m).convOut = (vr.run.ledger m).convOut := by
  intro m; unfold vrCheckTerminationAndFlush; dsimp only; split
  · exact ⟨rfl, rfl⟩
  · let flushFn : VerifiedRun cg W Locus → Fin nCV → VerifiedRun cg W Locus := fun c v =>
      let acc := c.run.nodeAcc v
      if acc > 0 then vrLeakNode adp c v acc 0 false else c
    have hstep : ∀ (cur : VerifiedRun cg W Locus) (v : Fin nCV) (m0 : Fin nM),
        ((flushFn cur v).run.ledger m0).convIn = (cur.run.ledger m0).convIn ∧
        ((flushFn cur v).run.ledger m0).convOut = (cur.run.ledger m0).convOut := by
      intro cur v m0; dsimp only [flushFn]; split
      · exact vrLeakNode_conv_eq adp cur v _ 0 false m0
      · exact ⟨rfl, rfl⟩
    have hfold : ∀ (vs : List (Fin nCV)) (cur : VerifiedRun cg W Locus) (m0 : Fin nM),
        ((vs.foldl flushFn cur).run.ledger m0).convIn = (cur.run.ledger m0).convIn ∧
        ((vs.foldl flushFn cur).run.ledger m0).convOut = (cur.run.ledger m0).convOut := by
      intro vs; induction vs with
      | nil => intro cur m0; exact ⟨rfl, rfl⟩
      | cons v vs ih =>
        intro cur m0; simp only [List.foldl_cons]
        have h1 := ih (flushFn cur v) m0
        have h2 := hstep cur v m0
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    exact hfold (List.finRange nCV) vr m

theorem engine_stepRunCore_preserves_lyapunov {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat)
    (hlyap : LedgerLyapunov (bf clex.lexicon.converts nM) vr.run.ledger) :
    LedgerLyapunov (bf clex.lexicon.converts nM) (stepRunCore clex cg adp cfg vr dTau).run.ledger := by
  unfold stepRunCore
  split
  · exact hlyap
  · dsimp only [letIn]
    have h0 : LedgerLyapunov (bf clex.lexicon.converts nM) (stepRunStage0 clex adp cfg vr (clampNonneg dTau)).1.run.ledger := by
      unfold stepRunStage0
      apply vrResolveCascade_preserves_lyapunov
      apply ledgerLyapunov_of_conv_eq (foldSettleOutCh_conv_eq adp _ _ 0 false true _)
      unfold vrWakeInChannels
      have hWakeIn : ∀ (ids : List Nat) (cur : VerifiedRun cg W Locus),
          LedgerLyapunov (bf clex.lexicon.converts nM) cur.run.ledger →
          LedgerLyapunov (bf clex.lexicon.converts nM)
            (ids.foldl (fun c cid =>
              match c.run.inChannels.find? (fun x => x.channelId = cid ∧ !x.closed) with
              | none => c
              | some ch =>
                let chHandle := mkCh c.run.runId ch.channelId
                let (w1raw, rep) := adp.stepChannel c.world
                  { channel := chHandle, direction := .inp, measureId := ch.measureId
                  , conceptId := none, params := [], dTau := 0, budget := .finite 0
                  , locus := ch.locus, sourceTag := c.run.sourceTag }
                let w1 := if rep.amount ≠ 0 then adp.onDiagnostic w1raw { code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := 0 } else w1raw
                let loc1 := rep.newLocus.getD ch.locus
                let isClosing := rep.shouldClose
                let w2 := if isClosing then adp.closeChannel w1
                  { channel := chHandle, direction := .inp, measureId := ch.measureId
                  , conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := c.run.sourceTag } else w1
                let r' : RunState nM nC nCV Locus :=
                  { c.run with inChannels := c.run.inChannels.map (fun x =>
                      if x.channelId = cid then { x with locus := loc1, closed := isClosing, woken := false } else x) }
                { world := w2, run := r'
                , inv := ⟨c.inv.1, c.inv.2.1, c.inv.2.2.1,
                          channelIdInv_of_same_ids c.run r' rfl
                            (by dsimp only [r']; rw [List.map_map]; apply List.map_congr_left; intro x _; dsimp only [Function.comp]; split <;> rfl)
                            rfl rfl c.inv.2.2.2⟩ }) cur).run.ledger := by
        intro ids; induction ids with
        | nil => intro cur h; exact h
        | cons cid ids ih =>
          intro cur h; simp only [List.foldl_cons]
          apply ih; cases cur.run.inChannels.find? (fun x => x.channelId = cid ∧ !x.closed) with
          | none => exact h
          | some _ => exact h
      have hOpen : LedgerLyapunov (bf clex.lexicon.converts nM) (vrEnsureInEntriesOpened adp vr).run.ledger := by
        unfold vrEnsureInEntriesOpened; split <;> exact hlyap
      exact hWakeIn _ _ hOpen
    have h1 : LedgerLyapunov (bf clex.lexicon.converts nM)
        (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).1.run.ledger := by
      unfold stepRunStage1
      cases cfg.stepMode with
      | fixed =>
        exact vrResolveCascade_preserves_lyapunov clex adp cfg _ _ _
          (ledgerLyapunov_of_conv_eq (vrDecayAllNodes_conv_eq adp cfg _ _ false)
            (ledgerLyapunov_of_conv_eq (vrStepInChannels_conv_eq adp _ _) h0))
      | exactSubstep =>
        exact vrResolveCascade_preserves_lyapunov clex adp cfg _ _ _
          (ledgerLyapunov_of_conv_eq (vrStepInChannels_conv_eq adp _ _) h0)
    have h2 : LedgerLyapunov (bf clex.lexicon.converts nM)
        (stepRunStage2 clex adp cfg
          (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau))
          (clampNonneg dTau)).1.run.ledger := by
      unfold stepRunStage2; dsimp only
      have hEmit : ∀ se ff (vraw : VerifiedRun cg W Locus),
          LedgerLyapunov (bf clex.lexicon.converts nM) vraw.run.ledger →
          LedgerLyapunov (bf clex.lexicon.converts nM) (vrEmitMaxActDiag adp cfg se ff vraw).1.run.ledger := by
        intro se ff vraw hv; unfold vrEmitMaxActDiag; dsimp only; split <;> exact hv
      have hWave := vrRunStage2Wave_preserves_lyapunov clex adp cfg
        ((stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).1.run.intBufs.length +
         cg.edges.length +
         (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).2 + 16)
        (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).1
        (clampNonneg dTau) []
        (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).2
        h1
      generalize hW : vrRunStage2Wave clex adp cfg _ (clampNonneg dTau) [] _ _ = wRes at hWave ⊢
      rcases wRes with ⟨vr5, fuel3, se⟩
      dsimp only at hWave ⊢
      have hCas := vrResolveCascade_preserves_lyapunov clex adp cfg (clampNonneg dTau) fuel3 vr5 hWave
      generalize hC : vrResolveCascade clex adp cfg vr5 (clampNonneg dTau) fuel3 = cRes at hCas ⊢
      rcases cRes with ⟨vr6a, fuelFinal⟩
      dsimp only at hCas ⊢
      apply hEmit
      cases cfg.stepMode with
      | fixed => exact hCas
      | exactSubstep =>
        exact ledgerLyapunov_of_conv_eq (vrDecayAllNodes_conv_eq adp cfg vr6a (clampNonneg dTau) true) hCas
    apply ledgerLyapunov_of_conv_eq (vrCheckTerminationAndFlush_conv_eq adp _)
    unfold vrCloseDrainedChannels; dsimp only
    exact ledgerLyapunov_of_conv_eq (foldSettleOutCh_conv_eq adp _ _ 0 true false 0) h2

theorem engine_runStepsCore_preserves_lyapunov {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (sched : List ((W → W) × List ChannelHandle × Rat))
    (hlyap : LedgerLyapunov (bf clex.lexicon.converts nM) vr.run.ledger) :
    LedgerLyapunov (bf clex.lexicon.converts nM) (runStepsCore clex cg adp cfg vr sched).run.ledger := by
  induction sched generalizing vr with
  | nil => exact hlyap
  | cons item rest ih =>
    rcases item with ⟨worldMut, wakes, dt⟩
    unfold runStepsCore; dsimp only
    apply ih
    apply engine_stepRunCore_preserves_lyapunov
    have hw : ∀ (ws : List ChannelHandle) (cur : VerifiedRun cg W Locus),
        LedgerLyapunov (bf clex.lexicon.converts nM) cur.run.ledger →
        LedgerLyapunov (bf clex.lexicon.converts nM) (ws.foldl (fun c ch => wakeChannelCore c ch) cur).run.ledger := by
      intro ws; induction ws with
      | nil => intro cur h; exact h
      | cons ch ws ihw =>
        intro cur h; simp only [List.foldl_cons]
        apply ihw; unfold wakeChannelCore; split <;> exact h
    exact hw wakes _ hlyap

/-- End-to-End Global Thermodynamic Lyapunov Bound on the executable OGMR engine:
For **every** compiled Lexicon `clex`, **every** lowered Core IR graph `cg`, **every** World $W$,
**every** (even adversarial) Adapter `adp`, **every** `RunConfig`, and **every** finite multi-tick
execution schedule (and therefore every prefix by reapplication), the Lexicon's strictly positive
Bellman-Ford valuation $V : M \to \mathbb{Q}_{>0}$ enforces the universal global Lyapunov inequality
at the resulting final state against the derived physical `held`:

$$\sum_{m \in M} V(m)\,\Big(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m)\Big) \;\le\; \sum_{m \in M} V(m)\,\text{inflow}(m)$$

directly instantiating Tier 0's `OGMR.Theory.continuous_global_lyapunov_bound` on the executable runtime. -/
@[ogmr_spec runtimeLifecycle 25 "End-to-End Engine Global Thermodynamic Lyapunov Bound"]
theorem engine_runStepsCore_global_lyapunov_bound {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (sched : List ((W → W) × List ChannelHandle × Rat)) :
    let V := bf clex.lexicon.converts nM
    let r := (runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) sched).run
    (∀ m : Fin nM, (0 : Rat) < V m) ∧
    OGMR.Theory.sumFin (fun m => V m * (((r.ledger m).absorbed + physicalHeld cg r m) + (r.ledger m).unhandled)) ≤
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
      , diss     := fun m _ => (vrFinal.run.ledger m).unhandled
      , balanced := fun m _ _ => by
          have hb := vrFinal.inv.1 m
          unfold LedgerBalanced at hb
          exact hb }
    exact OGMR.Theory.continuous_global_lyapunov_bound bal (bf clex.lexicon.converts nM) 0 Rat.le_refl hlyap

/-! ## 2. Non-Vacuous Immediate Close on Open (Full Stage-2 Skip) & Zero-Bandwidth IN Closure -/

private theorem splitActiveOutCh_none_of_closed {nM nC nCV : Nat} {Locus : Type}
    (targetId : Nat) (chs : List (OutChState nM nC nCV Locus))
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

private theorem pickNextStage2Item_ne_closed {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (se : List Nat) (cid : Nat)
    (hclosed : ∀ c ∈ r.outChannels, c.channelId = cid → c.closed = true) :
    pickNextStage2Item cg r se ≠ some (.outCh cid) := by
  intro heq
  unfold pickNextStage2Item at heq
  dsimp only at heq
  let ibCands : List ((Nat × Nat) × Stage2Choice) :=
    r.intBufs.filterMap (fun b =>
      if !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) then
        let rk := match cg.edges.find? (fun ce => decide (ce.edgeId = b.edgeId)) with
          | some ce => coreEdgeStage2Rank cg ce
          | none => 0
        some ((rk, 1), Stage2Choice.intBuf b.edgeId)
      else none)
  let outCands : List ((Nat × Nat) × Stage2Choice) :=
    r.outChannels.filterMap (fun c =>
      if !c.closed && !c.steppedThisTick && decide (c.q > 0) then
        if decide (c.effB = .infinite) then
          some ((coreNodeStage2Rank cg c.nodeId, 0), Stage2Choice.outCh c.channelId)
        else if decide (c.availDt > 0) && decide (c.effB ≠ .finite 0) then
          some ((coreNodeStage2Rank cg c.nodeId, 2), Stage2Choice.outCh c.channelId)
        else none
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
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hopen
        split at hc
        · injection hc with hp'; subst hp'; intro hcid
          injection hcid with heqId
          have hcl := hclosed c hc_mem heqId
          rw [hcl] at hopen; cases hopen.1.1
        · split at hc
          · injection hc with hp'; subst hp'; intro hcid
            injection hcid with heqId
            have hcl := hclosed c hc_mem heqId
            rw [hcl] at hopen; cases hopen.1.1
          · cases hc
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
  generalize hl : ibCands ++ outCands = candList at heq hnotmem
  cases candList with
  | nil => cases heq
  | cons first rest =>
    injection heq with hpick
    exact hfold_mem rest first (hnotmem first (List.Mem.head _)) (fun y hy => hnotmem y (List.Mem.tail _ hy)) hpick

/-- Non-vacuous Immediate Close on `OUT(concept)` Open (including Stage-2 skip):
When an arriving token opens a fresh `OUT(concept)` channel (`refillOutCh = none`) and `openChannel`
returns `shouldClose = true`:
1. The opened channel (`cid = vr.run.nextChannelId`) is immediately recorded as closed (`closed = true`,
   `q = 0`, `steppedThisTick = true`, `streamKey = none`);
2. Zero concept `stepChannel` calls occur and `(ledger m).absorbed` is unchanged;
3. Stage 2 strictly skips the closed channel (`pickNextStage2Item ≠ some (.outCh cid)` for every wave
   state, and `vrSettleOutChAt` on `cid` is a strict no-op). -/
theorem engine_openClose_skips_stage2_step {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (htok : vr.run.pendingTokens = t :: ts)
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat)
    (hrefill : refillOutCh adp vr.world t tickDt vr.run.outChannels = none)
    (hclose :
      let cid := vr.run.nextChannelId
      let pLoc := resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1)
      let openInfo : ChannelOpenInfo nM nC Locus :=
        { channel := mkCh vr.run.runId cid, direction := .out
        , measureId := t.measureId, conceptId := some conceptId
        , params := params, topologyBandwidth := topoB, locus := pLoc.2
        , sourceTag := vr.run.sourceTag }
      (adp.openChannel pLoc.1 openInfo).2.shouldClose = true) :
    let res := vrFeedHeadToOutCh adp vr ⟨t, ts, htok⟩ conceptId params topoB tickDt
    let cid := vr.run.nextChannelId
    (∃ closedCh ∈ res.run.outChannels,
      closedCh.channelId = cid ∧ closedCh.closed = true ∧ closedCh.q = 0 ∧
      closedCh.steppedThisTick = true ∧ closedCh.streamKey = none) ∧
    (∀ se, pickNextStage2Item cg res.run se ≠ some (.outCh cid)) ∧
    (∀ dTau fc wz crd, vrSettleOutChAt adp res cid dTau fc wz crd = res) ∧
    (∀ m : Fin nM, (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed) := by
  dsimp only
  have hres_eq :
      (vrFeedHeadToOutCh adp vr ⟨t, ts, htok⟩ conceptId params topoB tickDt).run =
      (vrFeedHeadToOutChWorldRun adp vr t ts conceptId params topoB tickDt).2 := by
    unfold vrFeedHeadToOutCh; split
    · rename_i hnil; rw [hnil] at htok; cases htok
    · rename_i t' ts' h'
      have heq : t' :: ts' = t :: ts := h'.symm.trans htok
      injection heq with ht1 hts1; subst ht1 hts1; rfl
  have hcl_mem : ∀ c ∈ (vrFeedHeadToOutCh adp vr ⟨t, ts, htok⟩ conceptId params topoB tickDt).run.outChannels,
      c.channelId = vr.run.nextChannelId → c.closed = true := by
    intro c hc hcid
    rw [hres_eq] at hc
    unfold vrFeedHeadToOutChWorldRun at hc
    simp only [hrefill, hclose, ↓reduceIte] at hc
    rw [List.mem_append, List.mem_singleton] at hc
    cases hc with
    | inl hold =>
      have hid := vr.inv.2.2.2.2.1 c.channelId (by
        unfold allRunChannelIds
        rw [List.mem_append, List.mem_append]
        exact Or.inl (Or.inr (List.mem_map.mpr ⟨c, hold, rfl⟩)))
      omega
    | inr hnew =>
      rw [hnew]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hres_eq]
    unfold vrFeedHeadToOutChWorldRun
    simp only [hrefill, hclose, ↓reduceIte]
    exact ⟨_, List.mem_append_right _ (List.Mem.head _), rfl, rfl, rfl, rfl, rfl⟩
  · intro se
    exact pickNextStage2Item_ne_closed cg _ se vr.run.nextChannelId hcl_mem
  · intro dTau fc wz crd
    unfold vrSettleOutChAt
    have hsp := splitActiveOutCh_none_of_closed vr.run.nextChannelId _ hcl_mem
    split
    · rfl
    · rename_i pre ch suf hsp'; rw [hsp] at hsp'; cases hsp'
  · intro m
    exact (engine_openClose_skips_concept_step adp vr ⟨t, ts, htok⟩ conceptId params topoB tickDt).2.2 m

/-- Per-entry zero-bandwidth `IN` closure: inside `vrEnsureInEntriesOpened`, any individual entry
returning `effB = 0` (including negative values clamped to `0`) is closed immediately (`closed = true`),
independent of other entries in the same graph. -/
theorem engine_inZeroBandwidth_per_entry_closed {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (hnot : vr.run.inEntriesOpened = false) :
    ∀ c ∈ (vrEnsureInEntriesOpened adp vr).run.inChannels,
      c.effB = .finite 0 → c.closed = true := by
  unfold vrEnsureInEntriesOpened
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  have hfold : ∀ (es : List (InEntryDef nM nCV)) (acc : W × List (InChState nM nCV Locus) × Nat),
      (∀ c ∈ acc.2.1, c.effB = .finite 0 → c.closed = true) →
      ∀ c ∈ (es.foldl (fun (a : W × List (InChState nM nCV Locus) × Nat) p =>
        let cid := a.2.2
        let chHandle := mkCh vr.run.runId cid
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
        (w2, a.2.1 ++ [ch], cid + 1)) acc).2.1, c.effB = .finite 0 → c.closed = true := by
    intro es; induction es with
    | nil => intro acc hacc; exact hacc
    | cons p ps ih =>
      intro acc hacc; simp only [List.foldl_cons]
      apply ih
      intro c hc h0
      rw [List.mem_append, List.mem_singleton] at hc
      cases hc with
      | inl hm => exact hacc c hm h0
      | inr heq =>
        rw [heq] at h0 ⊢; dsimp only at h0 ⊢
        simp [h0]
  exact hfold cg.inEntries (vr.world, [], vr.run.nextChannelId) (fun _ h => by cases h)

private theorem filterMap_closed_nil {nM nCV : Nat} {Locus : Type}
    (cs : List (InChState nM nCV Locus)) (hcl : ∀ c ∈ cs, c.closed = true) :
    cs.filterMap (fun c => if !c.closed then some c.channelId else none) = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcl c (List.Mem.head _)
    simp only [List.filterMap_cons, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => hcl x (List.Mem.tail _ hx))

theorem vrStepInChannels_noop_of_all_closed {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dTau : Rat)
    (hcl : ∀ c ∈ vr.run.inChannels, c.closed = true) :
    vrStepInChannels adp vr dTau = vr := by
  unfold vrStepInChannels
  rw [filterMap_closed_nil vr.run.inChannels hcl]
  rfl

/-- Full `stepRunCore` Zero-Zombie Termination:
On a freshly created Run (`createRunCore`), if every automatic `IN` entry receives effective bandwidth
`0` (or closes on open), the very first `stepRunCore` tick immediately closes every entry, performs
zero inflows, and terminates cleanly in `FINISHED` with `AllBoundaryClosed` and zero ledger activity. -/
theorem engine_zeroBwIn_stepRunCore_terminates_finished {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat) (dTau : Rat)
    (hzero : ∀ (w : W) (info : ChannelOpenInfo nM nC Locus), info.direction = .inp →
      clampBandwidth (adp.openChannel w info).2.effectiveB = .finite 0) :
    let res := stepRunCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) dTau
    res.run.status = .finished ∧
    AllBoundaryClosed res.run ∧
    ∀ m : Fin nM, res.run.ledger m = zeroLedger := by
  dsimp only
  let vr0 := createRunCore cg w0 initLocus sourceTag runId
  let vrOpen := vrEnsureInEntriesOpened adp vr0
  have hcl_open : ∀ c ∈ vrOpen.run.inChannels, c.closed = true :=
    engine_inZeroBandwidth_immediate_close adp vr0 rfl hzero
  have hopen_empty :
      vrOpen.run.status = .active ∧
      (∀ v, vrOpen.run.nodeAcc v = 0) ∧
      vrOpen.run.intBufs = [] ∧
      vrOpen.run.outChannels = [] ∧
      vrOpen.run.unhandledChs = [] ∧
      vrOpen.run.pendingTokens = [] ∧
      vrOpen.run.ledger = (fun _ => zeroLedger) := by
    dsimp only [vrOpen, vrEnsureInEntriesOpened, vr0, createRunCore]
    exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h_reset : ∀ (cur : VerifiedRun cg W Locus) (dt : Rat),
      cur.run.intBufs = [] → cur.run.outChannels = [] → cur.run.unhandledChs = [] →
      (vrResetTickFlags cur dt).run.inChannels = cur.run.inChannels ∧
      (vrResetTickFlags cur dt).run.status = cur.run.status ∧
      (vrResetTickFlags cur dt).run.nodeAcc = cur.run.nodeAcc ∧
      (vrResetTickFlags cur dt).run.intBufs = [] ∧
      (vrResetTickFlags cur dt).run.outChannels = [] ∧
      (vrResetTickFlags cur dt).run.unhandledChs = [] ∧
      (vrResetTickFlags cur dt).run.pendingTokens = cur.run.pendingTokens ∧
      (vrResetTickFlags cur dt).run.ledger = cur.run.ledger := by
    intro cur dt hi ho hu; unfold vrResetTickFlags; simp [hi, ho, hu]
  have h_wakeIn : ∀ (cur : VerifiedRun cg W Locus),
      (∀ c ∈ cur.run.inChannels, c.closed = true) → vrWakeInChannels adp cur = cur := by
    intro cur hcl
    unfold vrWakeInChannels
    have hnil_gen : ∀ (cs : List (InChState nM nCV Locus)), (∀ c ∈ cs, c.closed = true) →
        cs.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none) = [] := by
      intro cs; induction cs with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro hc
        have h1 := hc c (List.Mem.head _)
        simp only [List.filterMap_cons, h1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun x hx => hc x (List.Mem.tail _ hx))
    rw [hnil_gen cur.run.inChannels hcl]; rfl
  have h_wakeOut : ∀ (cur : VerifiedRun cg W Locus) (dt : Rat),
      cur.run.outChannels = [] → vrWakeOutChannels adp cur dt = cur := by
    intro cur dt ho; unfold vrWakeOutChannels; simp [ho]
  have h_noReady : ∀ (r : RunState nM nC nCV Locus),
      (∀ v, r.nodeAcc v = 0) → hasReadyLifNode cg r = false := by
    intro r hz
    unfold hasReadyLifNode
    rw [List.any_eq_false]
    intro v _
    cases cg.nodes v with
    | router _ => simp
    | worldOut _ _ _ _ => simp
    | lif _ theta _ =>
      simp only [hz v, decide_eq_true_eq, not_and]
      intro hth hge
      exact Rat.not_lt.mpr hge hth
  have h_cascade_noop : ∀ (fl : Nat) (cur : VerifiedRun cg W Locus) (dt : Rat),
      cur.run.pendingTokens = [] → (∀ v, cur.run.nodeAcc v = 0) →
      (vrResolveCascade clex adp cfg cur dt fl).1 = cur := by
    intro fl cur dt hpt hacc
    cases fl with
    | zero => unfold vrResolveCascade; rfl
    | succ fl' =>
      unfold vrResolveCascade
      have hP_eq : vrPromotePassThrough cg cur = cur := by
        unfold vrPromotePassThrough; dsimp only; split
        · rfl
        · rename_i _ _ heq; rw [hpt] at heq; cases heq
      have hfind : (List.finRange nCV).find? (fun v =>
          match cg.nodes v with
          | .lif _ theta _ => decide (theta > 0 ∧ cur.run.nodeAcc v ≥ theta)
          | _ => false) = none := by
        rw [List.find?_eq_none]
        intro v _
        cases cg.nodes v with
        | router _ => simp
        | worldOut _ _ _ _ => simp
        | lif _ theta _ =>
          simp only [hacc v, decide_eq_true_eq, not_and]
          intro hth hge; exact Rat.not_lt.mpr hge hth
      dsimp only
      split
      · split
        · exact hP_eq
        · rename_i v hv
          have hmem := List.mem_of_find?_eq_some hv
          have hpred := List.find?_some hv
          rw [hP_eq] at hpred
          cases hnd : cg.nodes v with
          | router _ => rw [hnd] at hpred; cases hpred
          | worldOut _ _ _ _ => rw [hnd] at hpred; cases hpred
          | lif _ theta _ =>
            rw [hnd] at hpred
            simp only [hacc v, decide_eq_true_eq] at hpred
            exact False.elim (Rat.not_lt.mpr hpred.2 hpred.1)
      · rename_i t ts heq; rw [hP_eq, hpt] at heq; cases heq
  have h_decay_noop : ∀ (cur : VerifiedRun cg W Locus) (dt : Rat) (ur : Bool),
      (∀ v, cur.run.nodeAcc v = 0) → vrDecayAllNodes adp cfg cur dt ur = cur := by
    intro cur dt ur hacc
    unfold vrDecayAllNodes
    split
    · rfl
    · let stepFn : VerifiedRun cg W Locus → Fin nCV → VerifiedRun cg W Locus := fun c v =>
        let effDt : Rat := if ur then clampNonneg (dt - c.run.nodeDecayedDt v) else dt
        if effDt ≤ 0 then c
        else match cg.nodes v with
          | .lif _ theta gamma =>
            let curA := c.run.nodeAcc v
            if gamma > 0 ∧ curA > 0 ∧ curA < theta then
              let (alpha, _) := cfg.decayModel.eval gamma effDt
              let a' := fclamp alpha 0 1
              let rawDelta := (1 - a') * curA
              let rem := curA - rawDelta
              let upLive := upstreamLiveFor cg c.run v
              let delta := if !upLive ∧ clampNonneg cfg.quantumEpsilon > 0 ∧ rem < clampNonneg cfg.quantumEpsilon * theta then curA else rawDelta
              let cur1 := vrLeakNode adp c v delta effDt true
              vrSetNodeDecayedDt cur1 (fun u => if u = v then dt else cur1.run.nodeDecayedDt u)
            else c
          | _ => c
      have hstep : ∀ v : Fin nCV, stepFn cur v = cur := by
        intro v; dsimp only [stepFn]
        by_cases heff : (if ur then clampNonneg (dt - cur.run.nodeDecayedDt v) else dt) ≤ 0
        · simp only [heff, ↓reduceIte]
        · simp only [heff, ↓reduceIte]
          cases cg.nodes v with
          | router _ => rfl
          | worldOut _ _ _ _ => rfl
          | lif _ theta gamma =>
            dsimp only; rw [hacc v]
            simp
      have hfold : ∀ (vs : List (Fin nCV)), vs.foldl stepFn cur = cur := by
        intro vs; induction vs with
        | nil => rfl
        | cons v vs ih => simp only [List.foldl_cons, hstep v]; exact ih
      exact hfold (List.finRange nCV)
  have h_wave_noop : ∀ (wf : Nat) (cur : VerifiedRun cg W Locus) (dt : Rat) (se : List Nat) (fl : Nat),
      cur.run.intBufs = [] → cur.run.outChannels = [] →
      (vrRunStage2Wave clex adp cfg cur dt se fl wf).1 = cur := by
    intro wf cur dt se fl hi ho
    cases wf with
    | zero => rfl
    | succ wf' =>
      unfold vrRunStage2Wave; split
      · rfl
      · have hp : pickNextStage2Item cg cur.run se = none := by
          unfold pickNextStage2Item; simp [hi, ho]
        rw [hp]
  have h_flush_noop : ∀ (cur : VerifiedRun cg W Locus),
      cur.run.unhandledChs = [] → vrFlushPersistentUnhandled adp cur = cur := by
    intro cur hu; unfold vrFlushPersistentUnhandled
    cases cur with
    | mk w r inv =>
      cases r; dsimp only at hu ⊢; subst hu; rfl
  have h_diag_noop : ∀ (cur : VerifiedRun cg W Locus) (se : List Nat) (ff : Nat),
      cur.run.pendingTokens = [] → (∀ v, cur.run.nodeAcc v = 0) →
      cur.run.intBufs = [] → cur.run.outChannels = [] →
      (vrEmitMaxActDiag adp cfg se ff cur).1 = cur := by
    intro cur se ff hp hacc hi ho
    unfold vrEmitMaxActDiag
    simp [hp, h_noReady cur.run hacc, hi, ho]
  have h_close_noop : ∀ (cur : VerifiedRun cg W Locus) (dt : Rat) (hl : Bool),
      cur.run.outChannels = [] → cur.run.unhandledChs = [] →
      vrCloseDrainedChannels adp cur dt hl = cur := by
    intro cur dt hl ho hu; unfold vrCloseDrainedChannels
    cases cur with
    | mk w r inv =>
      cases r; dsimp only at ho hu ⊢; subst ho; subst hu; rfl
  let dt := clampNonneg dTau
  let vrR := vrResetTickFlags vrOpen dt
  have hrR := h_reset vrOpen dt hopen_empty.2.2.1 hopen_empty.2.2.2.1 hopen_empty.2.2.2.2.1
  have hcl_R : ∀ c ∈ vrR.run.inChannels, c.closed = true := by rw [hrR.1]; exact hcl_open
  have hacc_R : ∀ v, vrR.run.nodeAcc v = 0 := by rw [hrR.2.2.1]; exact hopen_empty.2.1
  have hpt_R : vrR.run.pendingTokens = [] := hrR.2.2.2.2.2.2.1.trans hopen_empty.2.2.2.2.2.1
  have hst0 : (stepRunStage0 clex adp cfg vr0 dt).1 = vrR := by
    unfold stepRunStage0
    change (vrResolveCascade clex adp cfg (vrWakeOutChannels adp (vrWakeInChannels adp vrR) dt) dt cfg.maxActivationsPerStep).1 = vrR
    rw [h_wakeIn vrR hcl_R, h_wakeOut vrR dt hrR.2.2.2.2.1]
    exact h_cascade_noop _ vrR dt hpt_R hacc_R
  have hst1 : (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr0 dt) dt).1 = vrR := by
    unfold stepRunStage1
    rw [hst0, vrStepInChannels_noop_of_all_closed adp vrR dt hcl_R]
    cases cfg.stepMode with
    | fixed =>
      dsimp only
      rw [h_decay_noop vrR dt false hacc_R]
      exact h_cascade_noop _ vrR dt hpt_R hacc_R
    | exactSubstep =>
      exact h_cascade_noop _ vrR dt hpt_R hacc_R
  have hst2 : (stepRunStage2 clex adp cfg (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr0 dt) dt) dt).1 = vrR := by
    unfold stepRunStage2
    rw [hst1]
    dsimp only
    generalize hp1f : (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr0 dt) dt).2 = p1f
    have hw := h_wave_noop (vrR.run.intBufs.length + cg.edges.length + p1f + 16)
      vrR dt [] p1f hrR.2.2.2.1 hrR.2.2.2.2.1
    cases hwave : vrRunStage2Wave clex adp cfg vrR dt [] p1f (vrR.run.intBufs.length + cg.edges.length + p1f + 16) with
    | mk vr5 p =>
      cases p with
      | mk fuel3 se =>
        rw [hwave] at hw; dsimp only at hw; rw [hw]
        have hc := h_cascade_noop fuel3 vrR dt hpt_R hacc_R
        cases hcas : vrResolveCascade clex adp cfg vrR dt fuel3 with
        | mk vr6a fuelFinal =>
          rw [hcas] at hc; dsimp only at hc; rw [hc]
          cases cfg.stepMode with
          | fixed =>
            dsimp only
            rw [h_flush_noop vrR hrR.2.2.2.2.2.1]
            exact h_diag_noop vrR se fuelFinal hpt_R hacc_R hrR.2.2.2.1 hrR.2.2.2.2.1
          | exactSubstep =>
            dsimp only
            rw [h_decay_noop vrR dt true hacc_R, h_flush_noop vrR hrR.2.2.2.2.2.1]
            exact h_diag_noop vrR se fuelFinal hpt_R hacc_R hrR.2.2.2.1 hrR.2.2.2.2.1
  have hstep_eq : stepRunCore clex cg adp cfg vr0 dTau = vrCheckTerminationAndFlush adp vrR := by
    unfold stepRunCore
    change (if vr0.run.status ≠ .active then vr0 else _) = _
    have hact : ¬ (vr0.run.status ≠ .active) := fun h => h rfl
    simp only [hact, ↓reduceIte, letIn]
    rw [hst2, h_close_noop vrR dt _ hrR.2.2.2.2.1 hrR.2.2.2.2.2.1]
  rw [hstep_eq]
  have hnoIn : vrR.run.inChannels.any (fun c => !c.closed) = false := by
    rw [List.any_eq_false]; intro c hc; simp [hcl_R c hc]
  have hnoLeak : (List.finRange nCV).any (fun v =>
      match cg.nodes v with | .lif _ _ gamma => decide (gamma > 0 ∧ vrR.run.nodeAcc v > 0) | _ => false) = false := by
    rw [List.any_eq_false]; intro v _
    cases cg.nodes v with
    | router _ => simp
    | worldOut _ _ _ _ => simp
    | lif _ _ gamma =>
      simp only [hacc_R v, decide_eq_true_eq, not_and]
      intro _ hgt; exact Rat.lt_irrefl hgt
  have hcond :
      (decide (vrR.run.status = .cancelled) ||
       vrR.run.inChannels.any (fun c => !c.closed) ||
       vrR.run.outChannels.any (fun c => !c.closed) ||
       vrR.run.unhandledChs.any (fun u => !u.closed) ||
       vrR.run.intBufs.any (fun b => b.q > 0) ||
       (!vrR.run.pendingTokens.isEmpty) ||
       hasReadyLifNode cg vrR.run ||
       (List.finRange nCV).any (fun v =>
         match cg.nodes v with
         | .lif _ _ gamma => decide (gamma > 0 ∧ vrR.run.nodeAcc v > 0)
         | _ => false)) = false := by
    have hstat : vrR.run.status = .active := hrR.2.1.trans hopen_empty.1
    have hnoOut : vrR.run.outChannels.any (fun c => !c.closed) = false := by rw [hrR.2.2.2.2.1]; rfl
    have hnoUnh : vrR.run.unhandledChs.any (fun u => !u.closed) = false := by rw [hrR.2.2.2.2.2.1]; rfl
    have hnoInt : vrR.run.intBufs.any (fun b => b.q > 0) = false := by rw [hrR.2.2.2.1]; rfl
    have hnoPend : (!vrR.run.pendingTokens.isEmpty) = false := by rw [hpt_R]; rfl
    rw [hstat, hnoIn, hnoOut, hnoUnh, hnoInt, hnoPend, h_noReady vrR.run hacc_R, hnoLeak]
    rfl
  have hfold_acc_noop : ∀ (vs : List (Fin nCV)),
      vs.foldl (fun cur v =>
        let acc := cur.run.nodeAcc v
        if acc > 0 then vrLeakNode adp cur v acc 0 false else cur) vrR = vrR := by
    intro vs; induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.foldl_cons, hacc_R v]
      have hnot : ¬ ((0 : Rat) > 0) := Rat.lt_irrefl
      simp only [hnot, ↓reduceIte]
      exact ih
  have hterm_run : (vrCheckTerminationAndFlush adp vrR).run = { vrR.run with status := .finished } := by
    unfold vrCheckTerminationAndFlush
    dsimp only
    split
    · rename_i hk
      change (decide (vrR.run.status = .cancelled) ||
        vrR.run.inChannels.any (fun c => !c.closed) ||
        vrR.run.outChannels.any (fun c => !c.closed) ||
        vrR.run.unhandledChs.any (fun u => !u.closed) ||
        vrR.run.intBufs.any (fun b => b.q > 0) ||
        (!vrR.run.pendingTokens.isEmpty) ||
        hasReadyLifNode cg vrR.run ||
        (List.finRange nCV).any (fun v =>
          match cg.nodes v with
          | .lif _ _ gamma => decide (gamma > 0 ∧ vrR.run.nodeAcc v > 0)
          | _ => false)) = true at hk
      rw [hcond] at hk; cases hk
    · dsimp only
      rw [hfold_acc_noop (List.finRange nCV)]
  rw [hterm_run]
  refine ⟨rfl, ?_, ?_⟩
  · unfold AllBoundaryClosed
    refine ⟨hcl_R, ?_, ?_⟩
    · intro c hc; dsimp only at hc; rw [hrR.2.2.2.2.1] at hc; cases hc
    · intro u hu; dsimp only at hu; rw [hrR.2.2.2.2.2.1] at hu; cases hu
  · intro m
    dsimp only
    rw [hrR.2.2.2.2.2.2.2, hopen_empty.2.2.2.2.2.2]

/-- Two immediate-close boundary rules prevent unnecessary callbacks and zombie liveness stalls:

1. **Immediate Close on `OUT(concept)` Open**: If the Adapter closes a fresh `OUT(concept)` channel
   inside `openChannel`, Core marks the channel closed (`closed = true`, `q = 0`, `steppedThisTick = true`,
   `streamKey = none`), leaves `(ledger m).absorbed` unchanged, and strictly skips Stage-2 `stepChannel`
   (`pickNextStage2Item ≠ some (.outCh cid)` and `vrSettleOutChAt` is a strict no-op).
2. **Immediate Closure of Zero-Bandwidth `IN` Entries**: Every individual automatic `IN` entry receiving
   effective bandwidth $B_{\text{eff}} = 0$ (including clamped negative returns) is immediately closed
   (`closed = true`); if every automatic `IN` entry has $B_{\text{eff}} = 0$, the first `stepRunCore`
   tick immediately terminates cleanly in `FINISHED` with `AllBoundaryClosed` and zero ledger activity. -/
@[ogmr_spec runtimeLifecycle 70 "Immediate Rejection on Open and Zero-Bandwidth Entry Closure"]
theorem engine_immediateClose_and_zeroBwIn_sound {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig) :
    (∀ (vr : VerifiedRun cg W Locus) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
       (htok : vr.run.pendingTokens = t :: ts)
       (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat),
       refillOutCh adp vr.world t tickDt vr.run.outChannels = none →
       (let cid := vr.run.nextChannelId
        let pLoc := resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1)
        let openInfo : ChannelOpenInfo nM nC Locus :=
          { channel := mkCh vr.run.runId cid, direction := .out
          , measureId := t.measureId, conceptId := some conceptId
          , params := params, topologyBandwidth := topoB, locus := pLoc.2
          , sourceTag := vr.run.sourceTag }
        (adp.openChannel pLoc.1 openInfo).2.shouldClose = true) →
       let res := vrFeedHeadToOutCh adp vr ⟨t, ts, htok⟩ conceptId params topoB tickDt
       let cid := vr.run.nextChannelId
       (∃ closedCh ∈ res.run.outChannels,
         closedCh.channelId = cid ∧ closedCh.closed = true ∧ closedCh.q = 0 ∧
         closedCh.steppedThisTick = true ∧ closedCh.streamKey = none) ∧
       (∀ se, pickNextStage2Item cg res.run se ≠ some (.outCh cid)) ∧
       (∀ dTau fc wz crd, vrSettleOutChAt adp res cid dTau fc wz crd = res) ∧
       (∀ m : Fin nM, (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed)) ∧
    (∀ (vr : VerifiedRun cg W Locus), vr.run.inEntriesOpened = false →
       ∀ c ∈ (vrEnsureInEntriesOpened adp vr).run.inChannels,
         c.effB = .finite 0 → c.closed = true) ∧
    (∀ (w0 : W) (initLocus : Locus) (sourceTag runId : Nat) (dTau : Rat),
       (∀ (w : W) (info : ChannelOpenInfo nM nC Locus), info.direction = .inp →
          clampBandwidth (adp.openChannel w info).2.effectiveB = .finite 0) →
       let res := stepRunCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) dTau
       res.run.status = .finished ∧ AllBoundaryClosed res.run ∧ ∀ m : Fin nM, res.run.ledger m = zeroLedger) :=
  ⟨fun vr t ts htok cId ps tb tdt href hcl =>
     engine_openClose_skips_stage2_step adp vr t ts htok cId ps tb tdt href hcl,
   fun vr hnot => engine_inZeroBandwidth_per_entry_closed adp vr hnot,
   fun w0 il st rid dt hz => engine_zeroBwIn_stepRunCore_terminates_finished clex cg adp cfg w0 il st rid dt hz⟩

/-! ## 3. `UnhandledNonneg` & Exact Zero-Backlog Terminal Sink Flush -/

/-- Non-negativity invariant on persistent terminal `OUT(NONE)` per-tick coalesced chunks. -/
def UnhandledNonneg {nM nC nCV : Nat} {Locus : Type} (r : RunState nM nC nCV Locus) : Prop :=
  ∀ u ∈ r.unhandledChs, (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt

theorem emitUnhandled_preserves_unhandledNonneg {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (nextId : Nat)
    (chs : List (UnhandledChState nM Locus))
    (hchs : ∀ u ∈ chs, (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt)
    (m : Fin nM) (dTau amt : Rat) (locus : Locus)
    (persistKey : Option UnhandledKey) (srcTag runId : Nat) :
    ∀ u ∈ (emitUnhandled adp w nextId chs m dTau amt locus persistKey srcTag runId).2.2,
      (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt := by
  unfold emitUnhandled
  split
  · exact hchs
  · rename_i hpos
    have hamt0 : (0 : Rat) ≤ amt := Rat.le_of_lt (Rat.not_le.mp hpos)
    cases persistKey with
    | none => exact hchs
    | some key =>
      dsimp only
      split
      · rename_i existing hex
        intro u hu
        rw [List.mem_map] at hu
        rcases hu with ⟨u0, hu0, rfl⟩
        have h0 := hchs u0 hu0
        split
        · refine ⟨r_add_nonneg h0.1 hamt0, ?_⟩
          exact Rat.le_trans (clampNonneg_nonneg dTau) (le_fmax_right (α := Rat) existing.pendingDt (clampNonneg dTau))
        · exact h0
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        cases hu with
        | inl h1 => exact hchs u h1
        | inr h2 => rw [h2]; exact ⟨hamt0, clampNonneg_nonneg dTau⟩

/-- Under `UnhandledNonneg`, `vrFlushPersistentUnhandled` leaves **exact** `u.pendingAmt = 0`
    on every open persistent `OUT(NONE)` channel (strengthening `≤ 0` to `= 0`). -/
theorem vrFlushPersistentUnhandled_exact_zero {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrFlushPersistentUnhandled adp vr).run ∧
    ∀ u ∈ (vrFlushPersistentUnhandled adp vr).run.unhandledChs,
      !u.closed → u.pendingAmt = 0 := by
  unfold vrFlushPersistentUnhandled; dsimp only
  have hfold : ∀ (us : List (UnhandledChState nM Locus)) (wInit : W) (accInit : List (UnhandledChState nM Locus)),
      (∀ u ∈ us, (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt) →
      (∀ x ∈ accInit, ((0 : Rat) ≤ x.pendingAmt ∧ (0 : Rat) ≤ x.pendingDt) ∧ (!x.closed → x.pendingAmt = 0)) →
      ∀ x ∈ (us.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
        if !u.closed && decide (u.pendingAmt > (0 : Rat)) then
          let (w1, _) := adp.stepChannel acc.1
            { channel := mkCh vr.run.runId u.channelId, direction := .out
            , measureId := u.measureId, conceptId := none
            , params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
            , locus := u.locus, sourceTag := vr.run.sourceTag }
          (w1, acc.2 ++ [{ u with pendingAmt := 0, pendingDt := 0 }])
        else (acc.1, acc.2 ++ [u])) (wInit, accInit)).2,
        ((0 : Rat) ≤ x.pendingAmt ∧ (0 : Rat) ≤ x.pendingDt) ∧ (!x.closed → x.pendingAmt = 0) := by
    intro us; induction us with
    | nil => intro _ _ _ hacc; exact hacc
    | cons u rest ih =>
      intro wInit accInit hus hacc
      simp only [List.foldl_cons]
      have hu0 := hus u (List.Mem.head _)
      by_cases hcond : (!u.closed && decide (u.pendingAmt > (0 : Rat))) = true
      · simp only [hcond, ↓reduceIte]
        apply ih _ _ (fun y hy => hus y (List.Mem.tail _ hy))
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        cases hx with
        | inl h1 => exact hacc x h1
        | inr h2 => rw [h2]; exact ⟨⟨Rat.le_refl, Rat.le_refl⟩, fun _ => rfl⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        apply ih _ _ (fun y hy => hus y (List.Mem.tail _ hy))
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        cases hx with
        | inl h1 => exact hacc x h1
        | inr h2 =>
          rw [h2]; refine ⟨hu0, ?_⟩
          intro hopen
          have hnotgt : ¬ (u.pendingAmt > (0 : Rat)) := by
            intro hgt
            have : (!u.closed && decide (u.pendingAmt > (0 : Rat))) = true := by
              simp [hopen, hgt]
            exact hcond this
          exact Rat.le_antisymm (Rat.not_lt.mp hnotgt) hu0.1
  have hres := hfold vr.run.unhandledChs vr.world [] hnn (fun _ h => by cases h)
  exact ⟨fun u hu => (hres u hu).1, fun u hu => (hres u hu).2⟩

private theorem vrResetTickFlags_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (dt : Rat) :
    UnhandledNonneg (vrResetTickFlags vr dt).run := by
  intro u hu
  unfold vrResetTickFlags at hu; dsimp only at hu
  rw [List.mem_map] at hu
  rcases hu with ⟨_, _, rfl⟩
  exact ⟨Rat.le_refl, Rat.le_refl⟩

private theorem vrSettleOutChAt_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (cid : Nat) (dt : Rat)
    (fc wz : Bool) (crd : Rat) (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrSettleOutChAt adp vr cid dt fc wz crd).run := by
  unfold vrSettleOutChAt; split
  · exact hnn
  · unfold vrSettleOutChWorldRun; dsimp only [letIn]
    have hfold : ∀ (l : List (Nat × Locus × Rat)) (acc : W × Nat × List (UnhandledChState nM Locus))
        (m0 : Fin nM) (edt : Rat) (mc : Bool) (vid : Nat) (sk : StreamKey),
        (∀ u ∈ acc.2.2, (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt) →
        ∀ u ∈ (l.foldl (fun (a : W × Nat × List (UnhandledChState nM Locus)) ip =>
          let mpk := if mc then some (.matchSpill vid ip.1 sk) else none
          emitUnhandled adp a.1 a.2.1 a.2.2 m0 edt ip.2.2 ip.2.1 mpk vr.run.sourceTag vr.run.runId) acc).2.2,
          (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt := by
      intro l; induction l with
      | nil => intro acc _ _ _ _ _ hacc; exact hacc
      | cons ip rest ih =>
        intro acc m0 edt mc vid sk hacc
        simp only [List.foldl_cons]
        exact ih _ m0 edt mc vid sk (emitUnhandled_preserves_unhandledNonneg adp _ _ acc.2.2 hacc _ _ _ _ _ _ _)
    apply emitUnhandled_preserves_unhandledNonneg
    exact hfold _ _ _ _ _ _ _ hnn

private theorem vrLeakNode_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (v : Fin nCV) (d dt : Rat) (p : Bool)
    (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrLeakNode adp vr v d dt p).run := by
  unfold vrLeakNode; dsimp only; split
  · exact hnn
  · exact emitUnhandled_preserves_unhandledNonneg adp _ _ vr.run.unhandledChs hnn _ _ _ _ _ _ _

private theorem vrFireFromNode_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (v : Fin nCV) (th dt : Rat)
    (loc : Locus) (es : List (CoreEdge nCV)) (h) (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrFireFromNode adp vr v th dt loc es h).run :=
  emitUnhandled_preserves_unhandledNonneg adp _ _ vr.run.unhandledChs hnn _ _ _ _ _ _ _

private theorem vrFireWhileReady_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (v : Fin nCV) (th dt : Rat) (fl : Nat) (cur : VerifiedRun cg W Locus)
    (hnn : UnhandledNonneg cur.run) :
    UnhandledNonneg (vrFireWhileReady adp v th dt cur fl).1.run := by
  induction fl generalizing cur with
  | zero => exact hnn
  | succ fl' ih =>
    unfold vrFireWhileReady; split
    · exact ih _ (vrFireFromNode_preserves_unhandledNonneg adp cur v th dt _ _ _ hnn)
    · exact hnn

private theorem vrConvertHeadAlong_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (route : List (ConvEdge nM Rat)) (vr : VerifiedRun cg W Locus) (dt : Rat)
    (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrConvertHeadAlong adp vr route dt).run := by
  induction route generalizing vr with
  | nil => exact hnn
  | cons e es ih =>
    unfold vrConvertHeadAlong; split
    · exact hnn
    · rename_i t ts htok
      split
      · apply ih; unfold vrConvertHeadHop; split
        · rename_i hnil; rw [hnil] at htok; cases htok
        · exact emitUnhandled_preserves_unhandledNonneg adp _ _ vr.run.unhandledChs hnn _ _ _ _ _ _ _
      · exact hnn

private theorem vrRouteHeadInternal_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dt qe : Rat) (htok)
    (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrRouteHeadInternal adp vr dt qe htok).run := by
  unfold vrRouteHeadInternal; split
  · rename_i hnil; rcases htok with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · dsimp only; split <;> exact emitUnhandled_preserves_unhandledNonneg adp _ _ vr.run.unhandledChs hnn _ _ _ _ _ _ _

private theorem vrAccumulateHeadToNode_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (dm : DecayModel) (vr : VerifiedRun cg W Locus) (gm : Rat) (htok)
    (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrAccumulateHeadToNode adp dm vr gm htok).run := by
  unfold vrAccumulateHeadToNode; split
  · rename_i hnil; rcases htok with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
  · exact emitUnhandled_preserves_unhandledNonneg adp _ _ vr.run.unhandledChs hnn _ _ _ _ _ _ _

private theorem vrFeedHeadToOutCh_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (htok) (cId : Fin nC)
    (ps : List Rat) (tb : Bandwidth Rat) (tdt : Rat) (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrFeedHeadToOutCh adp vr htok cId ps tb tdt).run := by
  unfold vrFeedHeadToOutCh; split
  · rename_i hnil; rcases htok with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · unfold vrFeedHeadToOutChWorldRun; dsimp only; split
    · exact hnn
    · split
      · exact emitUnhandled_preserves_unhandledNonneg adp _ _ vr.run.unhandledChs hnn _ _ _ _ _ _ _
      · exact hnn

private theorem vrDecaySingleLifNode_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (v : Fin nCV) (th gm t0 tdt : Rat) (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrDecaySingleLifNode adp cfg vr v th gm t0 tdt).run := by
  unfold vrDecaySingleLifNode; dsimp only; split
  · exact hnn
  · split
    · exact vrLeakNode_preserves_unhandledNonneg adp _ v _ _ true hnn
    · exact hnn

private theorem vrSplitHeadToken_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (a1 t0 r2 : Rat) (ht) (h : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrSplitHeadToken vr a1 t0 r2 ht).run := by
  intro u hu; rw [(vrSplitHeadToken_ledger_unhandled_eq vr a1 t0 r2 ht).2] at hu; exact h u hu

private theorem vrDecayAllNodes_preserves_unhandledNonneg {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (dt : Rat) (ur : Bool) (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (vrDecayAllNodes adp cfg vr dt ur).run := by
  unfold vrDecayAllNodes; split
  · exact hnn
  · dsimp only
    apply foldl_preserves (fun (c : VerifiedRun cg W Locus) => UnhandledNonneg c.run)
    · intro cur v h
      by_cases heff : (if ur then clampNonneg (dt - cur.run.nodeDecayedDt v) else dt) ≤ 0
      · simp only [heff, ↓reduceIte]; exact h
      · simp only [heff, ↓reduceIte]
        cases cg.nodes v with
        | router _ => exact h
        | worldOut _ _ _ _ => exact h
        | lif _ theta gamma =>
          dsimp only; split
          · unfold vrSetNodeDecayedDt; exact vrLeakNode_preserves_unhandledNonneg adp cur v _ _ true h
          · exact h
    · exact hnn

private theorem vrStepInChannels_unhandled_eq {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dt : Rat) :
    (vrStepInChannels adp vr dt).run.unhandledChs = vr.run.unhandledChs := by
  unfold vrStepInChannels; dsimp only
  apply foldl_preserves (fun (c : VerifiedRun cg W Locus) => c.run.unhandledChs = vr.run.unhandledChs)
  · intro cur cid hcur
    cases cur.run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true)) with
    | none => exact hcur
    | some ch =>
      dsimp only
      cases ch.effB with
      | infinite => dsimp only; split <;> exact hcur
      | finite b =>
        dsimp only
        by_cases hcap : b * clampNonneg dt > 0
        · simp only [hcap, ↓reduceIte]; split <;> exact hcur
        · simp only [hcap, ↓reduceIte]; split <;> exact hcur
  · rfl

private theorem vrResolveCascade_preserves_unhandledNonneg {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (tdt : Rat) :
    ∀ (fl : Nat) (cur : VerifiedRun cg W Locus),
      UnhandledNonneg cur.run →
      UnhandledNonneg (vrResolveCascade clex adp cfg cur tdt fl).1.run := by
  intro fl
  induction fl using Nat.strongRecOn with
  | ind fl ih =>
    intro cur hnn
    cases fl with
    | zero => unfold vrResolveCascade; exact hnn
    | succ fl' =>
      unfold vrResolveCascade; dsimp only
      have hP : UnhandledNonneg (vrPromotePassThrough cg cur).run := by
        unfold vrPromotePassThrough; split <;> exact hnn
      split
      · split
        · exact hP
        · split
          · split
            · exact ih fl' (Nat.lt_succ_self _) _ (vrFireFromNode_preserves_unhandledNonneg adp _ _ _ _ _ _ _ hP)
            · exact hP
          · exact hP
      · rename_i t ts htok
        split
        · split
          · exact ih fl' (Nat.lt_succ_self _) _ (vrConvertHeadAlong_preserves_unhandledNonneg adp _ _ _ hP)
          · exact ih fl' (Nat.lt_succ_self _) _ (emitUnhandled_preserves_unhandledNonneg adp _ _ _ hP _ _ _ _ _ _ _)
        · split
          · exact ih fl' (Nat.lt_succ_self _) _ (vrRouteHeadInternal_preserves_unhandledNonneg adp _ _ _ _ hP)
          · cases cfg.stepMode with
            | fixed =>
              exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                (vrFireWhileReady_preserves_unhandledNonneg adp _ _ _ _ _
                  (vrAccumulateHeadToNode_preserves_unhandledNonneg adp _ _ _ _ hP))
            | exactSubstep =>
              have hite : ∀ {α : Type} (P : α → Prop) (c : Prop) [Decidable c] (a b : α),
                  P a → P b → P (if c then a else b) := by
                intro α P c _ a b ha hb; by_cases hc : c <;> simp [hc, ha, hb]
              dsimp only
              apply hite (fun (x : VerifiedRun cg W Locus × Nat) => UnhandledNonneg x.1.run)
              · exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                  (vrFireWhileReady_preserves_unhandledNonneg adp _ _ _ _ _ hP)
              · split
                · exact ih fl' (Nat.lt_succ_self _) _
                    (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt hP)
                · split
                  · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => UnhandledNonneg x.1.run)
                    · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => UnhandledNonneg x.1.run)
                      · split
                        · exact ih fl' (Nat.lt_succ_self _) _
                            (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt
                              (vrSplitHeadToken_preserves_unhandledNonneg _ _ _ _ _
                                (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt hP)))
                        · split
                          · exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                              (vrFireWhileReady_preserves_unhandledNonneg adp _ _ _ _ _
                                (vrAccumulateHeadToNode_preserves_unhandledNonneg adp _ _ _ _
                                  (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt
                                    (vrSplitHeadToken_preserves_unhandledNonneg _ _ _ _ _
                                      (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt hP)))))
                          · exact ih fl' (Nat.lt_succ_self _) _
                              (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt
                                (vrSplitHeadToken_preserves_unhandledNonneg _ _ _ _ _
                                  (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt hP)))
                      · split
                        · exact ih fl' (Nat.lt_succ_self _) _
                            (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt
                              (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt hP))
                        · split
                          · exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                              (vrFireWhileReady_preserves_unhandledNonneg adp _ _ _ _ _
                                (vrAccumulateHeadToNode_preserves_unhandledNonneg adp _ _ _ _
                                  (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt
                                    (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt hP))))
                          · exact ih fl' (Nat.lt_succ_self _) _
                              (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt
                                (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt hP))
                    · exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                        (vrFireWhileReady_preserves_unhandledNonneg adp _ _ _ _ _
                          (vrAccumulateHeadToNode_preserves_unhandledNonneg adp _ _ _ _
                            (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt hP)))
                  · exact ih fl' (Nat.lt_succ_self _) _
                      (vrDecaySingleLifNode_preserves_unhandledNonneg adp cfg _ _ _ _ _ tdt hP)
          · split
            · exact ih fl' (Nat.lt_succ_self _) _ (emitUnhandled_preserves_unhandledNonneg adp _ _ _ hP _ _ _ _ _ _ _)
            · exact ih fl' (Nat.lt_succ_self _) _ (vrFeedHeadToOutCh_preserves_unhandledNonneg adp _ _ _ _ _ _ hP)

private theorem vrRunStage2Wave_preserves_unhandledNonneg {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (wf : Nat)
    (cur : VerifiedRun cg W Locus) (tdt : Rat) (se : List Nat) (fl : Nat)
    (hnn : UnhandledNonneg cur.run) :
    UnhandledNonneg (vrRunStage2Wave clex adp cfg cur tdt se fl wf).1.run := by
  induction wf generalizing cur se fl with
  | zero => exact hnn
  | succ wf ih =>
    unfold vrRunStage2Wave; split
    · exact hnn
    · cases pickNextStage2Item cg cur.run se with
      | none => exact hnn
      | some choice =>
        cases choice with
        | intBuf eid =>
          exact ih _ _ _ (vrResolveCascade_preserves_unhandledNonneg clex adp cfg tdt fl _ hnn)
        | outCh cid =>
          exact ih _ _ _ (vrResolveCascade_preserves_unhandledNonneg clex adp cfg tdt (fl - 1) _
            (vrSettleOutChAt_preserves_unhandledNonneg adp cur cid _ false false _ hnn))

/-- Full `stepRunCore` preserves `UnhandledNonneg` (whenever the input satisfies `UnhandledNonneg`
    or is active, since `vrResetTickFlags` resets all persistent pending counters to `0`). -/
theorem engine_stepRunCore_preserves_unhandledNonneg {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat)
    (hnn : UnhandledNonneg vr.run) :
    UnhandledNonneg (stepRunCore clex cg adp cfg vr dTau).run := by
  unfold stepRunCore; split
  · exact hnn
  · dsimp only [letIn]
    have h0 : UnhandledNonneg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)).1.run := by
      unfold stepRunStage0
      apply vrResolveCascade_preserves_unhandledNonneg
      have hfoldOut : ∀ (ids : List Nat) (cur : VerifiedRun cg W Locus),
          UnhandledNonneg cur.run →
          UnhandledNonneg (ids.foldl (fun c cid => vrSettleOutChAt adp c cid 0 false true (clampNonneg dTau)) cur).run := by
        intro ids; induction ids with
        | nil => intro cur h; exact h
        | cons cid ids ih => intro cur h; simp only [List.foldl_cons]; exact ih _ (vrSettleOutChAt_preserves_unhandledNonneg adp cur cid 0 false true _ h)
      unfold vrWakeOutChannels; apply hfoldOut
      unfold vrWakeInChannels
      have hWakeIn : ∀ (ids : List Nat) (cur : VerifiedRun cg W Locus),
          UnhandledNonneg cur.run →
          UnhandledNonneg (ids.foldl (fun c cid =>
            match c.run.inChannels.find? (fun x => x.channelId = cid ∧ !x.closed) with
            | none => c
            | some ch =>
              let chHandle := mkCh c.run.runId ch.channelId
              let (w1raw, rep) := adp.stepChannel c.world
                { channel := chHandle, direction := .inp, measureId := ch.measureId
                , conceptId := none, params := [], dTau := 0, budget := .finite 0
                , locus := ch.locus, sourceTag := c.run.sourceTag }
              let w1 := if rep.amount ≠ 0 then adp.onDiagnostic w1raw { code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := 0 } else w1raw
              let loc1 := rep.newLocus.getD ch.locus
              let isClosing := rep.shouldClose
              let w2 := if isClosing then adp.closeChannel w1
                { channel := chHandle, direction := .inp, measureId := ch.measureId
                , conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := c.run.sourceTag } else w1
              let r' : RunState nM nC nCV Locus :=
                { c.run with inChannels := c.run.inChannels.map (fun x =>
                    if x.channelId = cid then { x with locus := loc1, closed := isClosing, woken := false } else x) }
              { world := w2, run := r'
              , inv := ⟨c.inv.1, c.inv.2.1, c.inv.2.2.1,
                        channelIdInv_of_same_ids c.run r' rfl
                          (by dsimp only [r']; rw [List.map_map]; apply List.map_congr_left; intro x _; dsimp only [Function.comp]; split <;> rfl)
                          rfl rfl c.inv.2.2.2⟩ }) cur).run := by
        intro ids; induction ids with
        | nil => intro cur h; exact h
        | cons cid ids ih =>
          intro cur h; simp only [List.foldl_cons]; apply ih
          cases cur.run.inChannels.find? (fun x => x.channelId = cid ∧ !x.closed) with
          | none => exact h
          | some _ => exact h
      exact hWakeIn _ _ (vrResetTickFlags_unhandledNonneg _ _)
    have h1 : UnhandledNonneg (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).1.run := by
      unfold stepRunStage1
      have h1in : UnhandledNonneg (vrStepInChannels adp (stepRunStage0 clex adp cfg vr (clampNonneg dTau)).1 (clampNonneg dTau)).run := by
        intro u hu; rw [vrStepInChannels_unhandled_eq] at hu; exact h0 u hu
      cases cfg.stepMode with
      | fixed =>
        exact vrResolveCascade_preserves_unhandledNonneg clex adp cfg _ _ _
          (vrDecayAllNodes_preserves_unhandledNonneg adp cfg _ _ false h1in)
      | exactSubstep =>
        exact vrResolveCascade_preserves_unhandledNonneg clex adp cfg _ _ _ h1in
    have h2 : UnhandledNonneg (stepRunStage2 clex adp cfg (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau)).1.run := by
      unfold stepRunStage2; dsimp only
      have hEmit : ∀ se ff (vraw : VerifiedRun cg W Locus),
          UnhandledNonneg vraw.run → UnhandledNonneg (vrEmitMaxActDiag adp cfg se ff vraw).1.run := by
        intro se ff vraw hv; unfold vrEmitMaxActDiag; dsimp only; split <;> exact hv
      have hWave := vrRunStage2Wave_preserves_unhandledNonneg clex adp cfg
        ((stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).1.run.intBufs.length +
         cg.edges.length +
         (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).2 + 16)
        (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).1
        (clampNonneg dTau) []
        (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr (clampNonneg dTau)) (clampNonneg dTau)).2
        h1
      generalize hW : vrRunStage2Wave clex adp cfg _ (clampNonneg dTau) [] _ _ = wRes at hWave ⊢
      rcases wRes with ⟨vr5, fuel3, se⟩
      dsimp only at hWave ⊢
      have hCas := vrResolveCascade_preserves_unhandledNonneg clex adp cfg (clampNonneg dTau) fuel3 vr5 hWave
      generalize hC : vrResolveCascade clex adp cfg vr5 (clampNonneg dTau) fuel3 = cRes at hCas ⊢
      rcases cRes with ⟨vr6a, fuelFinal⟩
      dsimp only at hCas ⊢
      apply hEmit
      apply (vrFlushPersistentUnhandled_exact_zero adp _ _).1
      cases cfg.stepMode with
      | fixed => exact hCas
      | exactSubstep => exact vrDecayAllNodes_preserves_unhandledNonneg adp cfg vr6a (clampNonneg dTau) true hCas
    have hClose : ∀ (cur : VerifiedRun cg W Locus) (hl : Bool),
        UnhandledNonneg cur.run → UnhandledNonneg (vrCloseDrainedChannels adp cur (clampNonneg dTau) hl).run := by
      intro cur hl hcur
      unfold vrCloseDrainedChannels; dsimp only
      have hfoldOut : ∀ (ids : List Nat) (c0 : VerifiedRun cg W Locus),
          UnhandledNonneg c0.run →
          UnhandledNonneg (ids.foldl (fun c cid => vrSettleOutChAt adp c cid 0 true) c0).run := by
        intro ids; induction ids with
        | nil => intro c0 h; exact h
        | cons cid ids ih => intro c0 h; simp only [List.foldl_cons]; exact ih _ (vrSettleOutChAt_preserves_unhandledNonneg adp c0 cid 0 true false 0 h)
      have hvr1 := hfoldOut (cur.run.outChannels.filterMap (fun c =>
        if !c.closed ∧ c.q = 0 ∧ (!(cur.run.inChannels.any (fun c => !c.closed) || cur.run.intBufs.any (fun b => b.q > 0) || cur.run.outChannels.any (fun c => !c.closed && decide (c.q > 0)) || (hl || (!cur.run.pendingTokens.isEmpty) || hasReadyLifNode cg cur.run)) || (decide (clampNonneg dTau > 0) && !c.fedThisTick && !(hl || (!cur.run.pendingTokens.isEmpty) || hasReadyLifNode cg cur.run))) then
          some c.channelId
        else none)) cur hcur
      have hfoldU : ∀ (us : List (UnhandledChState nM Locus)) (wInit : W) (accInit : List (UnhandledChState nM Locus))
          (fn : W × List (UnhandledChState nM Locus) → UnhandledChState nM Locus → W × List (UnhandledChState nM Locus)),
          (∀ a u, (∀ x ∈ a.2, (0 : Rat) ≤ x.pendingAmt ∧ (0 : Rat) ≤ x.pendingDt) →
                  ((0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt) →
                  ∀ x ∈ (fn a u).2, (0 : Rat) ≤ x.pendingAmt ∧ (0 : Rat) ≤ x.pendingDt) →
          (∀ u ∈ us, (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt) →
          (∀ x ∈ accInit, (0 : Rat) ≤ x.pendingAmt ∧ (0 : Rat) ≤ x.pendingDt) →
          ∀ x ∈ (us.foldl fn (wInit, accInit)).2, (0 : Rat) ≤ x.pendingAmt ∧ (0 : Rat) ≤ x.pendingDt := by
        intro us; induction us with
        | nil => intro _ _ _ _ _ ha; exact ha
        | cons u rest ih =>
          intro wInit accInit fn hfn hus ha
          simp only [List.foldl_cons]
          exact ih _ _ fn hfn (fun y hy => hus y (List.Mem.tail _ hy)) (hfn (wInit, accInit) u ha (hus u (List.Mem.head _)))
      apply hfoldU _ _ [] _ _ hvr1 (fun _ h => by cases h)
      intro a u ha hu x hx; split at hx
      · rw [List.mem_append, List.mem_singleton] at hx
        cases hx with | inl h1 => exact ha x h1 | inr h2 => rw [h2]; exact hu
      · rw [List.mem_append, List.mem_singleton] at hx
        cases hx with | inl h1 => exact ha x h1 | inr h2 => rw [h2]; exact hu
    have hTerm : ∀ (cur : VerifiedRun cg W Locus),
        UnhandledNonneg cur.run → UnhandledNonneg (vrCheckTerminationAndFlush adp cur).run := by
      intro cur hcur; unfold vrCheckTerminationAndFlush; dsimp only; split
      · exact hcur
      · let flushFn : VerifiedRun cg W Locus → Fin nCV → VerifiedRun cg W Locus := fun c v =>
          let acc := c.run.nodeAcc v
          if acc > 0 then vrLeakNode adp c v acc 0 false else c
        have hfold : ∀ (vs : List (Fin nCV)) (c0 : VerifiedRun cg W Locus),
            UnhandledNonneg c0.run → UnhandledNonneg (vs.foldl flushFn c0).run := by
          intro vs; induction vs with
          | nil => intro c0 h; exact h
          | cons v vs ih =>
            intro c0 h; simp only [List.foldl_cons]; apply ih
            dsimp only [flushFn]; split
            · exact vrLeakNode_preserves_unhandledNonneg adp c0 v _ 0 false h
            · exact h
        exact hfold (List.finRange nCV) cur hcur
    exact hTerm _ (hClose _ _ h2)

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
  have h2pos : (0 : Rat) < 2 := by decide +kernel
  have h2ne : (2 : Rat) ≠ 0 := by decide +kernel
  have hhalf_nn : (0 : Rat) ≤ (2 : Rat)⁻¹ :=
    (OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt h2pos, Rat.ne_of_lt h2pos⟩).1
  have htwo_eq : ∀ x : Rat, (x + x) / 2 = x := fun x => by
    have h2x : x + x = x * 2 := by
      have h11 : (1 : Rat) + 1 = 2 := by decide +kernel
      calc x + x = x * 1 + x * 1 := by rw [Rat.mul_one]
        _ = x * (1 + 1) := (Rat.mul_add x 1 1).symm
        _ = x * 2 := by rw [h11]
    rw [h2x, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel 2 h2ne, Rat.mul_one]
  have hlo_mid : lo ≤ (lo + hi) / 2 := by
    have hsum : lo + lo ≤ lo + hi := (Rat.add_le_add_left (c := lo)).mpr hle
    have hmul := Rat.mul_le_mul_of_nonneg_right hsum hhalf_nn
    change (lo + lo) / 2 ≤ (lo + hi) / 2 at hmul
    rwa [htwo_eq lo] at hmul
  have hmid_hi : (lo + hi) / 2 ≤ hi := by
    have hsum : lo + hi ≤ hi + hi := by
      have h := (Rat.add_le_add_left (c := hi)).mpr hle
      rwa [Rat.add_comm hi lo] at h
    have hmul := Rat.mul_le_mul_of_nonneg_right hsum hhalf_nn
    change (lo + hi) / 2 ≤ (hi + hi) / 2 at hmul
    rwa [htwo_eq hi] at hmul
  have hsub1 : (lo + hi) / 2 - lo = (hi - lo) / 2 := by
    have hnum : (lo + hi) - (lo + lo) = hi - lo := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_comm lo hi,
          ← Rat.add_assoc (hi + lo) (-lo) (-lo), Rat.add_assoc hi lo (-lo),
          Rat.add_neg_cancel, Rat.add_zero, Rat.sub_eq_add_neg]
    calc (lo + hi) / 2 - lo
        = (lo + hi) / 2 - (lo + lo) / 2 := by rw [htwo_eq lo]
      _ = ((lo + hi) - (lo + lo)) / 2 := by
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              ← Rat.neg_mul, ← Rat.add_mul]
      _ = (hi - lo) / 2 := by rw [hnum]
  have hsub2 : hi - (lo + hi) / 2 = (hi - lo) / 2 := by
    have hnum : (hi + hi) - (lo + hi) = hi - lo := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_comm (-lo) (-hi),
          ← Rat.add_assoc (hi + hi) (-hi) (-lo), Rat.add_assoc hi hi (-hi),
          Rat.add_neg_cancel, Rat.add_zero, Rat.sub_eq_add_neg]
    calc hi - (lo + hi) / 2
        = (hi + hi) / 2 - (lo + hi) / 2 := by rw [htwo_eq hi]
      _ = ((hi + hi) - (lo + hi)) / 2 := by
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              ← Rat.neg_mul, ← Rat.add_mul]
      _ = (hi - lo) / 2 := by rw [hnum]
  exact ⟨hlo_mid, hmid_hi, hsub1, hsub2⟩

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
      have hsucc : pow2Rat (k + 1) = 2 * pow2Rat k := rfl
      rw [hsucc, Rat.div_def, Rat.div_def, Rat.div_def, Rat.mul_assoc]
      congr 1
      have h2ne : (2 : Rat) ≠ 0 := by decide +kernel
      have hpne : pow2Rat k ≠ 0 := (Rat.ne_of_lt (pow2Rat_pos k)).symm
      have hprod : (2 * pow2Rat k) * ((2 : Rat)⁻¹ * (pow2Rat k)⁻¹) = 1 := by
        calc (2 * pow2Rat k) * ((2 : Rat)⁻¹ * (pow2Rat k)⁻¹)
            = (2 * (2 : Rat)⁻¹) * (pow2Rat k * (pow2Rat k)⁻¹) := by
                rw [Rat.mul_assoc 2 (pow2Rat k), ← Rat.mul_assoc (pow2Rat k) (2 : Rat)⁻¹,
                    Rat.mul_comm (pow2Rat k) (2 : Rat)⁻¹, Rat.mul_assoc (2 : Rat)⁻¹ (pow2Rat k),
                    ← Rat.mul_assoc 2 (2 : Rat)⁻¹]
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel 2 h2ne, Rat.mul_inv_cancel (pow2Rat k) hpne]
          _ = 1 := by decide +kernel
      have huniq : (2 * pow2Rat k)⁻¹ = (2 : Rat)⁻¹ * (pow2Rat k)⁻¹ := by
        have hne : (2 : Rat) * pow2Rat k ≠ 0 := (Rat.ne_of_lt (pow2Rat_pos (k + 1))).symm
        calc (2 * pow2Rat k)⁻¹
            = (2 * pow2Rat k)⁻¹ * 1 := (Rat.mul_one _).symm
          _ = (2 * pow2Rat k)⁻¹ * ((2 * pow2Rat k) * ((2 : Rat)⁻¹ * (pow2Rat k)⁻¹)) := by rw [hprod]
          _ = ((2 * pow2Rat k)⁻¹ * (2 * pow2Rat k)) * ((2 : Rat)⁻¹ * (pow2Rat k)⁻¹) := (Rat.mul_assoc _ _ _).symm
          _ = 1 * ((2 : Rat)⁻¹ * (pow2Rat k)⁻¹) := by rw [Rat.inv_mul_cancel _ hne]
          _ = (2 : Rat)⁻¹ * (pow2Rat k)⁻¹ := Rat.one_mul _
      exact huniq.symm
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

/-- Precision, interval bounds, and bracketing contract for `bisectLifCrossing` (`StepMode.exactSubstep`):
1. **Universal interval safety**: For **every** `decay, availDecay, theta, gamma, a0, amt, dTau`,
   the computed crossing time satisfies $0 \le \tau_0 \le \max(0, \Delta\tau)$;
2. **Exact rational crossing for zero leak ($\gamma \le 0$)**: Whenever $\Delta\tau > 0$,
   $\text{amt} > 0$, $\gamma \le 0$, and $a_0 \le \Theta \le a_0 + \text{amt}$, $\tau_0$ solves
   the exact linear crossing equation $a_0 + \text{amt} \cdot (\tau_0 / \Delta\tau) = \Theta$;
3. **32-step rational bisection evaluator bracket for leaky nodes ($\gamma > 0$)**: For **every**
   `DecayModel` evaluator (`bisectLifEval`), whenever $\Delta\tau > 0$, $\text{amt} > 0$,
   $\gamma > 0$, and $\text{evalAt}(0) < \Theta \le \text{evalAt}(\Delta\tau)$, $\tau_0$ is the
   upper endpoint of a valid evaluator endpoint bracket $[\text{lo}, \tau_0] \subseteq [0, \Delta\tau]$
   of exact width $\tau_0 - \text{lo} = \Delta\tau / 2^{32}$ with
   $\text{evalAt}(\text{lo}) < \Theta \le \text{evalAt}(\tau_0)$ (a discrete `DecayModel` endpoint
   bracket rather than a continuous first-crossing or analytical $e^{-\gamma t}$ exactness claim). -/
@[ogmr_spec runtimeLifecycle 45 "Intra-Step LIF Crossing Precision and Bracketing"]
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
      have hclamp_eq : clampNonneg dTau = dTau := by
        unfold clampNonneg; simp [Rat.not_lt.mpr hdt_nn]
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
      change amt * ((((theta - a0) * dTau) * amt⁻¹) * dTau⁻¹) = theta - a0
      calc amt * ((((theta - a0) * dTau) * amt⁻¹) * dTau⁻¹)
          = (amt * amt⁻¹) * (((theta - a0) * dTau) * dTau⁻¹) := by
              rw [Rat.mul_assoc ((theta - a0) * dTau) amt⁻¹ dTau⁻¹,
                  Rat.mul_comm amt⁻¹ dTau⁻¹, ← Rat.mul_assoc ((theta - a0) * dTau) dTau⁻¹ amt⁻¹,
                  Rat.mul_comm (((theta - a0) * dTau) * dTau⁻¹) amt⁻¹, ← Rat.mul_assoc]
        _ = 1 * ((theta - a0) * (dTau * dTau⁻¹)) := by
              rw [Rat.mul_inv_cancel amt hamt_ne, Rat.mul_assoc (theta - a0) dTau dTau⁻¹]
        _ = theta - a0 := by
              rw [Rat.mul_inv_cancel dTau hdt_ne, Rat.mul_one, Rat.one_mul]
    rw [hsimp, Rat.add_comm a0, r_sub_add_cancel]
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

/-! ## 5. Universal Exact Firing Conditions for All 5 `DiagnosticCode`s -/

/-- Diagnostic logger adapter wrapper recording every `Diagnostic` emitted by Core. -/
def diagRecorderAdapter {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) :
    Adapter nM nC (W × List Diagnostic) Locus where
  openChannel := fun p info => let r := adp.openChannel p.1 info; ((r.1, p.2), r.2)
  stepChannel := fun p info => let r := adp.stepChannel p.1 info; ((r.1, p.2), r.2)
  closeChannel := fun p info => (adp.closeChannel p.1 info, p.2)
  mergeLoci := fun p xs => let r := adp.mergeLoci p.1 xs; ((r.1, p.2), r.2)
  onDiagnostic := fun p d => (adp.onDiagnostic p.1 d, p.2 ++ [d])

/-- Universal exact firing characterization for `ACTIVATION_LIMIT_HIT` (`vrEmitMaxActDiag`):
    emits `{ code := .activationLimitHit, channel := none, reported := lim, clamped := lim }`
    if and only if `fuelFinal = 0` AND unfinished wave work remains (`hitLimit = true`). -/
theorem engine_diag_activationLimitHit_iff {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (se : List Nat) (ff : Nat)
    (vr : VerifiedRun cg (W × List Diagnostic) Locus) :
    let res := vrEmitMaxActDiag (diagRecorderAdapter adp) cfg se ff vr
    let lim : Rat := cfg.maxActivationsPerStep
    (res.2 = true →
      res.1.world.2 = vr.world.2 ++ [{ code := .activationLimitHit, channel := none, reported := lim, clamped := lim }]) ∧
    (res.2 = false → res.1.world.2 = vr.world.2) := by
  dsimp only
  unfold vrEmitMaxActDiag
  dsimp only
  split
  · exact ⟨fun _ => rfl, (fun h => by cases h)⟩
  · exact ⟨(fun h => by cases h), fun _ => rfl⟩

/-- Universal exact firing characterization for `BANDWIDTH_CLAMPED` on `OUT(concept)` open:
    emits `{ code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 }`
    if and only if `openChannel` returns `.finite b` with `b < 0`. -/
theorem engine_diag_bandwidthClamped_on_outOpen {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (vr : VerifiedRun cg (W × List Diagnostic) Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (hwr : vr.world = (w, []))
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat)
    (hrefill : refillOutCh (diagRecorderAdapter adp) vr.world t tickDt vr.run.outChannels = none)
    (hopen_no_close :
      let pLoc := resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)
      let openInfo : ChannelOpenInfo nM nC Locus :=
        { channel := mkCh vr.run.runId vr.run.nextChannelId, direction := .out
        , measureId := t.measureId, conceptId := some conceptId
        , params := params, topologyBandwidth := topoB, locus := pLoc.2
        , sourceTag := vr.run.sourceTag }
      (adp.openChannel pLoc.1 openInfo).2.shouldClose = false) :
    let pLoc := resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)
    let chHandle := mkCh vr.run.runId vr.run.nextChannelId
    let openInfo : ChannelOpenInfo nM nC Locus :=
      { channel := chHandle, direction := .out
      , measureId := t.measureId, conceptId := some conceptId
      , params := params, topologyBandwidth := topoB, locus := pLoc.2
      , sourceTag := vr.run.sourceTag }
    let rep := (adp.openChannel pLoc.1 openInfo).2
    let diags := (vrFeedHeadToOutChWorldRun (diagRecorderAdapter adp) vr t ts conceptId params topoB tickDt).1.2
    diags = match rep.effectiveB with
      | .finite b => if b < 0 then [{ code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 }] else []
      | .infinite => [] := by
  have hresLoc : ∀ (loc : Locus) (opt : Option (Locus × Rat)) (ws : List (Locus × Rat)),
      resolvePoolLocus (diagRecorderAdapter adp) (w, []) loc opt ws =
      let r := resolvePoolLocus adp w loc opt ws; ((r.1, []), r.2) := by
    intro loc opt ws; unfold resolvePoolLocus diagRecorderAdapter
    cases opt with
    | none =>
      cases ws with
      | nil => rfl
      | cons x xs => cases xs with | nil => rfl | cons _ _ => rfl
    | some p =>
      by_cases hp : decide (p.2 > 0) = true <;> simp only [hp]
      · cases ws with | nil => rfl | cons _ _ => rfl
      · cases ws with
        | nil => rfl
        | cons x xs => cases xs with | nil => rfl | cons _ _ => rfl
  dsimp only
  unfold vrFeedHeadToOutChWorldRun
  rw [hrefill, hwr, hresLoc]
  dsimp only [diagRecorderAdapter]
  simp only [hopen_no_close, Bool.false_eq_true, ↓reduceIte]
  cases (adp.openChannel (resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)).fst
    { channel := mkCh vr.run.runId vr.run.nextChannelId, direction := .out
    , measureId := t.measureId, conceptId := some conceptId
    , params := params, topologyBandwidth := topoB
    , locus := (resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)).snd
    , sourceTag := vr.run.sourceTag }).snd.effectiveB with
  | infinite => rfl
  | finite b => by_cases hb : b < 0 <;> simp [hb]

/-- Universal exact firing characterization for `CONSUMED_CLAMPED` and `MATCH_GAIN_CLAMPED`
    directly over `vrCallOutStep` (for any active `OUT(concept)` step with `isWakeAtZero = true ∨ dq > 0`). -/
theorem engine_diag_outStep_consumed_and_matchGain_exact {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (isWakeAtZero : Bool)
    (runId cid : Nat) (m0 : Fin nM) (cId : Fin nC) (params : List Rat)
    (dtActual dq budget : Rat) (loc : Locus) (srcTag : Nat)
    (hstep : isWakeAtZero = true ∨ dq > 0) :
    let chHandle := mkCh runId cid
    let stepInfo : ChannelStepInfo nM nC Locus :=
      { channel := chHandle, direction := .out, measureId := m0
      , conceptId := some cId, params := params, dTau := dtActual
      , budget := .finite budget, locus := loc, sourceTag := srcTag }
    let rep := (adp.stepChannel w stepInfo).2
    let matchHasNeg := rep.matchList.any (fun r => decide (r.gain < 0))
    let matchPosSum := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
    let dCons : List Diagnostic :=
      if decide (rep.amount < 0) || decide (rep.amount > budget) then
        [{ code := .consumedClamped, channel := some chHandle
         , reported := rep.amount, clamped := fclamp rep.amount 0 budget }]
      else []
    let dMatch : List Diagnostic :=
      if matchHasNeg || decide (matchPosSum > 1) then
        [{ code := .matchGainClamped, channel := some chHandle
         , reported := matchPosSum, clamped := fclamp matchPosSum 0 1 }]
      else []
    (vrCallOutStep (diagRecorderAdapter adp) (w, []) isWakeAtZero runId cid m0 cId params dtActual dq budget loc srcTag).1.2 =
      dCons ++ dMatch := by
  have hdid : (isWakeAtZero || decide (dq > 0)) = true := by
    cases hstep with
    | inl h => simp [h]
    | inr h => simp [h]
  dsimp only
  unfold vrCallOutStep diagRecorderAdapter
  dsimp only
  simp only [hdid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let info : ChannelStepInfo nM nC Locus :=
    { channel := mkCh runId cid, direction := .out, measureId := m0
    , conceptId := some cId, params := params, dTau := dtActual
    , budget := .finite budget, locus := loc, sourceTag := srcTag }
  have haux : ∀ (wRaw : W) (rep : StepReply Locus),
      let chHandle := mkCh runId cid
      let w1a : W × List Diagnostic :=
        if decide (rep.amount < 0) || decide (rep.amount > budget) then
          (adp.onDiagnostic wRaw { code := .consumedClamped, channel := some chHandle
                                 , reported := rep.amount, clamped := fclamp rep.amount 0 budget },
           [] ++ [{ code := .consumedClamped, channel := some chHandle
                  , reported := rep.amount, clamped := fclamp rep.amount 0 budget }])
        else (wRaw, [])
      let matchHasNeg := rep.matchList.any (fun r => decide (r.gain < 0))
      let matchPosSum := sumList (rep.matchList.map (fun r => clampNonneg r.gain))
      let w1 : W × List Diagnostic :=
        if matchHasNeg || decide (matchPosSum > 1) then
          (adp.onDiagnostic w1a.1 { code := .matchGainClamped, channel := some chHandle
                                  , reported := matchPosSum, clamped := fclamp matchPosSum 0 1 },
           w1a.2 ++ [{ code := .matchGainClamped, channel := some chHandle
                     , reported := matchPosSum, clamped := fclamp matchPosSum 0 1 }])
        else w1a
      w1.2 =
        (if decide (rep.amount < 0) || decide (rep.amount > budget) then
          [{ code := .consumedClamped, channel := some chHandle
           , reported := rep.amount, clamped := fclamp rep.amount 0 budget }] else []) ++
        (if matchHasNeg || decide (matchPosSum > 1) then
          [{ code := .matchGainClamped, channel := some chHandle
           , reported := matchPosSum, clamped := fclamp matchPosSum 0 1 }] else []) := by
    intro wRaw rep; dsimp only
    by_cases hc : (decide (rep.amount < 0) || decide (rep.amount > budget)) = true <;>
    by_cases hm : ((rep.matchList.any (fun r => decide (r.gain < 0))) ||
                   decide (sumList (rep.matchList.map (fun r => clampNonneg r.gain)) > 1)) = true <;>
      simp [hc, hm]
  exact haux (adp.stepChannel w info).1 (adp.stepChannel w info).2

/-- Universal exact firing characterization for `SUPPLIED_CLAMPED` on `IN` wake (`budget = 0`):
    when a single open woken `IN` channel is woken at Stage 0, `SUPPLIED_CLAMPED` fires iff `rep.amount ≠ 0`. -/
theorem engine_diag_suppliedClamped_on_inWake {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (vr : VerifiedRun cg (W × List Diagnostic) Locus)
    (ch : InChState nM nCV Locus)
    (hwr : vr.world = (w, []))
    (hchs : vr.run.inChannels = [ch]) (hopen : ch.closed = false) (hwoken : ch.woken = true) :
    let chHandle := mkCh vr.run.runId ch.channelId
    let rep := (adp.stepChannel w
      { channel := chHandle, direction := .inp, measureId := ch.measureId
      , conceptId := none, params := [], dTau := 0, budget := .finite 0
      , locus := ch.locus, sourceTag := vr.run.sourceTag }).2
    (vrWakeInChannels (diagRecorderAdapter adp) vr).world.2 =
      if rep.amount ≠ 0 then
        [{ code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := 0 }]
      else [] := by
  unfold vrWakeInChannels
  simp only [hchs, hopen, hwoken, Bool.not_false, Bool.and_self, ↓reduceIte,
             List.filterMap_cons, List.filterMap_nil, List.foldl_cons, List.foldl_nil,
             List.find?_cons, hwr]
  let info : ChannelStepInfo nM nC Locus :=
    { channel := mkCh vr.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
    , conceptId := none, params := [], dTau := 0, budget := .finite 0
    , locus := ch.locus, sourceTag := vr.run.sourceTag }
  let rep := (adp.stepChannel w info).2
  dsimp only [diagRecorderAdapter]
  by_cases hne : rep.amount ≠ 0 <;>
    cases hcl : rep.shouldClose <;> simp [info, rep, hne, hcl]

/-- Universal exact firing characterization for `SUPPLIED_CLAMPED` on Stage-1 `vrStepInChannels`:
    for a single open `IN` channel, `SUPPLIED_CLAMPED` fires iff:
    - `effB = .infinite` and `rep.amount < 0` (clamped to `0`); or
    - `effB = .finite b`, `cap = b * clampNonneg dTau > 0`, and `rep.amount < 0 ∨ rep.amount > cap`
      (clamped to `fclamp rep.amount 0 cap`). -/
theorem engine_diag_suppliedClamped_on_inStep {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (vr : VerifiedRun cg (W × List Diagnostic) Locus)
    (ch : InChState nM nCV Locus) (dTau : Rat)
    (hwr : vr.world = (w, []))
    (hchs : vr.run.inChannels = [ch]) (hopen : ch.closed = false) :
    let chHandle := mkCh vr.run.runId ch.channelId
    let dt := clampNonneg dTau
    (vrStepInChannels (diagRecorderAdapter adp) vr dTau).world.2 =
      match ch.effB with
      | .infinite =>
        let rep := (adp.stepChannel w
          { channel := chHandle, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := dt, budget := .infinite
          , locus := ch.locus, sourceTag := vr.run.sourceTag }).2
        if rep.amount < 0 then
          [{ code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := 0 }]
        else []
      | .finite b =>
        let cap := b * dt
        if cap > 0 then
          let rep := (adp.stepChannel w
            { channel := chHandle, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := dt, budget := .finite cap
            , locus := ch.locus, sourceTag := vr.run.sourceTag }).2
          if rep.amount < 0 ∨ rep.amount > cap then
            [{ code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := fclamp rep.amount 0 cap }]
          else []
        else [] := by
  have hfind_self : ([ch].find? (fun c => decide (c.channelId = ch.channelId ∧ (!c.closed) = true))) = some ch := by
    simp [hopen]
  unfold vrStepInChannels
  simp only [hchs, hopen, Bool.not_false, ↓reduceIte,
             List.filterMap_cons, List.filterMap_nil, List.foldl_cons, List.foldl_nil,
             hfind_self, hwr]
  have hvrInflow_w : ∀ (cur : VerifiedRun cg (W × List Diagnostic) Locus) (v : Fin nCV) (m0 : Fin nM)
      (s : Rat) (loc : Locus) (ic : Bool) (sk : StreamKey) (dt0 : Rat) (hs : (0 : Rat) ≤ s),
      (vrInflow cur v m0 s loc ic sk dt0 hs).world = cur.world := fun _ _ _ _ _ _ _ _ _ => rfl
  cases heff : ch.effB with
  | infinite =>
    unfold diagRecorderAdapter; dsimp only
    let info : ChannelStepInfo nM nC Locus :=
      { channel := mkCh vr.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
      , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
      , locus := ch.locus, sourceTag := vr.run.sourceTag }
    split
    · rw [hvrInflow_w]; dsimp only
      by_cases hlt : (adp.stepChannel w info).2.amount < 0 <;>
      cases hcl : (adp.stepChannel w info).2.shouldClose <;>
      simp [info, hlt]
    · dsimp only
      by_cases hlt : (adp.stepChannel w info).2.amount < 0 <;>
      cases hcl : (adp.stepChannel w info).2.shouldClose <;>
      simp [info, hlt]
  | finite b =>
    unfold diagRecorderAdapter; dsimp only
    by_cases hcap : b * clampNonneg dTau > 0
    · simp only [hcap, ↓reduceIte]
      let info : ChannelStepInfo nM nC Locus :=
        { channel := mkCh vr.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
        , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
        , locus := ch.locus, sourceTag := vr.run.sourceTag }
      split
      · rw [hvrInflow_w]; dsimp only
        by_cases hbad : (adp.stepChannel w info).2.amount < 0 ∨ (adp.stepChannel w info).2.amount > b * clampNonneg dTau <;>
        cases hcl : (adp.stepChannel w info).2.shouldClose <;>
        simp [info, hbad]
      · dsimp only
        by_cases hbad : (adp.stepChannel w info).2.amount < 0 ∨ (adp.stepChannel w info).2.amount > b * clampNonneg dTau <;>
        cases hcl : (adp.stepChannel w info).2.shouldClose <;>
        simp [info, hbad]
    · simp only [hcap, ↓reduceIte]
      split
      · rename_i h0; exact False.elim (Rat.lt_irrefl h0)
      · rfl

end OGMR
