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
@[ogmr_prop lifecycle_ledger 20 "End-to-End Global Thermodynamic Lyapunov Bound"]
theorem engine_runStepsCore_global_lyapunov_bound {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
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
  unfold pickNextStage2Item stage2Candidates at heq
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
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (htok : vr.run.pendingTokens = t :: ts)
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat)
    (hAllowed : t.blockedAt t.targetNode = false)
    (hrefill : refillOutCh adp vr.world t tickDt vr.run.outChannels = none)
    (hclose :
      let cid := vr.run.nextChannelId
      let pLoc := resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1)
      let openInfo : ChannelOpenInfo nM nC Locus :=
        { channel := mkCh vr.run.contextId vr.run.runId cid, direction := .out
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
      injection heq with ht1 hts1; subst ht1 hts1; simp only [hAllowed, Bool.false_eq_true, ↓reduceIte]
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
      c.effB = .finite 0 → c.closed = true :=
  vrEnsureInEntriesOpened_inChannels_forall adp vr hnot (fun c => c.effB = .finite 0 → c.closed = true) fun _ _ _ h0 => by
    dsimp only at h0 ⊢; simp [h0]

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

private theorem hasReadyLifNode_false_of_zero {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (hz : ∀ v, r.nodeAcc v = 0) :
    hasReadyLifNode cg r = false := by
  unfold hasReadyLifNode; rw [List.any_eq_false]; intro v _
  cases cg.nodes v with
  | router _ | worldOut _ _ _ _ => simp
  | lif _ theta _ => simp only [hz v, decide_eq_true_eq, not_and]; intro hth hge; exact Rat.not_lt.mpr hge hth

private theorem vrWakeInChannels_noop_of_all_closed {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus)
    (hcl : ∀ c ∈ cur.run.inChannels, c.closed = true) :
    vrWakeInChannels adp cur = cur := by
  unfold vrWakeInChannels
  have hnil : ∀ (cs : List (InChState nM nCV Locus)), (∀ c ∈ cs, c.closed = true) →
      cs.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none) = [] := by
    intro cs; induction cs with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro hc; have h1 := hc c (List.Mem.head _)
      simp only [List.filterMap_cons, h1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hc x (List.Mem.tail _ hx))
  rw [hnil cur.run.inChannels hcl]; rfl

private theorem vrResolveCascade_noop_of_empty {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (fl : Nat) (cur : VerifiedRun cg W Locus)
    (dt : Rat) (defOpt : Option (List Nat))
    (hpt : cur.run.pendingTokens = []) (hacc : ∀ v, cur.run.nodeAcc v = 0) :
    (vrResolveCascade clex adp cfg cur dt fl defOpt).1 = cur := by
  cases fl with
  | zero => unfold vrResolveCascade; rfl
  | succ fl' =>
    unfold vrResolveCascade
    have hnil_by : ∀ (p : Token nM nCV Locus → Bool), vrPromoteByPred cg p cur = cur := by
      intro p; unfold vrPromoteByPred; dsimp only; split
      · rfl
      · rename_i _ _ heq; rw [hpt] at heq; cases heq
    have hP_eq : vrPromoteCascadeReady cg cfg defOpt dt cur = cur := by
      unfold vrPromoteCascadeReady; dsimp only; rw [show vrPromotePassThrough cg cur = cur from hnil_by _]
      have hnil_elc : vrPromoteEarliestLifEvent cg cfg defOpt dt cur = cur := by
        unfold vrPromoteEarliestLifEvent; cases cfg.stepMode <;> simp [hpt]
      have hnil_elw : vrPromoteEarliestLifWindow cg cfg defOpt cur = cur := by
        unfold vrPromoteEarliestLifWindow; cases cfg.stepMode <;> simp [hpt]
      have halign (mode : StepMode) (event : Option Rat) : vrAlignLifInputs mode cur event = cur := by
        cases cur with | mk _ r _ => cases r; dsimp only at hpt; subst hpt; cases mode <;> rfl
      cases cfg.stepMode with
      | fixed => dsimp only; rw [hnil_elc, hnil_elw]; exact halign _ _
      | exactSubstep =>
        cases defOpt with
        | none => dsimp only; rw [hnil_by, hnil_elc, hnil_elw]; exact halign _ _
        | some _ => dsimp only; rw [hnil_by, hnil_by, hnil_elc, hnil_elw]; exact halign _ _
    have hfind : firstReadyLif cg cur.run = none := by
      unfold firstReadyLif; rw [List.find?_eq_none]; intro v _
      cases cg.nodes v with
      | router _ | worldOut _ _ _ _ => simp
      | lif _ theta _ => simp only [hacc v, decide_eq_true_eq, not_and]; intro hth hge; exact Rat.not_lt.mpr hge hth
    have hstep : vrResolveCascadeStep clex adp cfg cur dt fl' defOpt = .inl cur := by
      unfold vrResolveCascadeStep; rw [hfind]; unfold vrResolvePendingStep; dsimp only; split
      · exact congrArg Sum.inl hP_eq
      · rename_i _ _ heq; rw [hP_eq, hpt] at heq; cases heq
    rw [hstep]

private theorem vrDecayAllNodes_noop_of_zero {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (cur : VerifiedRun cg W Locus)
    (dt : Rat) (ur : Bool) (hacc : ∀ v, cur.run.nodeAcc v = 0) :
    vrDecayAllNodes adp cfg cur dt ur = cur := by
  unfold vrDecayAllNodes; split
  · rfl
  · have hstep : ∀ v : Fin nCV, decayVisit adp cfg dt ur cur v = cur := by
      intro v; unfold decayVisit; dsimp only
      by_cases heff : (if ur then clampNonneg (dt - cur.run.nodeDecayedDt v) else dt) ≤ 0
      · cases cg.nodes v <;> simp [heff, hacc]
      · simp only [heff, ↓reduceIte]
        cases cg.nodes v with
        | router _ | worldOut _ _ _ _ => rfl
        | lif _ _ _ => dsimp only; rw [hacc v]; simp
    have hfold : ∀ (vs : List (Fin nCV)), vs.foldl (decayVisit adp cfg dt ur) cur = cur := by
      intro vs; induction vs with
      | nil => rfl
      | cons v vs ih => simp only [List.foldl_cons, hstep v]; exact ih
    exact hfold (List.finRange nCV)

private theorem vrRunStage2Wave_noop_of_empty {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (wf : Nat) (cur : VerifiedRun cg W Locus)
    (dt : Rat) (se : List Nat) (fl : Nat)
    (hi : cur.run.intBufs = []) (ho : cur.run.outChannels = []) :
    (vrRunStage2Wave clex adp cfg cur dt se fl wf).1 = cur := by
  cases wf with
  | zero => rfl
  | succ _ =>
    unfold vrRunStage2Wave; split
    · rfl
    · have hp : pickNextStage2Item cg cur.run se = none := by
        unfold pickNextStage2Item stage2Candidates; simp [hi, ho]
      rw [hp]

/-- Full `stepRunCore` Zero-Zombie Termination:
On a freshly created Run (`createRunCore`), if every automatic `IN` entry receives effective bandwidth
`0` (or closes on open), the very first `stepRunCore` tick immediately closes every entry, performs
zero inflows, and terminates cleanly in `FINISHED` with `AllBoundaryClosed` and zero ledger activity. -/
theorem engine_zeroBwIn_stepRunCore_terminates_finished {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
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
      vrOpen.run.status = .active ∧ (∀ v, vrOpen.run.nodeAcc v = 0) ∧
      vrOpen.run.intBufs = [] ∧ vrOpen.run.outChannels = [] ∧ vrOpen.run.unhandledChs = [] ∧
      vrOpen.run.pendingTokens = [] ∧ (∀ m, vrOpen.run.ledger m = zeroLedger) := by
    dsimp only [vrOpen, vrEnsureInEntriesOpened, vr0, createRunCore]
    exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  let dt := clampNonneg dTau
  let vrR := vrResetTickFlags vrOpen dt
  have hrR : vrR.run.inChannels = vrOpen.run.inChannels ∧ vrR.run.status = .active ∧
      (∀ v, vrR.run.nodeAcc v = 0) ∧ vrR.run.intBufs = [] ∧ vrR.run.outChannels = [] ∧
      vrR.run.unhandledChs = [] ∧ vrR.run.pendingTokens = [] ∧ (∀ m, vrR.run.ledger m = zeroLedger) := by
    unfold vrR vrResetTickFlags
    simp [hopen_empty.1, hopen_empty.2.1, hopen_empty.2.2.1, hopen_empty.2.2.2.1,
          hopen_empty.2.2.2.2.1, hopen_empty.2.2.2.2.2.1, hopen_empty.2.2.2.2.2.2]
  have hcl_R : ∀ c ∈ vrR.run.inChannels, c.closed = true := by rw [hrR.1]; exact hcl_open
  have hst0 : (stepRunStage0 clex adp cfg vr0 dt).1 = vrR := by
    unfold stepRunStage0
    change (vrResolveCascade clex adp cfg (vrWakeOutChannels adp (vrWakeInChannels adp vrR) dt) dt cfg.maxActivationsPerStep
      (if cfg.stepMode == .exactSubstep then some [] else none)).1 = vrR
    rw [vrWakeInChannels_noop_of_all_closed adp vrR hcl_R,
        show vrWakeOutChannels adp vrR dt = vrR by unfold vrWakeOutChannels; simp [hrR.2.2.2.2.1]]
    exact vrResolveCascade_noop_of_empty clex adp cfg _ vrR dt _ hrR.2.2.2.2.2.2.1 hrR.2.2.1
  have hst1 : (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr0 dt) dt).1 = vrR := by
    unfold stepRunStage1
    rw [hst0, vrStepInChannels_noop_of_all_closed adp vrR dt hcl_R]
    cases cfg.stepMode with
    | fixed =>
      dsimp only; rw [vrDecayAllNodes_noop_of_zero adp cfg vrR dt false hrR.2.2.1]
      exact vrResolveCascade_noop_of_empty clex adp cfg _ vrR dt none hrR.2.2.2.2.2.2.1 hrR.2.2.1
    | exactSubstep =>
      exact vrResolveCascade_noop_of_empty clex adp cfg _ vrR dt (some []) hrR.2.2.2.2.2.2.1 hrR.2.2.1
  have h_flush : vrFlushPersistentUnhandled adp vrR = vrR := by
    apply VerifiedRun.ext
    · simp [vrFlushPersistentUnhandled, hrR.2.2.2.2.2.1]
    · unfold vrFlushPersistentUnhandled; dsimp only
      rw [hrR.2.2.2.2.2.1]; simp only [List.foldl_nil]; rw [← hrR.2.2.2.2.2.1]
  have h_diag : ∀ se ff, (vrEmitMaxActDiag adp cfg se ff vrR).1 = vrR := by
    intro se ff; unfold vrEmitMaxActDiag hasUnfinishedWork
    simp [hrR.2.2.2.2.2.2.1, hasReadyLifNode_false_of_zero cg vrR.run hrR.2.2.1, hrR.2.2.2.1, hrR.2.2.2.2.1]
  have hst2 : (stepRunStage2 clex adp cfg (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr0 dt) dt) dt).1 = vrR := by
    unfold stepRunStage2; rw [hst1]; dsimp only
    generalize (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr0 dt) dt).2 = p1f
    have hw := vrRunStage2Wave_noop_of_empty clex adp cfg (vrR.run.intBufs.length + cg.edges.length + p1f + 16)
      vrR dt [] p1f hrR.2.2.2.1 hrR.2.2.2.2.1
    cases hwave : vrRunStage2Wave clex adp cfg vrR dt [] p1f (vrR.run.intBufs.length + cg.edges.length + p1f + 16) with
    | mk vr5 p =>
      rcases p with ⟨fuel3, se⟩; rw [hwave] at hw; dsimp only at hw; rw [hw]
      have hc := vrResolveCascade_noop_of_empty clex adp cfg fuel3 vrR dt none hrR.2.2.2.2.2.2.1 hrR.2.2.1
      cases hcas : vrResolveCascade clex adp cfg vrR dt fuel3 with
      | mk vr6a fuelFinal =>
        rw [hcas] at hc; dsimp only at hc; rw [hc]
        cases cfg.stepMode with
        | fixed => dsimp only; rw [h_flush]; exact h_diag se fuelFinal
        | exactSubstep => dsimp only; rw [vrDecayAllNodes_noop_of_zero adp cfg vrR dt true hrR.2.2.1, h_flush]; exact h_diag se fuelFinal
  have h_close : ∀ hl, vrCloseDrainedChannels adp vrR dt hl = vrR := by
    intro hl; apply VerifiedRun.ext
    · simp [vrCloseDrainedChannels, hrR.2.2.2.2.1, hrR.2.2.2.2.2.1]
    · unfold vrCloseDrainedChannels; dsimp only
      rw [hrR.2.2.2.2.1]; simp only [List.filterMap_nil, List.foldl_nil]
      rw [hrR.2.2.2.2.2.1]; simp only [List.foldl_nil]; rw [← hrR.2.2.2.2.2.1]
  have hstep_eq : stepRunCore clex cg adp cfg vr0 dTau = vrCheckTerminationAndFlush adp vrR := by
    unfold stepRunCore
    change (if vr0.run.status ≠ .active then vr0 else _) = _
    have hact : ¬ (vr0.run.status ≠ .active) := fun h => h rfl
    simp only [hact, ↓reduceIte, letIn]; rw [hst2, h_close]
  rw [hstep_eq]
  have hnoIn : vrR.run.inChannels.any (fun c => !c.closed) = false := by
    rw [List.any_eq_false]; intro c hc; simp [hcl_R c hc]
  have hfold_acc : ∀ (vs : List (Fin nCV)),
      vs.foldl (fun cur v => if cur.run.nodeAcc v > 0 then vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false else cur) vrR = vrR := by
    intro vs; induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.foldl_cons, hrR.2.2.1 v, Rat.lt_irrefl, ↓reduceIte]; exact ih
  have hterm_run : (vrCheckTerminationAndFlush adp vrR).run = { vrR.run with status := .finished } := by
    unfold vrCheckTerminationAndFlush; dsimp only; split
    · rename_i hkeep
      simp [hrR.2.1, hnoIn, hrR.2.2.2.2.1, hrR.2.2.2.2.2.1, hrR.2.2.2.1, hrR.2.2.2.2.2.2.1,
            hasReadyLifNode_false_of_zero cg vrR.run hrR.2.2.1] at hkeep
      rcases hkeep with ⟨x, hx⟩; cases h : cg.nodes x <;> simp [h, hrR.2.2.1, Rat.lt_irrefl] at hx
    · exact congrArg (fun vr => { vr.run with status := .finished }) (hfold_acc (List.finRange nCV))
  rw [hterm_run]
  refine ⟨rfl, ⟨hcl_R, ?_, ?_⟩, hrR.2.2.2.2.2.2.2⟩
  · intro c hc; dsimp only at hc; rw [hrR.2.2.2.2.1] at hc; cases hc
  · intro u hu; dsimp only at hu; rw [hrR.2.2.2.2.2.1] at hu; cases hu

/-- Two immediate-close boundary rules prevent unnecessary callbacks and zombie liveness stalls:

1. **Immediate Close on `OUT(concept)` Open**: If the Adapter closes a fresh `OUT(concept)` channel
   inside `openChannel`, Core marks the channel closed (`closed = true`, `q = 0`, `steppedThisTick = true`,
   `streamKey = none`), leaves `(ledger m).absorbed` unchanged, and strictly skips Stage-2 `stepChannel`
   (`pickNextStage2Item ≠ some (.outCh cid)` and `vrSettleOutChAt` is a strict no-op).
2. **Immediate Closure of Zero-Bandwidth `IN` Entries**: Every individual automatic `IN` entry receiving
   effective bandwidth $B_{\text{eff}} = 0$ (including clamped negative returns) is immediately closed
   (`closed = true`); if every automatic `IN` entry has $B_{\text{eff}} = 0$, the first `stepRunCore`
   tick immediately terminates cleanly in `FINISHED` with `AllBoundaryClosed` and zero ledger activity. -/
@[ogmr_prop lifecycle_cancel_wake 10 "Immediate OUT Rejection on Open and Zero-Bandwidth IN Closure"]
theorem engine_immediateClose_and_zeroBwIn_sound {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig) :
    (∀ (vr : VerifiedRun cg W Locus) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
       (htok : vr.run.pendingTokens = t :: ts)
       (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat),
       t.blockedAt t.targetNode = false →
       refillOutCh adp vr.world t tickDt vr.run.outChannels = none →
       (let cid := vr.run.nextChannelId
        let pLoc := resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1)
        let openInfo : ChannelOpenInfo nM nC Locus :=
          { channel := mkCh vr.run.contextId vr.run.runId cid, direction := .out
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
  ⟨fun vr t ts htok cId ps tb tdt ha href hcl =>
     engine_openClose_skips_stage2_step adp vr t ts htok cId ps tb tdt ha href hcl,
   fun vr hnot => engine_inZeroBandwidth_per_entry_closed adp vr hnot,
   fun w0 il st rid dt hz => engine_zeroBwIn_stepRunCore_terminates_finished clex cg adp cfg w0 il st rid dt hz⟩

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
    (flushUnhandledStep adp vr.run.contextId vr.run.runId vr.run.sourceTag)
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
@[ogmr_prop lifecycle_pipeline 30 "Intra-Step LIF Crossing Precision and 32-Step Bracketing"]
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
@[ogmr_prop lifecycle_firewall 90 "Exact ACTIVATION_LIMIT_HIT Diagnostic Condition"]
theorem engine_diag_activationLimitHit_iff {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (se : List Nat) (ff : Nat)
    (vr : VerifiedRun cg (W × List Diagnostic) Locus) :
    let res := vrEmitMaxActDiag (diagRecorderAdapter adp) cfg se ff vr
    let lim : Rat := cfg.maxActivationsPerStep
    let hit := ff = 0 ∧ hasUnfinishedWork cg vr.run se = true
    (res.2 = true ↔ hit) ∧
    (res.1.world.2 = vr.world.2 ++
      [{ code := .activationLimitHit, channel := none, reported := lim, clamped := lim }] ↔ hit) ∧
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

/-- Universal exact firing characterization for `BANDWIDTH_CLAMPED` on `OUT(concept)` open:
emits `{ code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 }`
if and only if `openChannel` returns `.finite b` with `b < 0`. -/
@[ogmr_prop lifecycle_firewall 85 "Exact BANDWIDTH_CLAMPED Diagnostic Condition on OUT Open"]
theorem engine_diag_bandwidthClamped_on_outOpen {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (w : W) (vr : VerifiedRun cg (W × List Diagnostic) Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (hwr : vr.world = (w, []))
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat)
    (hrefill : refillOutCh (diagRecorderAdapter adp) vr.world t tickDt vr.run.outChannels = none)
    (hopen_no_close :
      let pLoc := resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)
      let openInfo : ChannelOpenInfo nM nC Locus :=
        { channel := mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId, direction := .out
        , measureId := t.measureId, conceptId := some conceptId
        , params := params, topologyBandwidth := topoB, locus := pLoc.2
        , sourceTag := vr.run.sourceTag }
      (adp.openChannel pLoc.1 openInfo).2.shouldClose = false) :
    let pLoc := resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)
    let chHandle := mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId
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
    intro loc opt ws; unfold resolvePoolLocus; dsimp only
    generalize (match opt with | some (eloc, ew) => if decide (ew > 0) then [(eloc, ew)] else [] | none => []) ++
      ws.filter (fun p => decide (p.2 > 0)) = pts
    cases pts with
    | nil => rfl
    | cons x xs => cases xs with | nil => rfl | cons _ _ => rfl
  dsimp only
  unfold vrFeedHeadToOutChWorldRun
  rw [hrefill, hwr, hresLoc]
  dsimp only [diagRecorderAdapter]
  simp only [hopen_no_close, Bool.false_eq_true, ↓reduceIte]
  cases (adp.openChannel (resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)).fst
    { channel := mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId, direction := .out
    , measureId := t.measureId, conceptId := some conceptId
    , params := params, topologyBandwidth := topoB
    , locus := (resolvePoolLocus adp w t.locus none (tokenWeightedLoci t 1)).snd
    , sourceTag := vr.run.sourceTag }).snd.effectiveB with
  | infinite => rfl
  | finite b => by_cases hb : b < 0 <;> simp [hb]

/-- Universal exact firing characterization for `CONSUMED_CLAMPED` and `MATCH_GAIN_CLAMPED`
directly over `vrCallOutStep` (for any active `OUT(concept)` step with `isWakeAtZero = true ∨ dq > 0`). -/
@[ogmr_prop lifecycle_firewall 95 "Exact CONSUMED_CLAMPED and MATCH_GAIN_CLAMPED Diagnostic Conditions"]
theorem engine_diag_outStep_consumed_and_matchGain_exact {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (isWakeAtZero : Bool)
    (ctxId runId cid : Nat) (m0 : Fin nM) (cId : Fin nC) (params : List Rat)
    (dtActual dq budget : Rat) (loc : Locus) (srcTag : Nat)
    (hstep : isWakeAtZero = true ∨ dq > 0) :
    let chHandle := mkCh ctxId runId cid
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
    (vrCallOutStep (diagRecorderAdapter adp) (w, []) isWakeAtZero ctxId runId cid m0 cId params dtActual dq budget loc srcTag).1.2 =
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
    { channel := mkCh ctxId runId cid, direction := .out, measureId := m0
    , conceptId := some cId, params := params, dTau := dtActual
    , budget := .finite budget, locus := loc, sourceTag := srcTag }
  have haux : ∀ (wRaw : W) (rep : StepReply Locus),
      let chHandle := mkCh ctxId runId cid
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
@[ogmr_prop lifecycle_firewall 88 "Exact SUPPLIED_CLAMPED Diagnostic Condition on IN Wake"]
theorem engine_diag_suppliedClamped_on_inWake {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (vr : VerifiedRun cg (W × List Diagnostic) Locus)
    (ch : InChState nM nCV Locus)
    (hwr : vr.world = (w, []))
    (hchs : vr.run.inChannels = [ch]) (hopen : ch.closed = false) (hwoken : ch.woken = true) :
    let chHandle := mkCh vr.run.contextId vr.run.runId ch.channelId
    let rep := (adp.stepChannel w
      { channel := chHandle, direction := .inp, measureId := ch.measureId
      , conceptId := none, params := [], dTau := 0, budget := .finite 0
      , locus := ch.locus, sourceTag := vr.run.sourceTag }).2
    (vrWakeInChannels (diagRecorderAdapter adp) vr).world.2 =
      if rep.amount ≠ 0 then
        [{ code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := 0 }]
      else [] := by
  unfold vrWakeInChannels wakeInChOne
  simp only [hchs, hopen, hwoken, Bool.not_false, Bool.and_self, ↓reduceIte,
             List.filterMap_cons, List.filterMap_nil, List.foldl_cons, List.foldl_nil,
             List.find?_cons, hwr]
  let info : ChannelStepInfo nM nC Locus :=
    { channel := mkCh vr.run.contextId vr.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
    , conceptId := none, params := [], dTau := 0, budget := .finite 0
    , locus := ch.locus, sourceTag := vr.run.sourceTag }
  let rep := (adp.stepChannel w info).2
  dsimp only [diagRecorderAdapter]
  by_cases hne : rep.amount ≠ 0 <;>
    cases hcl : rep.shouldClose <;> simp [info, rep, hne, hcl]

/-- Universal exact firing characterization for `SUPPLIED_CLAMPED` on Stage-1 `vrStepInChannels`:
for a single open `IN` channel, `SUPPLIED_CLAMPED` fires iff `effB = .infinite ∧ rep.amount < 0`
or `effB = .finite b ∧ b * dt > 0 ∧ (rep.amount < 0 ∨ rep.amount > b * dt)`. -/
@[ogmr_prop lifecycle_firewall 87 "Exact SUPPLIED_CLAMPED Diagnostic Condition on IN Step"]
theorem engine_diag_suppliedClamped_on_inStep {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (vr : VerifiedRun cg (W × List Diagnostic) Locus)
    (ch : InChState nM nCV Locus) (dTau : Rat)
    (hwr : vr.world = (w, []))
    (hchs : vr.run.inChannels = [ch]) (hopen : ch.closed = false) :
    let chHandle := mkCh vr.run.contextId vr.run.runId ch.channelId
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
  unfold vrStepInChannels stepInChOne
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
      { channel := mkCh vr.run.contextId vr.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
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
        { channel := mkCh vr.run.contextId vr.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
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
