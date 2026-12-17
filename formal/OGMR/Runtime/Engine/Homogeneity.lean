import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems

/-!
  # OGMR.Runtime.Engine.Homogeneity — Full-Engine M3 Multi-Measure Unit-Rescaling Homogeneity

  Proves that rescaling all extensive measure quantities by ANY uniform positive factor
  `λ > 0` (`m ↦ λ · m`) commutes **identically** with the entire executable OGMR Core engine
  (`createRunCore`, `wakeChannelCore`, `cancelRunCore`, `stepRunCore` in BOTH `FIXED` and
  `EXACT_SUBSTEP` modes, and multi-step `runStepsCore` over arbitrary schedules):

  - `scaleCoreGraph lam cg` rescales `.lif` thresholds, `.worldOut` `topoB`, `CoreEdge.bandwidth`,
    and `InEntryDef.topoB` by `λ`, leaving `reachArr`, `topoRankArr`, `coreReach`, and all Stage-2
    causal ranks strictly invariant;
  - `scaleRunState lam r` rescales `nodeAcc`, `intBufs`, `inChannels`, `outChannels`, `unhandledChs`,
    `pendingTokens`, and all 5 `MeasureLedger` columns by `λ`, leaving `status`, `channelId`s,
    `closed`, `woken`, `remDt`, `availDt`, `zeroHops`, and `locus` strictly invariant;
  - Under `AdapterScalePair adp1 adp2 lam` (constructed universally via `scaleAdapter_pair` for any
    `ScaleInvariantMergeLoci` adapter, and discharged for same-adapter unbound execution via
    `adapterScalePair_self_of_dimensionallySoundUnbound`), executing `createRunCore`,
    `wakeChannelCore`, `cancelRunCore`, `stepRunCore`, and `runStepsCore` on `scaleCoreGraph lam cg`
    from equal initial worlds and `λ`-scaled initial run states yields the **exact same host World**
    and the **exact `λ`-rescaled `RunState`**.
-/

namespace OGMR
open scoped FieldOps

/-! ## 1. Positive `Rat` Scaling Algebra Helpers -/

private theorem rat_fadd_eq (a b : Rat) : a ⊞ b = a + b := rfl
private theorem rat_fsub_eq (a b : Rat) : a ⊟ b = a - b := rfl
private theorem rat_fmul_eq (a b : Rat) : a ⊠ b = a * b := rfl
private theorem rat_fzero_eq : (𝟘 : Rat) = 0 := rfl
private theorem rat_fone_eq : (𝟙 : Rat) = 1 := rfl
private theorem bwScale_finite (lam b : Rat) : (Bandwidth.finite b).scale lam = .finite (lam * b) := rfl
private theorem bwScale_inf (lam : Rat) : (Bandwidth.infinite : Bandwidth Rat).scale lam = .infinite := rfl

private theorem list_any_congr {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem letIn_map_post {α1 α2 β1 β2 : Type} {x1 : α1} {x2 : α2}
    (T : α1 → α2) (P : β1 → β2) {f1 : α1 → β1} {f2 : α2 → β2}
    (hx : x2 = T x1) (hf : ∀ a, f2 (T a) = P (f1 a)) :
    letIn x2 f2 = P (letIn x1 f1) := by
  unfold letIn; rw [hx]; exact hf x1

private theorem bwScale_inv_cancel {lam : Rat} (hlam : (0 : Rat) < lam) (B : Bandwidth Rat) :
    (B.scale lam).scale lam⁻¹ = B := by
  have hne : lam ≠ 0 := (Rat.ne_of_lt hlam).symm
  cases B with
  | infinite => rfl
  | finite b =>
    rw [bwScale_finite, bwScale_finite, ← Rat.mul_assoc, Rat.inv_mul_cancel lam hne, Rat.one_mul]

theorem rat_mul_le_mul_iff_left {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a ≤ lam * b) ↔ (a ≤ b) := by
  constructor
  · intro h
    by_cases hlt : b < a
    · exact False.elim (Rat.not_lt.mpr h ((rat_mul_lt_mul_iff_left hlam).mpr hlt))
    · exact Rat.not_lt.mp hlt
  · intro h
    exact mul_le_mul_of_nonneg_left (α := Rat) h (Rat.le_of_lt hlam)

theorem rat_mul_eq_mul_iff_left {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a = lam * b) ↔ (a = b) := by
  have hne : lam ≠ 0 := (Rat.ne_of_lt hlam).symm
  constructor
  · intro h
    have hm := congrArg (fun z => lam⁻¹ * z) h
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel lam hne, Rat.one_mul, Rat.one_mul] at hm
    exact hm
  · intro h; rw [h]

theorem rat_mul_pos_iff {lam a : Rat} (hlam : (0 : Rat) < lam) :
    (0 < lam * a) ↔ (0 < a) := by
  have h := rat_mul_lt_mul_iff_left (a := 0) (b := a) hlam
  rwa [Rat.mul_zero] at h

theorem rat_mul_gt_zero_iff {lam a : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a > 0) ↔ (a > 0) := rat_mul_pos_iff hlam

theorem rat_mul_ge_mul_iff_left {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a ≥ lam * b) ↔ (a ≥ b) := rat_mul_le_mul_iff_left hlam

theorem rat_mul_lt_zero_iff {lam a : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a < 0) ↔ (a < 0) := by
  have h := rat_mul_lt_mul_iff_left (a := a) (b := 0) hlam
  rwa [Rat.mul_zero] at h

theorem rat_mul_le_zero_iff {lam a : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a ≤ 0) ↔ (a ≤ 0) := by
  have h := rat_mul_le_mul_iff_left (a := a) (b := 0) hlam
  rwa [Rat.mul_zero] at h

theorem rat_mul_eq_zero_iff {lam a : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a = 0) ↔ (a = 0) := by
  have h := rat_mul_eq_mul_iff_left (a := a) (b := 0) hlam
  rwa [Rat.mul_zero] at h

theorem rat_mul_div_mul_left {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a) / (lam * b) = a / b := by
  by_cases hb : b = 0
  · subst hb; simp [Rat.mul_zero, Rat.div_def]
  · have hne : lam ≠ 0 := (Rat.ne_of_lt hlam).symm
    have hmul := OGMR.mul_div_mul_right (α := Rat) a b lam hb hne
    change (a * lam) / (b * lam) = a / b at hmul
    rwa [Rat.mul_comm a lam, Rat.mul_comm b lam] at hmul

theorem rat_mul_sub {lam a b : Rat} : lam * (a - b) = lam * a - lam * b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

theorem rat_fmin_mul_left {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    fmin (lam * a) (lam * b) = lam * fmin a b :=
  OGMR.fmin_mul_pos_left (α := Rat) (Rat.le_of_lt hlam)

theorem rat_fmax_mul_left {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    fmax (lam * a) (lam * b) = lam * fmax a b := by
  unfold fmax
  by_cases h : a ≤ b
  · have hm : lam * a ≤ lam * b := (rat_mul_le_mul_iff_left hlam).mpr h
    change (if lam * a ≤ lam * b then lam * b else lam * a) = lam * (if a ≤ b then b else a)
    simp [h, hm]
  · have hm : ¬ (lam * a ≤ lam * b) := fun hh => h ((rat_mul_le_mul_iff_left hlam).mp hh)
    change (if lam * a ≤ lam * b then lam * b else lam * a) = lam * (if a ≤ b then b else a)
    simp [h, hm]

theorem rat_clampNonneg_mul_left {lam a : Rat} (hlam : (0 : Rat) < lam) :
    clampNonneg (lam * a) = lam * clampNonneg a := by
  have h := rat_fmax_mul_left (a := 0) (b := a) hlam
  rwa [Rat.mul_zero] at h

theorem rat_fclamp_mul_left {lam x lo hi : Rat} (hlam : (0 : Rat) < lam) :
    fclamp (lam * x) (lam * lo) (lam * hi) = lam * fclamp x lo hi := by
  unfold fclamp
  rw [rat_fmax_mul_left hlam, rat_fmin_mul_left hlam]

theorem rat_fclamp_zero_mul_left {lam x hi : Rat} (hlam : (0 : Rat) < lam) :
    fclamp (lam * x) 0 (lam * hi) = lam * fclamp x 0 hi := by
  have h := rat_fclamp_mul_left (x := x) (lo := 0) (hi := hi) hlam
  rwa [Rat.mul_zero] at h

theorem clampBandwidth_scale {lam : Rat} (hlam : (0 : Rat) < lam) (B : Bandwidth Rat) :
    clampBandwidth (B.scale lam) = (clampBandwidth B).scale lam := by
  cases B with
  | infinite => rfl
  | finite b =>
    simp only [Bandwidth.scale, clampBandwidth, Bandwidth.finite.injEq]
    exact rat_clampNonneg_mul_left hlam

theorem sliceQty_scale {lam q dt : Rat} (hlam : (0 : Rat) < lam) (B : Bandwidth Rat) :
    sliceQty (lam * q) dt (B.scale lam) = lam * sliceQty q dt B := by
  cases B with
  | infinite => rfl
  | finite b =>
    simp only [Bandwidth.scale, sliceQty]
    change fmin (lam * q) ((lam * b) * dt) = lam * fmin q (b * dt)
    rw [Rat.mul_assoc]
    exact rat_fmin_mul_left hlam

theorem bandwidth_scale_eq_zero_iff {lam : Rat} (hlam : (0 : Rat) < lam) (B : Bandwidth Rat) :
    (B.scale lam = .finite 0) ↔ (B = .finite 0) := by
  cases B with
  | infinite => simp [bwScale_inf]
  | finite b => simp [bwScale_finite, rat_mul_eq_zero_iff hlam]

theorem bandwidth_scale_eq_inf_iff (lam : Rat) (B : Bandwidth Rat) :
    (B.scale lam = .infinite) ↔ (B = .infinite) := by
  cases B <;> simp [Bandwidth.scale]

theorem channelStep_scale {lam Q dt w_flow consumed : Rat} (gains : List Rat)
    (B : Bandwidth Rat) (closing : Bool) (hlam : (0 : Rat) < lam) :
    let out := channelStep Q dt w_flow consumed gains B closing
    let outS := channelStep (lam * Q) dt w_flow (lam * consumed) gains (B.scale lam) closing
    outS.dq = lam * out.dq ∧
    outS.q_after = lam * out.q_after ∧
    outS.mu_flow = lam * out.mu_flow ∧
    outS.budget = lam * out.budget ∧
    outS.r_slice = lam * out.r_slice ∧
    outS.mu_matches = out.mu_matches.map (fun x => lam * x) ∧
    outS.mu_rest = lam * out.mu_rest ∧
    outS.q_next = lam * out.q_next :=
  channelStep_scale_homogeneous (α := Rat) lam Q dt w_flow consumed gains B closing (rat_fpos_of_lt hlam)

/-! ## 2. Graph, State, Ledger & Adapter Unit-Rescaling Operators -/

def scaleCoreNode {nM nC : Nat} (lam : Rat) : CoreNode nM nC → CoreNode nM nC
  | .router m               => .router m
  | .lif m th gm            => .lif m (lam * th) gm
  | .worldOut m c ps topoB  => .worldOut m c ps (topoB.scale lam)

theorem scaleCoreNode_measure {nM nC : Nat} (lam : Rat) (nd : CoreNode nM nC) :
    (scaleCoreNode lam nd).measure = nd.measure := by
  cases nd <;> rfl

def scaleCoreEdge {nCV : Nat} (lam : Rat) (e : CoreEdge nCV) : CoreEdge nCV :=
  { e with bandwidth := e.bandwidth.scale lam }

def scaleInEntry {nM nCV : Nat} (lam : Rat) (p : InEntryDef nM nCV) : InEntryDef nM nCV :=
  { p with topoB := p.topoB.scale lam }

theorem corePositiveEdgesOf_scale {nCV : Nat} (lam : Rat) (es : List (CoreEdge nCV)) :
    corePositiveEdgesOf (es.map (scaleCoreEdge lam)) = corePositiveEdgesOf es := by
  unfold corePositiveEdgesOf
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filterMap_cons, scaleCoreEdge, ih]

/-- Uniformly rescales all extensive measure quantities of `cg` by `λ > 0` while keeping
    topology, weights, `reachArr`, and `topoRankArr` strictly identical. -/
def scaleCoreGraph {nM nC nCV : Nat} (lam : Rat) (cg : CoreGraph nM nC nCV) : CoreGraph nM nC nCV where
  nodes := fun v => scaleCoreNode lam (cg.nodes v)
  inEntries := cg.inEntries.map (scaleInEntry lam)
  edges := cg.edges.map (scaleCoreEdge lam)
  reachArr := cg.reachArr
  topoRankArr := cg.topoRankArr
  reachArr_eq := by rw [cg.reachArr_eq, computeCoreReachArr, computeCoreReachArr, corePositiveEdgesOf_scale]
  topoRankArr_eq := cg.topoRankArr_eq

theorem coreReach_scaleCoreGraph {nM nC nCV : Nat} (lam : Rat) (cg : CoreGraph nM nC nCV)
    (u v : Fin nCV) : coreReach (scaleCoreGraph lam cg) u v = coreReach cg u v := rfl

theorem coreTopoRank_scaleCoreGraph {nM nC nCV : Nat} (lam : Rat) (cg : CoreGraph nM nC nCV)
    (v : Fin nCV) : coreTopoRank (scaleCoreGraph lam cg) v = coreTopoRank cg v := rfl

private theorem coreEdgeStage2Rank_scale {nM nC nCV : Nat} (lam : Rat) (cg : CoreGraph nM nC nCV)
    (e : CoreEdge nCV) :
    coreEdgeStage2Rank (scaleCoreGraph lam cg) (scaleCoreEdge lam e) = coreEdgeStage2Rank cg e := rfl

private theorem coreNodeStage2Rank_scale {nM nC nCV : Nat} (lam : Rat) (cg : CoreGraph nM nC nCV)
    (v : Fin nCV) :
    coreNodeStage2Rank (scaleCoreGraph lam cg) v = coreNodeStage2Rank cg v := rfl

theorem coreOutEdges_scale {nM nC nCV : Nat} (lam : Rat) (cg : CoreGraph nM nC nCV) (v : Fin nCV) :
    coreOutEdges (scaleCoreGraph lam cg) v = (coreOutEdges cg v).map (scaleCoreEdge lam) := by
  unfold coreOutEdges scaleCoreGraph
  dsimp only
  induction cg.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filter, scaleCoreEdge]
    cases decide (e.fromNode = v) <;> simp [ih, scaleCoreEdge]

theorem coreExitEdges_scale {nM nC nCV : Nat} (lam : Rat) (cg : CoreGraph nM nC nCV)
    (v : Fin nCV) (ex : ExitKind) :
    coreExitEdges (scaleCoreGraph lam cg) v ex = (coreExitEdges cg v ex).map (scaleCoreEdge lam) := by
  unfold coreExitEdges scaleCoreGraph
  dsimp only
  induction cg.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filter_cons, scaleCoreEdge]
    cases decide (e.fromNode = v ∧ e.exit = some ex) with
    | true => simp only [↓reduceIte, List.map_cons, ih]; rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]

def scaleToken {nM nCV : Nat} {Locus : Type} (lam : Rat) (t : Token nM nCV Locus) : Token nM nCV Locus :=
  { t with amount := lam * t.amount
         , refScale := lam * t.refScale
         , lociWeights := t.lociWeights.map (fun p => (p.1, lam * p.2)) }

def scaleArrival {L : Type} (lam : Rat) (a : IntArrival L) : IntArrival L :=
  { a with amount := lam * a.amount }

def scaleIntBuf {nM nCV : Nat} {Locus : Type} (lam : Rat) (b : IntBuf nM nCV Locus) : IntBuf nM nCV Locus :=
  { b with bandwidth := b.bandwidth.scale lam, q := lam * b.q
         , arrivals := b.arrivals.map (scaleArrival lam)
         , pendingLoci := b.pendingLoci.map (fun p => (p.1, lam * p.2)) }

def scaleInCh {nM nCV : Nat} {Locus : Type} (lam : Rat) (c : InChState nM nCV Locus) : InChState nM nCV Locus :=
  { c with effB := c.effB.scale lam }

def scaleOutCh {nM nC nCV : Nat} {Locus : Type} (lam : Rat) (c : OutChState nM nC nCV Locus) :
    OutChState nM nC nCV Locus :=
  { c with effB := c.effB.scale lam, q := lam * c.q, refScale := lam * c.refScale,
           arrivals := c.arrivals.map (scaleArrival lam) }

def scaleUnhandledCh {nM : Nat} {Locus : Type} (lam : Rat) (u : UnhandledChState nM Locus) :
    UnhandledChState nM Locus :=
  { u with pendingAmt := lam * u.pendingAmt }

def scaleLedger (lam : Rat) (L : MeasureLedger Rat) : MeasureLedger Rat :=
  { inflow := lam * L.inflow
  , convIn := lam * L.convIn
  , convOut := lam * L.convOut
  , absorbed := lam * L.absorbed
  , unhandled := lam * L.unhandled }

def scaleRunState {nM nC nCV : Nat} {Locus : Type} (lam : Rat) (r : RunState nM nC nCV Locus) :
    RunState nM nC nCV Locus :=
  { r with nodeAcc := fun v => lam * r.nodeAcc v
         , nodeCleanAcc := fun v => lam * r.nodeCleanAcc v
         , intBufs := r.intBufs.map (scaleIntBuf lam)
         , inChannels := r.inChannels.map (scaleInCh lam)
         , outChannels := r.outChannels.map (scaleOutCh lam)
         , unhandledChs := r.unhandledChs.map (scaleUnhandledCh lam)
         , pendingTokens := r.pendingTokens.map (scaleToken lam)
         , ledger := fun m => scaleLedger lam (r.ledger m) }

/-! ### Ledger & `RunInv` Preservation Under `scaleRunState` -/

theorem sumNodesAcc_scale {nM nC nCV : Nat} (lam : Rat) (cg : CoreGraph nM nC nCV)
    (acc : Fin nCV → Rat) (m : Fin nM) :
    sumNodesAcc (scaleCoreGraph lam cg) (fun v => lam * acc v) m = lam * sumNodesAcc cg acc m := by
  unfold sumNodesAcc
  have hfold : ∀ (vs : List (Fin nCV)) (init : Rat),
      vs.foldl (fun a v => if (scaleCoreNode lam (cg.nodes v)).measure = m then a + lam * acc v else a) (lam * init) =
      lam * vs.foldl (fun a v => if (cg.nodes v).measure = m then a + acc v else a) init := by
    intro vs; induction vs with
    | nil => intro _; rfl
    | cons v vs ih =>
      intro init
      dsimp only [List.foldl_cons]
      rw [scaleCoreNode_measure]
      by_cases hm : (cg.nodes v).measure = m
      · simp only [hm, ↓reduceIte, ← Rat.mul_add]
        exact ih (init + acc v)
      · simp only [hm, ↓reduceIte]
        exact ih init
  have h := hfold (List.finRange nCV) 0
  rwa [Rat.mul_zero] at h

theorem sumIntBufs_scale {nM nCV : Nat} {Locus : Type} (lam : Rat)
    (bs : List (IntBuf nM nCV Locus)) (m : Fin nM) :
    sumIntBufs (bs.map (scaleIntBuf lam)) m = lam * sumIntBufs bs m := by
  induction bs with
  | nil => simp [sumIntBufs, Rat.mul_zero]
  | cons b bs ih =>
    simp only [List.map_cons, sumIntBufs_cons, scaleIntBuf, ih, Rat.mul_add]
    by_cases hm : b.measureId = m <;> simp [hm, Rat.mul_zero]

theorem sumOutBufs_scale {nM nC nCV : Nat} {Locus : Type} (lam : Rat)
    (cs : List (OutChState nM nC nCV Locus)) (m : Fin nM) :
    sumOutBufs (cs.map (scaleOutCh lam)) m = lam * sumOutBufs cs m := by
  induction cs with
  | nil => simp [sumOutBufs, Rat.mul_zero]
  | cons c cs ih =>
    simp only [List.map_cons, sumOutBufs_cons, scaleOutCh, ih, Rat.mul_add]
    by_cases hm : c.measureId = m <;> simp [hm, Rat.mul_zero]

theorem sumTokens_scale {nM nCV : Nat} {Locus : Type} (lam : Rat)
    (ts : List (Token nM nCV Locus)) (m : Fin nM) :
    sumTokens (ts.map (scaleToken lam)) m = lam * sumTokens ts m := by
  induction ts with
  | nil => simp [sumTokens, Rat.mul_zero]
  | cons t ts ih =>
    simp only [List.map_cons, sumTokens_cons, scaleToken, ih, Rat.mul_add]
    by_cases hm : t.measureId = m <;> simp [hm, Rat.mul_zero]

theorem physicalHeld_scale {nM nC nCV : Nat} {Locus : Type} (lam : Rat)
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (m : Fin nM) :
    physicalHeld (scaleCoreGraph lam cg) (scaleRunState lam r) m = lam * physicalHeld cg r m := by
  simp only [physicalHeld, scaleRunState, sumNodesAcc_scale, sumIntBufs_scale,
             sumOutBufs_scale, sumTokens_scale, Rat.mul_add]

theorem runInv_scale {nM nC nCV : Nat} {Locus : Type} (lam : Rat) (hlam : (0 : Rat) < lam)
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (hinv : RunInv cg r) :
    RunInv (scaleCoreGraph lam cg) (scaleRunState lam r) := by
  have hlam0 : (0 : Rat) ≤ lam := Rat.le_of_lt hlam
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    have hb := hinv.1 m
    unfold LedgerBalanced at hb ⊢
    rw [physicalHeld_scale]
    simp only [scaleRunState, scaleLedger, rat_fadd_eq] at hb ⊢
    rw [← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add]
    exact congrArg (lam * ·) hb
  · refine ⟨fun v => ⟨Rat.mul_nonneg hlam0 (hinv.2.1.1 v).1,
        Rat.mul_nonneg hlam0 (hinv.2.1.1 v).2.1,
        Rat.mul_le_mul_of_nonneg_left (hinv.2.1.1 v).2.2 hlam0⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb; dsimp only [scaleRunState] at hb; rw [List.mem_map] at hb; rcases hb with ⟨b0, hb0, rfl⟩
      exact Rat.mul_nonneg hlam0 (hinv.2.1.2.1 b0 hb0)
    · intro c hc; dsimp only [scaleRunState] at hc; rw [List.mem_map] at hc; rcases hc with ⟨c0, hc0, rfl⟩
      exact Rat.mul_nonneg hlam0 (hinv.2.1.2.2.1 c0 hc0)
    · intro t ht; dsimp only [scaleRunState] at ht; rw [List.mem_map] at ht; rcases ht with ⟨t0, ht0, rfl⟩
      exact Rat.mul_nonneg hlam0 (hinv.2.1.2.2.2.1 t0 ht0)
    · intro m; have hl := hinv.2.1.2.2.2.2.1 m
      exact ⟨Rat.mul_nonneg hlam0 hl.1, Rat.mul_nonneg hlam0 hl.2.1, Rat.mul_nonneg hlam0 hl.2.2.1,
             Rat.mul_nonneg hlam0 hl.2.2.2.1, Rat.mul_nonneg hlam0 hl.2.2.2.2⟩
    · intro u hu; dsimp only [scaleRunState] at hu; rw [List.mem_map] at hu; rcases hu with ⟨u0, hu0, rfl⟩
      have hu0_nn := hinv.2.1.2.2.2.2.2 u0 hu0
      exact ⟨Rat.mul_nonneg hlam0 hu0_nn.1, hu0_nn.2⟩
  · intro hnc c hc hcl
    dsimp only [scaleRunState] at hc hnc
    rw [List.mem_map] at hc; rcases hc with ⟨c0, hc0, rfl⟩
    dsimp only [scaleOutCh] at hcl ⊢
    rw [hinv.2.2.1 hnc c0 hc0 hcl, Rat.mul_zero]
  · have hcid := hinv.2.2.2
    unfold ChannelIdInv allRunChannelIds at hcid ⊢
    have h1 : (r.inChannels.map (scaleInCh lam)).map InChState.channelId = r.inChannels.map InChState.channelId := by
      rw [List.map_map]; rfl
    have h2 : (r.outChannels.map (scaleOutCh lam)).map OutChState.channelId = r.outChannels.map OutChState.channelId := by
      rw [List.map_map]; rfl
    have h3 : (r.unhandledChs.map (scaleUnhandledCh lam)).map UnhandledChState.channelId = r.unhandledChs.map UnhandledChState.channelId := by
      rw [List.map_map]; rfl
    simp only [scaleRunState, h1, h2, h3]
    exact hcid

/-- Lifts a `VerifiedRun cg` into a `VerifiedRun (scaleCoreGraph lam cg)`. -/
def scaleVerifiedRun {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (vr : VerifiedRun cg W Locus) :
    VerifiedRun (scaleCoreGraph lam cg) W Locus where
  world := vr.world
  run := scaleRunState lam vr.run
  inv := runInv_scale lam hlam cg vr.run vr.inv

/-! ## 3. Layer-2 Homogeneous Adapter Contract (`AdapterScalePair` & `scaleAdapter`) -/

/-- **Relational Layer-2 Unit-Rescaling Contract (`AdapterScalePair adp1 adp2 lam`)**:
    Relates an adapter `adp1` operating in base units to an adapter `adp2` operating in `λ`-rescaled
    units (`m ↦ λ · m`, `λ > 0`):
    1. `mergeLoci` is invariant under multiplying all weights by `λ` (for `adp2 = adp1`, this IS
       Layer-2 `ScaleInvariantMergeLoci`);
    2. `openChannel` maps `topologyBandwidth.scale lam` to `(w1, { r1 with effectiveB := r1.effectiveB.scale lam })`;
    3. `stepChannel` maps `budget.scale lam` to `(w1, { r1 with amount := lam * r1.amount })` — including
       unbounded (`B = ∞`) world sources whose physical supply scales by `λ` in the new units;
    4. `closeChannel` is identical;
    5. `onDiagnostic` leaves `world` invariant under `λ`-rescaling of measure-valued diagnostic
       fields `(reported, clamped)` on `BANDWIDTH_CLAMPED` / `SUPPLIED_CLAMPED` / `CONSUMED_CLAMPED`,
       and is identical on dimensionless diagnostics (`MAX_ACTIVATIONS_EXCEEDED`, `MATCH_GAIN_SUM_CLAMPED`). -/
def AdapterScalePair {nM nC : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) : Prop :=
  (∀ (w : W) (xs : List (Locus × Rat)),
    adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs) ∧
  (∀ (w : W) (info : ChannelOpenInfo nM nC Locus),
    let (w1, r1) := adp1.openChannel w info
    adp2.openChannel w { info with topologyBandwidth := info.topologyBandwidth.scale lam } =
      (w1, { r1 with effectiveB := r1.effectiveB.scale lam })) ∧
  (∀ (w : W) (info : ChannelStepInfo nM nC Locus),
    let (w1, r1) := adp1.stepChannel w info
    adp2.stepChannel w { info with budget := info.budget.scale lam } =
      (w1, { r1 with amount := lam * r1.amount })) ∧
  (adp2.closeChannel = adp1.closeChannel) ∧
  (∀ (w : W) (d : Diagnostic),
    ((d.code = .bandwidthClamped ∨ d.code = .suppliedClamped ∨ d.code = .consumedClamped) →
      adp2.onDiagnostic w { d with reported := lam * d.reported, clamped := lam * d.clamped } =
        adp1.onDiagnostic w d) ∧
    ((d.code = .activationLimitHit ∨ d.code = .matchGainClamped) →
      adp2.onDiagnostic w d = adp1.onDiagnostic w d))

/-- **Canonical Unit-Rescaled Adapter (`scaleAdapter lam adp`)**: expresses ANY physical world
    adapter `adp` in `λ`-rescaled measure units (`1 old unit = λ new units`) by converting incoming
    bandwidths/budgets by `λ⁻¹` and outgoing effective bandwidths/amounts by `λ`. -/
def scaleAdapter {nM nC : Nat} {W Locus : Type} (lam : Rat) (adp : Adapter nM nC W Locus) :
    Adapter nM nC W Locus where
  openChannel w info :=
    let (w1, r1) := adp.openChannel w { info with topologyBandwidth := info.topologyBandwidth.scale lam⁻¹ }
    (w1, { r1 with effectiveB := r1.effectiveB.scale lam })
  stepChannel w info :=
    let (w1, r1) := adp.stepChannel w { info with budget := info.budget.scale lam⁻¹ }
    (w1, { r1 with amount := lam * r1.amount })
  closeChannel := adp.closeChannel
  mergeLoci w xs := adp.mergeLoci w xs
  onDiagnostic w d :=
    match d.code with
    | .bandwidthClamped | .suppliedClamped | .consumedClamped =>
      adp.onDiagnostic w { d with reported := lam⁻¹ * d.reported, clamped := lam⁻¹ * d.clamped }
    | .activationLimitHit | .matchGainClamped =>
      adp.onDiagnostic w d

/-- **Universal Constructive Bridge**: For ANY adapter `adp` with `ScaleInvariantMergeLoci adp`
    and ANY `λ > 0` (with NO restriction on bound concepts or `B = ∞` world sources!),
    `(adp, scaleAdapter lam adp)` unconditionally satisfies `AdapterScalePair adp (scaleAdapter lam adp) lam`. -/
theorem scaleAdapter_pair {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ScaleInvariantMergeLoci adp) :
    AdapterScalePair adp (scaleAdapter lam adp) lam := by
  have hne : lam ≠ 0 := (Rat.ne_of_lt hlam).symm
  refine ⟨fun w xs => hmerge w lam hlam xs, ?_, ?_, rfl, ?_⟩
  · intro w info
    dsimp only [scaleAdapter]
    rw [bwScale_inv_cancel hlam]
  · intro w info
    dsimp only [scaleAdapter]
    rw [bwScale_inv_cancel hlam]
  · intro w d
    cases d with
    | mk code ch rep cl =>
      constructor
      · intro hc
        dsimp only [scaleAdapter] at hc ⊢
        rcases hc with rfl | rfl | rfl <;>
          simp only [← Rat.mul_assoc, Rat.inv_mul_cancel lam hne, Rat.one_mul]
      · intro hc
        dsimp only [scaleAdapter] at hc ⊢
        rcases hc with rfl | rfl <;> rfl

private theorem matchList_eq_of_map_eq {Locus : Type} (xs ys : List (MatchReport Locus))
    (h : xs.map (fun m => (m.hitLocus, m.gain)) = ys.map (fun m => (m.hitLocus, m.gain))) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      cases x; cases y; dsimp only at h
      rcases h with ⟨⟨rfl, rfl⟩, htail⟩
      rw [ih ys htail]

/-- **Same-Adapter Unbound Bridge**: When all concepts are unbound (`concepts c = none`),
    `ScaleInvariantMergeLoci` + `DimensionallySoundUnbound` directly discharges the `mergeLoci`
    and `OUT(concept)` clauses of self-homogeneity `AdapterScalePair adp adp lam`! -/
theorem adapterScalePair_self_of_dimensionallySoundUnbound {nM nC : Nat} {W Locus : Type}
    (concepts : Fin nC → Option (Fin nM)) (adp : Adapter nM nC W Locus)
    (lam : Rat) (hlam : (0 : Rat) < lam)
    (hAllUnbound : ∀ c : Fin nC, concepts c = none)
    (hmerge : ScaleInvariantMergeLoci adp)
    (hunb : DimensionallySoundUnbound concepts adp)
    (hNoneOpen : ∀ (w : W) (info : ChannelOpenInfo nM nC Locus), info.conceptId = none →
      let (w1, r1) := adp.openChannel w info
      adp.openChannel w { info with topologyBandwidth := info.topologyBandwidth.scale lam } =
        (w1, { r1 with effectiveB := r1.effectiveB.scale lam }))
    (hNoneStep : ∀ (w : W) (info : ChannelStepInfo nM nC Locus), info.conceptId = none →
      let (w1, r1) := adp.stepChannel w info
      adp.stepChannel w { info with budget := info.budget.scale lam } =
        (w1, { r1 with amount := lam * r1.amount }))
    (hDiag : ∀ (w : W) (d : Diagnostic),
      (d.code = .bandwidthClamped ∨ d.code = .suppliedClamped ∨ d.code = .consumedClamped) →
      adp.onDiagnostic w { d with reported := lam * d.reported, clamped := lam * d.clamped } =
        adp.onDiagnostic w d) :
    AdapterScalePair adp adp lam := by
  refine ⟨fun w xs => hmerge w lam hlam xs, ?_, ?_, rfl, fun w d => ⟨hDiag w d, fun _ => rfl⟩⟩
  · intro w info
    cases hc : info.conceptId with
    | none =>
      have h := hNoneOpen w info hc
      rwa [hc] at h
    | some c =>
      have hu := (hunb c (hAllUnbound c) lam hlam).1 w info hc
      cases h1 : adp.openChannel w info with
      | mk w1 r1 =>
        cases h2 : adp.openChannel w { info with topologyBandwidth := info.topologyBandwidth.scale lam } with
        | mk w2 r2 =>
          simp only [h1, h2] at hu
          cases r1; cases r2; dsimp only at hu ⊢
          rcases hu with ⟨rfl, rfl, rfl, rfl⟩
          rwa [hc] at h2
  · intro w info
    cases hc : info.conceptId with
    | none =>
      have h := hNoneStep w info hc
      rwa [hc] at h
    | some c =>
      have hu := (hunb c (hAllUnbound c) lam hlam).2 w info hc
      cases h1 : adp.stepChannel w info with
      | mk w1 r1 =>
        cases h2 : adp.stepChannel w { info with budget := info.budget.scale lam } with
        | mk w2 r2 =>
          simp only [h1, h2] at hu
          cases r1; cases r2; dsimp only at hu ⊢
          rcases hu with ⟨rfl, rfl, rfl, hml, rfl⟩
          have hmeq := matchList_eq_of_map_eq _ _ hml
          rw [hmeq] at h2
          rwa [hc] at h2

/-! ## 4. Atomic Primitive Scaling Lemmas -/

private theorem ledgerInflow_scale {nM : Nat} (lam : Rat) (ls : Fin nM → MeasureLedger Rat) (m0 : Fin nM) (s : Rat) :
    ledgerInflow (fun m => scaleLedger lam (ls m)) m0 (lam * s) =
    fun m => scaleLedger lam (ledgerInflow ls m0 s m) := by
  funext m; unfold ledgerInflow scaleLedger
  by_cases hm : m = m0 <;> simp [hm, rat_fadd_eq, Rat.mul_add]

private theorem ledgerUnhandled_scale {nM : Nat} (lam : Rat) (ls : Fin nM → MeasureLedger Rat) (m0 : Fin nM) (d : Rat) :
    ledgerUnhandled (fun m => scaleLedger lam (ls m)) m0 (lam * d) =
    fun m => scaleLedger lam (ledgerUnhandled ls m0 d m) := by
  funext m; unfold ledgerUnhandled scaleLedger
  by_cases hm : m = m0 <;> simp [hm, rat_fadd_eq, Rat.mul_add]

private theorem ledgerConvertHop_scale {nM : Nat} (lam : Rat) (ls : Fin nM → MeasureLedger Rat)
    (u v : Fin nM) (rate loss amt : Rat) :
    ledgerConvertHop (fun m => scaleLedger lam (ls m)) u v rate loss (lam * amt) =
    fun m => scaleLedger lam (ledgerConvertHop ls u v rate loss amt m) := by
  funext m; unfold ledgerConvertHop scaleLedger
  have hr : rate * (lam * amt) = lam * (rate * amt) := by rw [← Rat.mul_assoc, Rat.mul_comm rate lam, Rat.mul_assoc]
  have hl : loss * (lam * amt) = lam * (loss * amt) := by rw [← Rat.mul_assoc, Rat.mul_comm loss lam, Rat.mul_assoc]
  have h1l : (1 - loss) * (lam * amt) = lam * ((1 - loss) * amt) := by rw [← Rat.mul_assoc, Rat.mul_comm (1 - loss) lam, Rat.mul_assoc]
  by_cases huv : u = v
  · subst huv; by_cases hm : m = u <;>
      simp [hm, rat_fadd_eq, rat_fsub_eq, rat_fmul_eq, rat_fone_eq, hr, hl, h1l, Rat.mul_add]
  · by_cases hu : m = u
    · subst hu; simp [huv, rat_fadd_eq, rat_fsub_eq, rat_fmul_eq, rat_fone_eq, hl, h1l, Rat.mul_add]
    · by_cases hv : m = v
      · subst hv
        simp [hu, rat_fadd_eq, rat_fmul_eq, hr, Rat.mul_add]
      · simp [hu, hv]

private theorem ledgerWorldSettle_scale {nM : Nat} (lam : Rat) (ls : Fin nM → MeasureLedger Rat)
    (m0 : Fin nM) (cons unh : Rat) :
    ledgerWorldSettle (fun m => scaleLedger lam (ls m)) m0 (lam * cons) (lam * unh) =
    fun m => scaleLedger lam (ledgerWorldSettle ls m0 cons unh m) := by
  funext m; unfold ledgerWorldSettle scaleLedger
  by_cases hm : m = m0 <;> simp [hm, rat_fadd_eq, Rat.mul_add]

private theorem tokenWeightedLoci_scale {nM nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (t : Token nM nCV Locus) (sc : Rat) :
    tokenWeightedLoci (scaleToken lam t) sc =
    (tokenWeightedLoci t sc).map (fun p => (p.1, lam * p.2)) := by
  unfold tokenWeightedLoci scaleToken
  dsimp only
  have hmap_filter : ∀ (raw : List (Locus × Rat)),
      ((raw.map (fun p => (p.1, lam * p.2))).map (fun p => (p.1, sc * p.2))).filter (fun p => decide (p.2 > 0)) =
      ((raw.map (fun p => (p.1, sc * p.2))).filter (fun p => decide (p.2 > 0))).map (fun p => (p.1, lam * p.2)) := by
    intro raw; induction raw with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.filter_cons]
      have hcomm : sc * (lam * p.2) = lam * (sc * p.2) := by
        rw [← Rat.mul_assoc, Rat.mul_comm sc lam, Rat.mul_assoc]
      rw [hcomm]
      have hpos : decide (lam * (sc * p.2) > 0) = decide (sc * p.2 > 0) := by
        by_cases h : sc * p.2 > 0
        · simp [h, (rat_mul_pos_iff hlam).mpr h]
        · have h' : ¬ (lam * (sc * p.2) > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
          simp [h, h']
      rw [hpos]
      cases decide (sc * p.2 > 0) with
      | true => simp only [↓reduceIte, List.map_cons, ih]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]
  cases hlw : t.lociWeights with
  | nil =>
    simp only [List.map_nil]
    have h1 := hmap_filter [(t.locus, t.amount)]
    simpa using h1
  | cons p ps =>
    simp only [List.map_cons]
    have h1 := hmap_filter (p :: ps)
    simpa using h1

private theorem resolvePoolLocus_scale {nM nC : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (fb : Locus) (existing : Option (Locus × Rat)) (incoming : List (Locus × Rat)) :
    resolvePoolLocus adp2 w fb
      (existing.map (fun p => (p.1, lam * p.2)))
      (incoming.map (fun p => (p.1, lam * p.2))) =
    resolvePoolLocus adp1 w fb existing incoming := by
  have hmatch : ∀ (xs : List (Locus × Rat)),
      (match xs.map (fun p => (p.1, lam * p.2)) with
       | [] => (w, fb)
       | [(loc, _)] => (w, loc)
       | ps => adp2.mergeLoci w ps) =
      (match xs with
       | [] => (w, fb)
       | [(loc, _)] => (w, loc)
       | ps => adp1.mergeLoci w ps) := by
    intro xs
    cases xs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b rest' =>
        simp only [List.map_cons]
        have hm := hmerge w (a :: b :: rest')
        simpa [List.map_cons] using hm
  have hfilt : ∀ xs : List (Locus × Rat),
      (xs.map (fun p => (p.1, lam * p.2))).filter (fun p => decide (p.2 > 0)) =
      (xs.filter (fun p => decide (p.2 > 0))).map (fun p => (p.1, lam * p.2)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      have hp : decide (lam * x.2 > 0) = decide (x.2 > 0) :=
        decide_eq_decide.mpr (rat_mul_pos_iff hlam)
      rw [hp]; cases decide (x.2 > 0) <;> simp [ih]
  unfold resolvePoolLocus
  rw [hfilt incoming]
  cases existing with
  | none =>
    simp only [Option.map_none, List.nil_append]
    exact hmatch (incoming.filter (fun p => decide (p.2 > 0)))
  | some p =>
    rcases p with ⟨eloc, ew⟩
    simp only [Option.map_some]
    by_cases h : ew > 0
    · simp only [h, (rat_mul_pos_iff hlam).mpr h, decide_true, ↓reduceIte, List.cons_append, List.nil_append]
      exact hmatch ((eloc, ew) :: incoming.filter (fun p => decide (p.2 > 0)))
    · have h' : ¬ (lam * ew > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
      simp only [h, h', decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact hmatch (incoming.filter (fun p => decide (p.2 > 0)))

private theorem recordArrival_scale {L : Type} {lam : Rat} (hl : 0 < lam) (loc : L)
    (q rem span : Rat) (xs : List (IntArrival L)) :
    recordArrival loc (lam * q) rem span (xs.map (scaleArrival lam)) =
      (recordArrival loc q rem span xs).map (scaleArrival lam) := by
  simp only [recordArrival, rat_mul_gt_zero_iff hl]
  split <;> rfl

theorem pipeSchedule_scale {nM nCV : Nat} {L : Type} {lam : Rat} (hl : 0 < lam)
    (b : IntBuf nM nCV L) : pipeSchedule (scaleIntBuf lam b) = pipeSchedule b := by
  unfold pipeSchedule
  dsimp only [scaleIntBuf]
  cases b.bandwidth <;> simp only [List.map_map, Function.comp_def, scaleArrival,
    rat_mul_div_mul_left hl, rat_mul_gt_zero_iff hl, bwScale_finite, bwScale_inf]

theorem outPipeSchedule_scale {nM nC nCV : Nat} {L : Type} {lam : Rat} (hl : 0 < lam)
    (c : OutChState nM nC nCV L) (dt : Rat) (bw : Bandwidth Rat) (dq : Rat) :
    outPipeSchedule (scaleOutCh lam c) dt (bw.scale lam) (lam * dq) = outPipeSchedule c dt bw dq := by
  unfold outPipeSchedule
  dsimp only [scaleOutCh]
  rw [rat_mul_div_mul_left hl]
  congr 1
  exact pipeSchedule_scale hl
    { edgeId := c.channelId, targetNode := c.nodeId, measureId := c.measureId,
      bandwidth := bw, q := c.q, locus := c.locus, availDt := dt, arrivals := c.arrivals }

theorem outSupport_scale {nM nC nCV : Nat} {L : Type} {lam : Rat} (hl : 0 < lam)
    (c : OutChState nM nC nCV L) (dt : Rat) (bw : Bandwidth Rat) :
    outSupport (scaleOutCh lam c) dt (bw.scale lam) = outSupport c dt bw := by
  unfold outSupport
  change (if c.streamKey.isNone then [] else
    outPipeSchedule (scaleOutCh lam c) dt (bw.scale lam) (sliceQty (lam * c.q) dt (bw.scale lam))) = _
  rw [sliceQty_scale hl, outPipeSchedule_scale hl]

theorem serviceDuration_scale {lam : Rat} (hl : 0 < lam) (ps : List PipePiece)
    (bw : Bandwidth Rat) (q active : Rat) :
    serviceDuration ps (bw.scale lam) (lam * q) active = serviceDuration ps bw q active := by
  cases bw with
  | infinite => rfl
  | finite _ => simp only [serviceDuration, bwScale_finite, Rat.mul_assoc, rat_mul_div_mul_left hl]

private theorem addToIntBuf_scale {nM nC nCV : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (_hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (edgeId : Nat) (m0 : Fin nM) (share : Rat) (loc : Locus) (remDt span : Rat)
    (bufs : List (IntBuf nM nCV Locus)) :
    addToIntBuf adp2 w edgeId m0 (lam * share) loc remDt span (bufs.map (scaleIntBuf lam)) =
    (addToIntBuf adp1 w edgeId m0 share loc remDt span bufs).map (fun p => (p.1, p.2.map (scaleIntBuf lam))) := by
  induction bufs with
  | nil => rfl
  | cons ib ibs ih =>
    simp only [List.map_cons, addToIntBuf]
    by_cases hc : ib.edgeId = edgeId ∧ ib.measureId = m0
    · simp only [scaleIntBuf, recordArrival_scale hlam, hc, and_self, ↓reduceIte, Option.map_some, List.map_cons]
      have hq : (lam * ib.q > 0) ↔ (ib.q > 0) := rat_mul_pos_iff hlam
      have hemp : (ib.pendingLoci.map (fun p => (p.1, lam * p.2))).isEmpty = ib.pendingLoci.isEmpty := by
        cases ib.pendingLoci <;> rfl
      by_cases hpos : ib.q > 0
      · simp only [hpos, hq.mpr hpos, ↓reduceIte, hemp, Rat.mul_add, List.map_append, List.map_cons, List.map_nil]
        cases ib.pendingLoci <;> simp
      · have hnot : ¬ (lam * ib.q > 0) := fun hp => hpos (hq.mp hp)
        simp only [hpos, hnot, ↓reduceIte, Rat.mul_add, List.map_cons, List.map_nil]
    · simp only [scaleIntBuf]
      have hnc : ¬ (ib.edgeId = edgeId ∧ ib.measureId = m0) := hc
      simp only [hnc, ↓reduceIte, ih]
      cases addToIntBuf adp1 w edgeId m0 share loc remDt span ibs <;> rfl

private theorem stepOneIntBufList_scale {nM nC nCV : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (eid : Nat) (bs : List (IntBuf nM nCV Locus)) :
    stepOneIntBufList adp2 w eid (bs.map (scaleIntBuf lam)) =
    let p := stepOneIntBufList adp1 w eid bs
    (p.1, p.2.1.map (scaleIntBuf lam), p.2.2.map (scaleToken lam)) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, stepOneIntBufList]
    by_cases he : b.edgeId = eid
    · have hts : ∀ loc : Locus, (pipeSchedule b).map (pipeToken (scaleIntBuf lam b) loc) =
          ((pipeSchedule b).map (pipeToken b loc)).map (scaleToken lam) := by
        intro loc
        simp [List.map_map, Function.comp_def, pipeToken, scaleIntBuf, scaleToken, Rat.mul_assoc]
      simp only [pipeSchedule_scale hlam, hts]
      simp only [scaleIntBuf, he, ↓reduceIte, Rat.mul_assoc lam b.q, ← rat_mul_sub, rat_mul_eq_zero_iff hlam]
      by_cases hz : b.q * pipeVolume (pipeSchedule b) = 0
      · simp [hz, scaleIntBuf]
      · simp only [hz, ↓reduceIte]
        have hraw : (if (b.pendingLoci.map (fun p => (p.1, lam * p.2))).isEmpty = true then [(b.locus, lam * b.q)]
                     else b.pendingLoci.map (fun p => (p.1, lam * p.2))) =
                    (if b.pendingLoci.isEmpty = true then [(b.locus, b.q)] else b.pendingLoci).map (fun p => (p.1, lam * p.2)) := by
          cases b.pendingLoci <;> rfl
        rw [hraw]
        have hrp := resolvePoolLocus_scale adp1 adp2 lam hlam hmerge w b.locus none
          (if b.pendingLoci.isEmpty = true then [(b.locus, b.q)] else b.pendingLoci)
        simp only [Option.map_none] at hrp
        rw [hrp]
        have hq' : (lam * (b.q - b.q * pipeVolume (pipeSchedule b)) > 0) ↔
                   (b.q - b.q * pipeVolume (pipeSchedule b) > 0) :=
          rat_mul_pos_iff hlam
        by_cases hpos : b.q - b.q * pipeVolume (pipeSchedule b) > 0
        · simp [hpos, hq'.mpr hpos, scaleIntBuf]
        · have hnot : ¬ (lam * (b.q - b.q * pipeVolume (pipeSchedule b)) > 0) :=
            fun hh => hpos (hq'.mp hh)
          simp [hpos, hnot, scaleIntBuf]
    · simp only [scaleIntBuf, he, ↓reduceIte, ih, List.map_cons]

private theorem refillOutCh_scale {nM nC nCV : Nat} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (t : Token nM nCV Locus) (tickDt : Rat)
    (cs : List (OutChState nM nC nCV Locus)) :
    refillOutCh adp2 w (scaleToken lam t) tickDt (cs.map (scaleOutCh lam)) =
    (refillOutCh adp1 w t tickDt cs).map (fun p => (p.1, p.2.1.map (scaleOutCh lam), p.2.2)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, refillOutCh]
    by_cases hc : t.isContinuous = true ∧ (!c.closed) = true ∧ c.nodeId = t.targetNode ∧ c.measureId = t.measureId ∧ c.streamKey = some t.streamKey
    · have hfb : (if lam * c.q > 0 then c.locus else t.locus) = (if c.q > 0 then c.locus else t.locus) := by
        by_cases h : c.q > 0
        · simp [h, (rat_mul_pos_iff hlam).mpr h]
        · have h' : ¬ (lam * c.q > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
          simp [h, h']
      have htw := tokenWeightedLoci_scale lam hlam t 1
      have hrp := resolvePoolLocus_scale adp1 adp2 lam hlam hmerge w (if c.q > 0 then c.locus else t.locus)
                    (some (c.locus, c.q)) (tokenWeightedLoci t 1)
      simp only [Option.map_some] at hrp
      have hcond2 : (scaleToken lam t).isContinuous = true ∧ (!(scaleOutCh lam c).closed) = true ∧
          (scaleOutCh lam c).nodeId = (scaleToken lam t).targetNode ∧
          (scaleOutCh lam c).measureId = (scaleToken lam t).measureId ∧
          (scaleOutCh lam c).streamKey = some (scaleToken lam t).streamKey := hc
      simp only [hc, hcond2]
      have hloc_eq :
          resolvePoolLocus adp2 w (if (scaleOutCh lam c).q > 0 then (scaleOutCh lam c).locus else (scaleToken lam t).locus)
            (some ((scaleOutCh lam c).locus, (scaleOutCh lam c).q)) (tokenWeightedLoci (scaleToken lam t) 1) =
          resolvePoolLocus adp1 w (if c.q > 0 then c.locus else t.locus) (some (c.locus, c.q)) (tokenWeightedLoci t 1) := by
        rw [htw]
        change resolvePoolLocus adp2 w (if lam * c.q > 0 then c.locus else t.locus)
                 (some (c.locus, lam * c.q)) ((tokenWeightedLoci t 1).map (fun p => (p.1, lam * p.2))) = _
        rw [hfb]; exact hrp
      rw [hloc_eq]
      dsimp only [scaleOutCh, scaleToken]
      simp only [recordArrival_scale hlam, refillRejections, rat_mul_gt_zero_iff hlam]
      by_cases hq : c.q > 0
      · simp only [hq, ↓reduceIte, rat_fmax_mul_left hlam, ← Rat.mul_add]; rfl
      · simp only [hq, ↓reduceIte, ← Rat.mul_add]; rfl
    · have hcond2 : ¬ ((scaleToken lam t).isContinuous = true ∧ (!(scaleOutCh lam c).closed) = true ∧
          (scaleOutCh lam c).nodeId = (scaleToken lam t).targetNode ∧
          (scaleOutCh lam c).measureId = (scaleToken lam t).measureId ∧
          (scaleOutCh lam c).streamKey = some (scaleToken lam t).streamKey) := hc
      simp only [hc, hcond2, ↓reduceIte, ih]
      cases refillOutCh adp1 w t tickDt cs <;> rfl

private theorem splitActiveOutCh_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (cid : Nat) (cs : List (OutChState nM nC nCV Locus)) :
    splitActiveOutCh cid (cs.map (scaleOutCh lam)) =
    (splitActiveOutCh cid cs).map (fun p => (p.1.map (scaleOutCh lam), scaleOutCh lam p.2.1, p.2.2.map (scaleOutCh lam))) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, splitActiveOutCh, scaleOutCh]
    by_cases hc : c.channelId = cid ∧ (!c.closed) = true
    · simp [hc]
    · simp only [hc, ↓reduceIte, ih]
      cases splitActiveOutCh cid cs <;> rfl

private theorem emitUnhandled_scale {nM nC : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (w : W) (nextId : Nat)
    (chs : List (UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat) (loc : Locus)
    (pk : Option UnhandledKey) (srcTag ctxId runId : Nat) :
    emitUnhandled adp2 w nextId (chs.map (scaleUnhandledCh lam)) m dTau (lam * amt) loc pk srcTag ctxId runId =
    let eu := emitUnhandled adp1 w nextId chs m dTau amt loc pk srcTag ctxId runId
    (eu.1, eu.2.1, eu.2.2.map (scaleUnhandledCh lam)) := by
  rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
  rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
  dsimp only [AdapterScalePair] at hdim
  unfold emitUnhandled
  by_cases hle : amt ≤ 0
  · simp [hle, (rat_mul_le_zero_iff hlam).mpr hle]
  · have hle' : ¬ (lam * amt ≤ 0) := fun hh => hle ((rat_mul_le_zero_iff hlam).mp hh)
    simp only [hle, hle', ↓reduceIte]
    cases pk with
    | none =>
      have hop := hdim.2.1 w
        { channel := mkCh ctxId runId nextId, direction := .out, measureId := m, conceptId := none
        , params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := srcTag }
      rw [bwScale_inf] at hop
      cases h1o : o1 w
        { channel := mkCh ctxId runId nextId, direction := .out, measureId := m, conceptId := none
        , params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := srcTag } with
      | mk w1 r1 =>
        simp only [h1o] at hop
        have hst := hdim.2.2.1 w1
          { channel := mkCh ctxId runId nextId, direction := .out, measureId := m, conceptId := none
          , params := [], dTau := dTau, budget := .finite amt, locus := loc, sourceTag := srcTag }
        rw [bwScale_finite] at hst
        cases hstep : s1 w1
          { channel := mkCh ctxId runId nextId, direction := .out, measureId := m, conceptId := none
          , params := [], dTau := dTau, budget := .finite amt, locus := loc, sourceTag := srcTag } with
        | mk w2 r2 =>
          simp only [hstep] at hst
          dsimp only
          rw [hop, hst, hdim.2.2.2.1]
    | some key =>
      dsimp only
      have hfind : (chs.map (scaleUnhandledCh lam)).find? (fun c => !c.closed ∧ c.key = key ∧ c.measureId = m) =
                   (chs.find? (fun c => !c.closed ∧ c.key = key ∧ c.measureId = m)).map (scaleUnhandledCh lam) := by
        induction chs with
        | nil => rfl
        | cons u us ih =>
          simp only [List.map_cons, List.find?_cons]
          have hd : decide ((!(scaleUnhandledCh lam u).closed) = true ∧ (scaleUnhandledCh lam u).key = key ∧ (scaleUnhandledCh lam u).measureId = m) =
                    decide ((!u.closed) = true ∧ u.key = key ∧ u.measureId = m) := rfl
          rw [hd]
          cases decide ((!u.closed) = true ∧ u.key = key ∧ u.measureId = m) with
          | true => rfl
          | false => exact ih
      rw [hfind]
      cases hf : chs.find? (fun c => !c.closed ∧ c.key = key ∧ c.measureId = m) with
      | none =>
        simp only [Option.map_none]
        have hop := hdim.2.1 w
          { channel := mkCh ctxId runId nextId, direction := .out, measureId := m, conceptId := none
          , params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := srcTag }
        rw [bwScale_inf] at hop
        cases h1o : o1 w
          { channel := mkCh ctxId runId nextId, direction := .out, measureId := m, conceptId := none
          , params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := srcTag } with
        | mk w1 r1 =>
          simp only [h1o] at hop
          rw [hop]
          simp only [List.map_append, List.map_singleton, scaleUnhandledCh]
      | some ex =>
        simp only [Option.map_some]
        have hml : (if (scaleUnhandledCh lam ex).pendingAmt > 0 then m2 w [((scaleUnhandledCh lam ex).locus, (scaleUnhandledCh lam ex).pendingAmt), (loc, lam * amt)] else (w, loc)) =
                   (if ex.pendingAmt > 0 then m1 w [(ex.locus, ex.pendingAmt), (loc, amt)] else (w, loc)) := by
          dsimp only [scaleUnhandledCh]
          by_cases hp : ex.pendingAmt > 0
          · simp only [hp, (rat_mul_pos_iff hlam).mpr hp, ↓reduceIte]
            have hm := hdim.1 w [(ex.locus, ex.pendingAmt), (loc, amt)]
            simpa using hm
          · have hp' : ¬ (lam * ex.pendingAmt > 0) := fun hh => hp ((rat_mul_pos_iff hlam).mp hh)
            simp only [hp, hp', ↓reduceIte]
        rw [hml]
        cases (if ex.pendingAmt > 0 then m1 w [(ex.locus, ex.pendingAmt), (loc, amt)] else (w, loc)) with
        | mk w1 loc' =>
          simp only [Prod.mk.injEq, true_and]
          rw [List.map_map, List.map_map]
          apply List.map_congr_left; intro u _
          dsimp only [Function.comp]
          by_cases hcid : u.channelId = ex.channelId
          · simp only [hcid, ↓reduceIte, scaleUnhandledCh, Rat.mul_add]
          · simp only [hcid, ↓reduceIte, scaleUnhandledCh]

private theorem cleanWeightSum_scale {nCV : Nat} (lam : Rat) (es : List (CoreEdge nCV)) :
    cleanWeightSum (es.map (scaleCoreEdge lam)) = cleanWeightSum es := by
  unfold cleanWeightSum
  have hmap_w : (es.map (scaleCoreEdge lam)).map (fun e => (e, clampNonneg e.weight)) =
                (es.map (fun e => (e, clampNonneg e.weight))).map (fun p => (scaleCoreEdge lam p.1, p.2)) := by
    rw [List.map_map, List.map_map]; rfl
  have hsum : ∀ (xs : List (CoreEdge nCV × Rat)) (init : Rat),
      (xs.map (fun p => (scaleCoreEdge lam p.1, p.2))).foldl (fun a p => a + p.2) init =
      xs.foldl (fun a p => a + p.2) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons p ps ih => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih _
  rw [hmap_w, hsum]

private theorem allocateEdges_scale {nCV : Nat} (lam amt : Rat) (es : List (CoreEdge nCV)) :
    allocateEdges (es.map (scaleCoreEdge lam)) (lam * amt) =
    let al := allocateEdges es amt
    (al.1.map (fun p => (scaleCoreEdge lam p.1, lam * p.2)), lam * al.2) := by
  have hmap_w : (es.map (scaleCoreEdge lam)).map (fun e => (e, clampNonneg e.weight)) =
                (es.map (fun e => (e, clampNonneg e.weight))).map (fun p => (scaleCoreEdge lam p.1, p.2)) := by
    rw [List.map_map, List.map_map]; rfl
  have hsum : ∀ (xs : List (CoreEdge nCV × Rat)) (init : Rat),
      (xs.map (fun p => (scaleCoreEdge lam p.1, p.2))).foldl (fun a p => a + p.2) init =
      xs.foldl (fun a p => a + p.2) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons p ps ih => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih _
  unfold allocateEdges
  rw [hmap_w]; dsimp only; rw [hsum]
  split
  · simp only [Prod.mk.injEq]
    refine ⟨?_, by rw [← Rat.mul_assoc, Rat.mul_comm (1 - _) lam, Rat.mul_assoc]⟩
    simp only [List.map_map]
    apply List.map_congr_left; intro e _; dsimp only [Function.comp]
    rw [← Rat.mul_assoc, Rat.mul_comm (clampNonneg e.weight) lam, Rat.mul_assoc]
  · simp only [Prod.mk.injEq]
    refine ⟨?_, by rw [Rat.mul_zero]⟩
    simp only [List.map_map]
    apply List.map_congr_left; intro e _; dsimp only [Function.comp]
    rw [← Rat.mul_assoc, Rat.mul_comm (clampNonneg e.weight / _) lam, Rat.mul_assoc]

private theorem allocateFlow_scale {nCV : Nat} (lam dq : Rat) (es : List (CoreEdge nCV)) :
    allocateFlow (es.map (scaleCoreEdge lam)) (lam * dq) =
    (allocateFlow es dq).map (fun p => (scaleCoreEdge lam p.1, lam * p.2)) := by
  have hmap_w : (es.map (scaleCoreEdge lam)).map (fun e => (e, clampNonneg e.weight)) =
                (es.map (fun e => (e, clampNonneg e.weight))).map (fun p => (scaleCoreEdge lam p.1, p.2)) := by
    rw [List.map_map, List.map_map]; rfl
  have hsum : ∀ (xs : List (CoreEdge nCV × Rat)) (init : Rat),
      (xs.map (fun p => (scaleCoreEdge lam p.1, p.2))).foldl (fun a p => a + p.2) init =
      xs.foldl (fun a p => a + p.2) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons p ps ih => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih _
  unfold allocateFlow
  rw [hmap_w]; dsimp only; rw [hsum]
  split
  · simp only [List.map_map]
    apply List.map_congr_left; intro e _; dsimp only [Function.comp]
    rw [← Rat.mul_assoc, Rat.mul_comm (clampNonneg e.weight) lam, Rat.mul_assoc]
  · simp only [List.map_map]
    apply List.map_congr_left; intro e _; dsimp only [Function.comp]
    rw [← Rat.mul_assoc, Rat.mul_comm (clampNonneg e.weight / _) lam, Rat.mul_assoc]

private theorem routeAllocated_scale {nM nC nCV : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (m0 : Fin nM) (loc : Locus)
    (isCont : Bool) (sk : StreamKey) (remDt : Rat) (allocs : List (CoreEdge nCV × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (nzh : Nat) (refS : Rat) (zeroRej : List (ZeroVisit nCV Locus))
    (spanDt : Option Rat := none) (cleanCredit : Bool := true) :
    routeAllocated adp2 w m0 loc isCont sk remDt
      (allocs.map (fun p => (scaleCoreEdge lam p.1, lam * p.2)))
      (bufs.map (scaleIntBuf lam)) (toks.map (scaleToken lam)) nzh (lam * refS) zeroRej spanDt cleanCredit =
    let rt := routeAllocated adp1 w m0 loc isCont sk remDt allocs bufs toks nzh refS zeroRej spanDt cleanCredit
    (rt.1, rt.2.1.map (scaleIntBuf lam), rt.2.2.map (scaleToken lam)) := by
  induction allocs generalizing w bufs toks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨e, share⟩
    simp only [List.map_cons, routeAllocated]
    by_cases hz : share = 0
    · simp only [hz, Rat.mul_zero, ↓reduceIte]
      exact ih w bufs toks
    · have hz' : lam * share ≠ 0 := fun hh => hz ((rat_mul_eq_zero_iff hlam).mp hh)
      simp only [hz, hz', ↓reduceIte]
      cases hb : e.bandwidth with
      | infinite =>
        simp only [scaleCoreEdge, hb, bwScale_inf]
        have htok_eq :
            ({ targetNode := e.toNode, measureId := m0, amount := lam * share, refScale := lam * refS
             , locus := loc, isContinuous := isCont, streamKey := sk, remDt := remDt, spanDt := spanDt.getD (continuousSpan isCont remDt)
             , zeroHops := nzh, zeroRejected := zeroRej, cleanCredit := cleanCredit && zeroRej.isEmpty } : Token nM nCV Locus) :: toks.map (scaleToken lam) =
            ({ targetNode := e.toNode, measureId := m0, amount := share, refScale := refS
             , locus := loc, isContinuous := isCont, streamKey := sk, remDt := remDt, spanDt := spanDt.getD (continuousSpan isCont remDt)
             , zeroHops := nzh, zeroRejected := zeroRej, cleanCredit := cleanCredit && zeroRej.isEmpty } :: toks).map (scaleToken lam) := rfl
        rw [htok_eq]
        exact ih w bufs _
      | finite b =>
        simp only [scaleCoreEdge, hb, bwScale_finite]
        rw [addToIntBuf_scale adp1 adp2 lam hlam hmerge w e.edgeId m0 share loc remDt (arrivalSpan isCont remDt spanDt) bufs]
        cases hadd : addToIntBuf adp1 w e.edgeId m0 share loc remDt (arrivalSpan isCont remDt spanDt) bufs with
        | some p1 =>
          simp only [Option.map_some]
          exact ih p1.1 p1.2 toks
        | none =>
          simp only [Option.map_none]
          have hbuf_eq :
              bufs.map (scaleIntBuf lam) ++
              [({ edgeId := e.edgeId, targetNode := e.toNode, measureId := m0
                , bandwidth := .finite (clampNonneg (lam * b)), q := lam * share
                , locus := loc, pendingLoci := [(loc, lam * share)], availDt := clampNonneg remDt, arrivals := recordArrival loc (lam * share) remDt (arrivalSpan isCont remDt spanDt) [] } : IntBuf nM nCV Locus)] =
              (bufs ++ [({ edgeId := e.edgeId, targetNode := e.toNode, measureId := m0
                         , bandwidth := .finite (clampNonneg b), q := share
                         , locus := loc, pendingLoci := [(loc, share)], availDt := clampNonneg remDt, arrivals := recordArrival loc share remDt (arrivalSpan isCont remDt spanDt) [] } : IntBuf nM nCV Locus)]).map (scaleIntBuf lam) := by
            rw [List.map_append, List.map_singleton]
            simp [scaleIntBuf, bwScale_finite, rat_clampNonneg_mul_left hlam, recordArrival, rat_mul_gt_zero_iff hlam]
            split <;> rfl
          rw [hbuf_eq]
          exact ih w _ toks

theorem routeSupported_scale {nM nC nCV : Nat} {W Locus : Type} (pieces : List PipePiece)
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (m0 : Fin nM) (loc : Locus)
    (isCont : Bool) (sk : StreamKey) (remDt : Rat) (allocs : List (CoreEdge nCV × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (nzh : Nat) (refS : Rat) (zeroRej : List (ZeroVisit nCV Locus) := [])
    (spanDt : Option Rat := none) (cleanCredit : Bool := true) :
    routeSupported pieces adp2 w m0 loc isCont sk remDt
      (allocs.map (fun p => (scaleCoreEdge lam p.1, lam * p.2)))
      (bufs.map (scaleIntBuf lam)) (toks.map (scaleToken lam)) nzh (lam * refS) zeroRej spanDt cleanCredit =
    let rt := routeSupported pieces adp1 w m0 loc isCont sk remDt allocs bufs toks nzh refS zeroRej spanDt cleanCredit
    (rt.1, rt.2.1.map (scaleIntBuf lam), rt.2.2.map (scaleToken lam)) := by
  induction pieces generalizing allocs with
  | nil => exact routeAllocated_scale adp1 adp2 lam hlam hmerge w m0 loc isCont sk remDt allocs bufs toks nzh refS zeroRej spanDt cleanCredit
  | cons p ps ih =>
    have hsplit (k : Rat) :
        splitAlloc (allocs.map (fun x => (scaleCoreEdge lam x.1, lam * x.2))) k =
        (splitAlloc allocs k).map (fun x => (scaleCoreEdge lam x.1, lam * x.2)) := by
      simp only [splitAlloc, List.map_map, Function.comp_def, Rat.mul_assoc]
    simp only [routeSupported, hsplit, ih]
    exact routeAllocated_scale adp1 adp2 lam hlam hmerge _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem routeMatchList_scale {nM nC nCV : Nat} {W Locus : Type} (pieces : List PipePiece)
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (origCid : Nat) (m0 : Fin nM)
    (isCont : Bool) (sk : StreamKey) (remDt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (slotIdx nzh : Nat) (refS : Rat) (visits : List (ZeroVisit nCV Locus)) :
    routeMatchList adp2 w origCid m0 isCont sk remDt (matchEdges.map (scaleCoreEdge lam))
      (items.map (fun p => (p.1, lam * p.2)))
      (bufs.map (scaleIntBuf lam)) (toks.map (scaleToken lam)) slotIdx nzh (lam * refS) pieces visits =
    let rm := routeMatchList adp1 w origCid m0 isCont sk remDt matchEdges items bufs toks slotIdx nzh refS pieces visits
    (rm.1, rm.2.1.map (scaleIntBuf lam), rm.2.2.1.map (scaleToken lam),
     rm.2.2.2.1.map (fun p => (p.1, lam * p.2)), lam * rm.2.2.2.2) := by
  induction items generalizing w bufs toks slotIdx with
  | nil => simp [routeMatchList, Rat.mul_zero]
  | cons item rest ih =>
    rcases item with ⟨rep, mu⟩
    simp only [List.map_cons, routeMatchList, allocateEdges_scale]
    have hrt := routeSupported_scale pieces adp1 adp2 lam hlam hmerge w m0 rep.hitLocus isCont (.matchSlot origCid sk slotIdx) remDt
                  (allocateEdges matchEdges mu).1 bufs [] nzh refS visits none visits.isEmpty
    simp only [List.map_nil] at hrt
    rw [hrt]
    have hih := ih
      (routeSupported pieces adp1 w m0 rep.hitLocus isCont (.matchSlot origCid sk slotIdx) remDt (allocateEdges matchEdges mu).1 bufs [] nzh refS visits none visits.isEmpty).1
      (routeSupported pieces adp1 w m0 rep.hitLocus isCont (.matchSlot origCid sk slotIdx) remDt (allocateEdges matchEdges mu).1 bufs [] nzh refS visits none visits.isEmpty).2.1
      toks (slotIdx + 1)
    rw [hih]
    simp [List.map_append, Rat.mul_add]

private theorem vrCallOutStep_scale {nM nC : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (w : W) (isWake : Bool)
    (ctxId runId cid : Nat) (m0 : Fin nM) (cId : Fin nC) (params : List Rat)
    (dtActual dq budget : Rat) (loc : Locus) (srcTag : Nat) :
    vrCallOutStep adp2 w isWake ctxId runId cid m0 cId params dtActual (lam * dq) (lam * budget) loc srcTag =
    let res := vrCallOutStep adp1 w isWake ctxId runId cid m0 cId params dtActual dq budget loc srcTag
    (res.1, { res.2 with amount := lam * res.2.amount }) := by
  unfold vrCallOutStep
  have hdq : decide (lam * dq > 0) = decide (dq > 0) := by
    by_cases h : dq > 0
    · simp [h, (rat_mul_pos_iff hlam).mpr h]
    · have h' : ¬ (lam * dq > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
      simp [h, h']
  rw [hdq]
  cases (isWake || decide (dq > 0)) with
  | false => simp [Rat.mul_zero]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hst := hdim.2.2.1 w
      { channel := mkCh ctxId runId cid, direction := .out, measureId := m0, conceptId := some cId
      , params := params, dTau := dtActual, budget := .finite budget, locus := loc, sourceTag := srcTag }
    rw [bwScale_finite] at hst
    cases h1 : adp1.stepChannel w
      { channel := mkCh ctxId runId cid, direction := .out, measureId := m0, conceptId := some cId
      , params := params, dTau := dtActual, budget := .finite budget, locus := loc, sourceTag := srcTag } with
    | mk w1 r1 =>
      simp only [h1] at hst
      rw [hst]
      dsimp only
      have hc1 : decide (lam * r1.amount < 0) = decide (r1.amount < 0) := by
        by_cases h : r1.amount < 0
        · simp [h, (rat_mul_lt_zero_iff hlam).mpr h]
        · have h' : ¬ (lam * r1.amount < 0) := fun hp => h ((rat_mul_lt_zero_iff hlam).mp hp)
          simp [h, h']
      have hc2 : decide (lam * r1.amount > lam * budget) = decide (r1.amount > budget) := by
        by_cases h : r1.amount > budget
        · simp [h, (rat_mul_lt_mul_iff_left hlam).mpr h]
        · have h' : ¬ (lam * r1.amount > lam * budget) := fun hp => h ((rat_mul_lt_mul_iff_left hlam).mp hp)
          simp [h, h']
      rw [hc1, hc2, rat_fclamp_zero_mul_left hlam]
      have hw1a :
          (if (decide (r1.amount < 0) || decide (r1.amount > budget)) = true then
            adp2.onDiagnostic w1 { code := .consumedClamped, channel := some (mkCh ctxId runId cid)
                                 , reported := lam * r1.amount, clamped := lam * fclamp r1.amount 0 budget }
          else w1) =
          (if (decide (r1.amount < 0) || decide (r1.amount > budget)) = true then
            adp1.onDiagnostic w1 { code := .consumedClamped, channel := some (mkCh ctxId runId cid)
                                 , reported := r1.amount, clamped := fclamp r1.amount 0 budget }
          else w1) := by
        split
        · exact (hdim.2.2.2.2 w1 { code := .consumedClamped, channel := some (mkCh ctxId runId cid)
                                  , reported := r1.amount, clamped := fclamp r1.amount 0 budget }).1 (Or.inr (Or.inr rfl))
        · rfl
      rw [hw1a]
      split
      · exact Prod.ext ((hdim.2.2.2.2 _ _).2 (Or.inr rfl)) rfl
      · rfl

/-! ## 5. Full Primitive-by-Primitive Scaling Equivalence Over `VerifiedRun` -/

private theorem hasReadyLifNode_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) :
    hasReadyLifNode (scaleCoreGraph lam cg) (scaleRunState lam r) = hasReadyLifNode cg r := by
  unfold hasReadyLifNode
  apply list_any_congr; intro v _
  dsimp only [scaleCoreGraph, scaleRunState]
  cases cg.nodes v with
  | router _ => rfl
  | worldOut _ _ _ _ => rfl
  | lif _ th _ =>
    simp only [scaleCoreNode]
    by_cases h : th > 0 ∧ r.nodeAcc v ≥ th
    · simp [h, (rat_mul_pos_iff hlam).mpr h.1, (rat_mul_le_mul_iff_left hlam).mpr h.2]
    · have h' : ¬ (lam * th > 0 ∧ lam * r.nodeAcc v ≥ lam * th) := fun hh =>
        h ⟨(rat_mul_pos_iff hlam).mp hh.1, (rat_mul_le_mul_iff_left hlam).mp hh.2⟩
      simp [h, h']

private theorem vrSettleOutChAt_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (cid : Nat) (dTau : Rat) (fc wz : Bool) (crd : Rat) :
    (vrSettleOutChAt adp2 vr2 cid dTau fc wz crd).world = (vrSettleOutChAt adp1 vr1 cid dTau fc wz crd).world ∧
    (vrSettleOutChAt adp2 vr2 cid dTau fc wz crd).run =
      scaleRunState lam (vrSettleOutChAt adp1 vr1 cid dTau fc wz crd).run := by
  have hsp_eq : splitActiveOutCh cid vr2.run.outChannels =
      (splitActiveOutCh cid vr1.run.outChannels).map
        (fun p => (p.1.map (scaleOutCh lam), scaleOutCh lam p.2.1, p.2.2.map (scaleOutCh lam))) := by
    rw [hr]; exact splitActiveOutCh_scale lam cid vr1.run.outChannels
  have hnone : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus),
      splitActiveOutCh cid vr0.run.outChannels = none →
      vrSettleOutChAt adp0 vr0 cid dTau fc wz crd = vr0 := by
    intro cg0 adp0 vr0 hn
    unfold vrSettleOutChAt; split
    · rfl
    · rename_i pre ch suf hs; rw [hn] at hs; cases hs
  have hsome : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus)
      (pre : List (OutChState nM nC nCV Locus)) (ch : OutChState nM nC nCV Locus) (suf : List (OutChState nM nC nCV Locus)),
      splitActiveOutCh cid vr0.run.outChannels = some (pre, ch, suf) →
      (vrSettleOutChAt adp0 vr0 cid dTau fc wz crd).world = (vrSettleOutChWorldRun adp0 vr0 pre ch suf dTau fc wz crd).1 ∧
      (vrSettleOutChAt adp0 vr0 cid dTau fc wz crd).run = (vrSettleOutChWorldRun adp0 vr0 pre ch suf dTau fc wz crd).2 := by
    intro cg0 adp0 vr0 pre ch suf hs
    unfold vrSettleOutChAt; split
    · rename_i hn; rw [hs] at hn; cases hn
    · rename_i pre' ch' suf' hs'; rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl⟩
  cases hsp1 : splitActiveOutCh cid vr1.run.outChannels with
  | none =>
    have hsp2 : splitActiveOutCh cid vr2.run.outChannels = none := by rw [hsp_eq, hsp1]; rfl
    rw [hnone adp1 vr1 hsp1, hnone adp2 vr2 hsp2]
    exact ⟨hw, hr⟩
  | some p =>
    rcases p with ⟨pre, ch, suf⟩
    have hsp2 : splitActiveOutCh cid vr2.run.outChannels =
        some (pre.map (scaleOutCh lam), scaleOutCh lam ch, suf.map (scaleOutCh lam)) := by
      rw [hsp_eq, hsp1]; rfl
    rw [(hsome adp1 vr1 pre ch suf hsp1).1, (hsome adp1 vr1 pre ch suf hsp1).2,
        (hsome adp2 vr2 _ _ _ hsp2).1, (hsome adp2 vr2 _ _ _ hsp2).2]
    have hbody :
        vrSettleOutChWorldRun adp2 vr2 (pre.map (scaleOutCh lam)) (scaleOutCh lam ch) (suf.map (scaleOutCh lam)) dTau fc wz crd =
        (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
          (vrSettleOutChWorldRun adp1 vr1 pre ch suf dTau fc wz crd) := by
      unfold vrSettleOutChWorldRun
      dsimp only
      rw [hw, hr]
      dsimp only [scaleRunState, scaleOutCh]
      simp only [coreExitEdges_scale, cleanWeightSum_scale]
      have heffB : (if wz = true then Bandwidth.finite 0 else clampBandwidth (ch.effB.scale lam)) =
                   (if wz = true then Bandwidth.finite 0 else clampBandwidth ch.effB).scale lam := by
        cases wz with
        | true => simp [bwScale_finite, Rat.mul_zero]
        | false => exact clampBandwidth_scale hlam ch.effB
      have hdtAct :
          outDuration wz (ch.effB.scale lam) (lam * ch.q) (clampNonneg dTau) ch.streamKey ch.fedThisTick ch.activeSpan =
          outDuration wz ch.effB ch.q (clampNonneg dTau) ch.streamKey ch.fedThisTick ch.activeSpan := by
        cases ch.effB with
        | infinite => rfl
        | finite b =>
          simp only [outDuration, bwScale_finite, Rat.mul_assoc, rat_mul_gt_zero_iff hlam,
            rat_mul_lt_mul_iff_left hlam, rat_mul_le_mul_iff_left hlam, rat_mul_div_mul_left hlam]
      have hdtClose (ps : List PipePiece) (dur : Rat) :
          (if wz = true then clampNonneg crd
           else match ch.effB.scale lam with
             | .infinite => clampNonneg dTau
             | .finite _ => lastEndRem ps (clampNonneg (clampNonneg dTau - dur))) =
          (if wz = true then clampNonneg crd
           else match ch.effB with
             | .infinite => clampNonneg dTau
             | .finite _ => lastEndRem ps (clampNonneg (clampNonneg dTau - dur))) := by
        cases wz <;> cases ch.effB <;> rfl
      have hflowCont :
          (ch.streamKey.isSome || match ch.effB.scale lam with | .finite b => decide (b > 0) | .infinite => false) =
          (ch.streamKey.isSome || match ch.effB with | .finite b => decide (b > 0) | .infinite => false) := by
        cases ch.effB with
        | infinite => rfl
        | finite b =>
          simp only [bwScale_finite]
          by_cases h : b > 0
          · simp [h, (rat_mul_pos_iff hlam).mpr h]
          · have h' : ¬ (lam * b > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
            simp [h, h']
      have hstepped : (!wz && decide (ch.effB.scale lam ≠ .infinite)) = (!wz && decide (ch.effB ≠ .infinite)) := by
        cases ch.effB <;> simp [bwScale_inf, bwScale_finite]
      have hhasUp : (!(vr1.run.pendingTokens.map (scaleToken lam)).isEmpty ||
                     hasReadyLifNode (scaleCoreGraph lam cg) (scaleRunState lam vr1.run)) =
                    (!vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run) := by
        rw [hasReadyLifNode_scale lam hlam cg vr1.run]
        cases vr1.run.pendingTokens <;> rfl
      have hne_fin : ∀ (effB0 : Bandwidth Rat) (dtA : Rat),
          (match effB0.scale lam with | .finite b => decide (b > 0 && dtA > 0) | .infinite => false) =
          (match effB0 with | .finite b => decide (b > 0 && dtA > 0) | .infinite => false) := by
        intro effB0 dtA
        cases effB0 with
        | infinite => rfl
        | finite b =>
          simp only [bwScale_finite]
          by_cases h : b > 0
          · simp [h, (rat_mul_pos_iff hlam).mpr h]
          · have h' : ¬ (lam * b > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
            simp [h, h']
      have hbody_core : ∀ (pieces : List PipePiece) (effB1 effB2 : Bandwidth Rat)
          (svc1 svc2 dtA1 dtA2 dtC1 dtC2 : Rat)
          (fCont1 fCont2 isFin1 isFin2 step1 step2 : Bool),
          effB2 = effB1.scale lam → svc2 = svc1 → dtA2 = dtA1 → dtC2 = dtC1 →
          fCont2 = fCont1 → isFin2 = isFin1 → step2 = step1 →
          let W_flow := fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1
          let dq1 := sliceQty ch.q svc1 effB1
          let dq2 := sliceQty (lam * ch.q) svc2 effB2
          let bud1 := (1 - W_flow) * dq1
          let bud2 := (1 - W_flow) * dq2
          (letIn (vrCallOutStep adp2 vr1.world wz vr1.run.contextId vr1.run.runId ch.channelId ch.measureId ch.conceptId ch.params dtA2 dq2 bud2 ch.locus vr1.run.sourceTag) fun outCall =>
            let loc1 := outCall.2.newLocus.getD ch.locus
            let consumed := fclamp outCall.2.amount 0 bud2
            let normMatches := normalizeMatches outCall.2.matchList
            let gains := normMatches.map (·.gain)
            let q_after := lam * ch.q - dq2
            let hasUp := !(vr1.run.pendingTokens.map (scaleToken lam)).isEmpty || hasReadyLifNode (scaleCoreGraph lam cg) (scaleRunState lam vr1.run)
            let closing := outCall.2.shouldClose || ((!wz) && decide (q_after = 0) && (fc || ch.streamKey.isNone || (!ch.fedThisTick && decide (clampNonneg dTau > 0) && !hasUp)))
            let out := channelStep (lam * ch.q) svc2 W_flow consumed gains effB2 closing
            let exitRemDt := if closing then dtC2 else dtA2
            let exitZeroHops := if isFin2 then 0 else ch.zeroHops + 1
            let outRef := if isFin2 then dq2 else fmax (lam * ch.refScale) (lam * ch.q)
            let matchPairs := normMatches.zip out.mu_matches
            let hasPosMatch : Bool := matchPairs.any (fun p => decide (p.2 > 0))
            let visits := if !isFin2 && decide (consumed = 0) then
                (.matchVisit ch.nodeId ch.openLocus :: .matchVisit ch.nodeId ch.locus :: .matchVisit ch.nodeId loc1 :: ch.zeroRejected).eraseDups
              else []
            let exitZeroRej : List (ZeroVisit nCV Locus) :=
              if isFin2 then []
              else if decide (consumed = 0) then
                if hasPosMatch then visits else (.node ch.nodeId :: ch.zeroRejected).eraseDups
              else []
            letIn (routeSupported pieces adp2 outCall.1 ch.measureId loc1 fCont2 ch.flowStreamKey (clampNonneg dTau) (allocateFlow ((coreExitEdges cg ch.nodeId .flow).map (scaleCoreEdge lam)) dq2) (vr1.run.intBufs.map (scaleIntBuf lam)) (vr1.run.pendingTokens.map (scaleToken lam)) exitZeroHops outRef exitZeroRej (some (continuousSpan fCont2 dtA2)) exitZeroRej.isEmpty) fun rt1 =>
            let mCont := (!closing) || (decide (q_after = 0) && ch.streamKey.isSome)
            let spillDt := if mCont then dtA2 else exitRemDt
            letIn (routeMatchList adp2 rt1.1 ch.channelId ch.measureId mCont ch.flowStreamKey exitRemDt ((coreExitEdges cg ch.nodeId .match_).map (scaleCoreEdge lam)) matchPairs rt1.2.1 rt1.2.2 0 exitZeroHops outRef (if mCont then pieces else []) visits) fun rm2 =>
            let restAl := allocateEdges ((coreExitEdges cg ch.nodeId .rest).map (scaleCoreEdge lam)) out.mu_rest
            letIn (routeSupported (if mCont then pieces else []) adp2 rm2.1 ch.measureId loc1 mCont ch.flowStreamKey exitRemDt restAl.1 rm2.2.1 rm2.2.2.1 exitZeroHops outRef exitZeroRej none exitZeroRej.isEmpty) fun rt3 =>
            letIn ((indexFrom 0 rm2.2.2.2.1).foldl (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
              let mpk := if mCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
              emitUnhandled adp2 acc.1 acc.2.1 acc.2.2 ch.measureId spillDt ip.2.2 ip.2.1 mpk vr1.run.sourceTag vr1.run.contextId vr1.run.runId) (rt3.1, vr1.run.nextChannelId, vr1.run.unhandledChs.map (scaleUnhandledCh lam))) fun eu2 =>
            let rpk := if mCont then some (.restSpill ch.nodeId.val ch.flowStreamKey) else none
            letIn (emitUnhandled adp2 eu2.1 eu2.2.1 eu2.2.2 ch.measureId spillDt restAl.2 loc1 rpk vr1.run.sourceTag vr1.run.contextId vr1.run.runId) fun eu3 =>
            let wFin := if closing then adp2.closeChannel eu3.1 { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .out, measureId := ch.measureId, conceptId := ch.conceptId, reason := if outCall.2.shouldClose then .byWorld else .depleted, params := ch.params, locus := loc1, sourceTag := vr1.run.sourceTag } else eu3.1
            let ch' : OutChState nM nC nCV Locus := { ch with effB := ch.effB.scale lam, q := out.q_next, arrivals := [], refScale := lam * ch.refScale, locus := loc1, steppedThisTick := ch.steppedThisTick || step2, closed := closing, woken := false, zeroRejected := if closing || decide (out.q_next = 0) then [] else ch.zeroRejected }
            (wFin, { vr1.run with nextChannelId := eu3.2.1, unhandledChs := eu3.2.2, nodeAcc := fun v => lam * vr1.run.nodeAcc v, nodeCleanAcc := fun v => lam * vr1.run.nodeCleanAcc v, intBufs := rt3.2.1, inChannels := vr1.run.inChannels.map (scaleInCh lam), outChannels := pre.map (scaleOutCh lam) ++ (ch' :: suf.map (scaleOutCh lam)), pendingTokens := rt3.2.2, ledger := ledgerWorldSettle (fun m => scaleLedger lam (vr1.run.ledger m)) ch.measureId consumed (rm2.2.2.2.2 + restAl.2) })) =
          (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
          (letIn (vrCallOutStep adp1 vr1.world wz vr1.run.contextId vr1.run.runId ch.channelId ch.measureId ch.conceptId ch.params dtA1 dq1 bud1 ch.locus vr1.run.sourceTag) fun outCall =>
            let loc1 := outCall.2.newLocus.getD ch.locus
            let consumed := fclamp outCall.2.amount 0 bud1
            let normMatches := normalizeMatches outCall.2.matchList
            let gains := normMatches.map (·.gain)
            let q_after := ch.q - dq1
            let hasUp := !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run
            let closing := outCall.2.shouldClose || ((!wz) && decide (q_after = 0) && (fc || ch.streamKey.isNone || (!ch.fedThisTick && decide (clampNonneg dTau > 0) && !hasUp)))
            let out := channelStep ch.q svc1 W_flow consumed gains effB1 closing
            let exitRemDt := if closing then dtC1 else dtA1
            let exitZeroHops := if isFin1 then 0 else ch.zeroHops + 1
            let outRef := if isFin1 then dq1 else fmax ch.refScale ch.q
            let matchPairs := normMatches.zip out.mu_matches
            let hasPosMatch : Bool := matchPairs.any (fun p => decide (p.2 > 0))
            let visits := if !isFin1 && decide (consumed = 0) then
                (.matchVisit ch.nodeId ch.openLocus :: .matchVisit ch.nodeId ch.locus :: .matchVisit ch.nodeId loc1 :: ch.zeroRejected).eraseDups
              else []
            let exitZeroRej : List (ZeroVisit nCV Locus) :=
              if isFin1 then []
              else if decide (consumed = 0) then
                if hasPosMatch then visits else (.node ch.nodeId :: ch.zeroRejected).eraseDups
              else []
            letIn (routeSupported pieces adp1 outCall.1 ch.measureId loc1 fCont1 ch.flowStreamKey (clampNonneg dTau) (allocateFlow (coreExitEdges cg ch.nodeId .flow) dq1) vr1.run.intBufs vr1.run.pendingTokens exitZeroHops outRef exitZeroRej (some (continuousSpan fCont1 dtA1)) exitZeroRej.isEmpty) fun rt1 =>
            let mCont := (!closing) || (decide (q_after = 0) && ch.streamKey.isSome)
            let spillDt := if mCont then dtA1 else exitRemDt
            letIn (routeMatchList adp1 rt1.1 ch.channelId ch.measureId mCont ch.flowStreamKey exitRemDt (coreExitEdges cg ch.nodeId .match_) matchPairs rt1.2.1 rt1.2.2 0 exitZeroHops outRef (if mCont then pieces else []) visits) fun rm2 =>
            let restAl := allocateEdges (coreExitEdges cg ch.nodeId .rest) out.mu_rest
            letIn (routeSupported (if mCont then pieces else []) adp1 rm2.1 ch.measureId loc1 mCont ch.flowStreamKey exitRemDt restAl.1 rm2.2.1 rm2.2.2.1 exitZeroHops outRef exitZeroRej none exitZeroRej.isEmpty) fun rt3 =>
            letIn ((indexFrom 0 rm2.2.2.2.1).foldl (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
              let mpk := if mCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
              emitUnhandled adp1 acc.1 acc.2.1 acc.2.2 ch.measureId spillDt ip.2.2 ip.2.1 mpk vr1.run.sourceTag vr1.run.contextId vr1.run.runId) (rt3.1, vr1.run.nextChannelId, vr1.run.unhandledChs)) fun eu2 =>
            let rpk := if mCont then some (.restSpill ch.nodeId.val ch.flowStreamKey) else none
            letIn (emitUnhandled adp1 eu2.1 eu2.2.1 eu2.2.2 ch.measureId spillDt restAl.2 loc1 rpk vr1.run.sourceTag vr1.run.contextId vr1.run.runId) fun eu3 =>
            let wFin := if closing then adp1.closeChannel eu3.1 { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .out, measureId := ch.measureId, conceptId := ch.conceptId, reason := if outCall.2.shouldClose then .byWorld else .depleted, params := ch.params, locus := loc1, sourceTag := vr1.run.sourceTag } else eu3.1
            let ch' : OutChState nM nC nCV Locus := { ch with q := out.q_next, arrivals := [], locus := loc1, steppedThisTick := ch.steppedThisTick || step1, closed := closing, woken := false, zeroRejected := if closing || decide (out.q_next = 0) then [] else ch.zeroRejected }
            (wFin, { vr1.run with nextChannelId := eu3.2.1, unhandledChs := eu3.2.2, intBufs := rt3.2.1, outChannels := pre ++ (ch' :: suf), pendingTokens := rt3.2.2, ledger := ledgerWorldSettle vr1.run.ledger ch.measureId consumed (rm2.2.2.2.2 + restAl.2) })) := by
        intro pieces effB1 effB2 svc1 svc2 dtA1 dtA2 dtC1 dtC2 fCont1 fCont2 isFin1 isFin2 step1 step2 hE hSvc hA hC hF hI hS
        subst effB2 svc2 dtA2 dtC2 fCont2 isFin2 step2
        dsimp only
        let W_flow0 := fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1
        let dq0 := sliceQty ch.q svc1 effB1
        let bud0 := (1 - W_flow0) * dq0
        have hslice_eq : sliceQty (lam * ch.q) svc1 (effB1.scale lam) = lam * dq0 := sliceQty_scale hlam effB1
        have hbud_eq : (1 - fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1) * (lam * dq0) = lam * bud0 := by
          dsimp only [bud0, W_flow0]; rw [← Rat.mul_assoc, Rat.mul_comm (1 - _) lam, Rat.mul_assoc]
        apply letIn_map_post (fun p : W × StepReply Locus => (p.1, { p.2 with amount := lam * p.2.amount }))
          (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
        · rw [hslice_eq, hbud_eq]
          exact vrCallOutStep_scale adp1 adp2 lam hlam hdim vr1.world wz vr1.run.contextId vr1.run.runId ch.channelId
            ch.measureId ch.conceptId ch.params dtA1 dq0 bud0 ch.locus vr1.run.sourceTag
        · intro outCall
          dsimp only
          have hcl_eq : fclamp (lam * outCall.2.amount) 0 ((1 - fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1) * (lam * dq0)) =
                        lam * fclamp outCall.2.amount 0 bud0 := by
            rw [hbud_eq, rat_fclamp_zero_mul_left hlam]
          simp only [hslice_eq, hcl_eq, ← rat_mul_sub, rat_mul_eq_zero_iff hlam, hhasUp]
          let closing0 := outCall.2.shouldClose ||
            ((!wz) && decide (ch.q - dq0 = 0) &&
              (fc || ch.streamKey.isNone || (!ch.fedThisTick && decide (clampNonneg dTau > 0) &&
                !(!vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run))))
          have hcs := channelStep_scale (lam := lam) (Q := ch.q) (dt := svc1) (w_flow := W_flow0)
                        (consumed := fclamp outCall.2.amount 0 bud0)
                        (gains := (normalizeMatches outCall.2.matchList).map (·.gain))
                        (B := effB1) (closing := closing0) hlam
          dsimp only [W_flow0, dq0, bud0, closing0] at hcs ⊢
          have houtRef : (if isFin1 = true then lam * dq0 else fmax (lam * ch.refScale) (lam * ch.q)) =
                         lam * (if isFin1 = true then dq0 else fmax ch.refScale ch.q) := by
            rw [rat_fmax_mul_left hlam]; split <;> rfl
          have hzip : (normalizeMatches outCall.2.matchList).zip
                        (channelStep (lam * ch.q) svc1 W_flow0 (lam * fclamp outCall.2.amount 0 bud0)
                          ((normalizeMatches outCall.2.matchList).map (·.gain)) (effB1.scale lam) closing0).mu_matches =
                      ((normalizeMatches outCall.2.matchList).zip
                        (channelStep ch.q svc1 W_flow0 (fclamp outCall.2.amount 0 bud0)
                          ((normalizeMatches outCall.2.matchList).map (·.gain)) effB1 closing0).mu_matches).map (fun p => (p.1, lam * p.2)) := by
            rw [hcs.2.2.2.2.2.1]
            generalize normalizeMatches outCall.2.matchList = ms
            generalize (channelStep ch.q svc1 W_flow0 (fclamp outCall.2.amount 0 bud0)
                          (ms.map (·.gain)) effB1 closing0).mu_matches = mus
            induction ms generalizing mus with
            | nil => rfl
            | cons m ms' ih => cases mus with | nil => rfl | cons u us => simp [ih]
          have hposMatch :
              (((normalizeMatches outCall.2.matchList).zip
                (channelStep ch.q svc1 W_flow0 (fclamp outCall.2.amount 0 bud0)
                  ((normalizeMatches outCall.2.matchList).map (·.gain)) effB1 closing0).mu_matches).map (fun p => (p.1, lam * p.2))).any (fun p => decide (p.2 > 0)) =
              ((normalizeMatches outCall.2.matchList).zip
                (channelStep ch.q svc1 W_flow0 (fclamp outCall.2.amount 0 bud0)
                  ((normalizeMatches outCall.2.matchList).map (·.gain)) effB1 closing0).mu_matches).any (fun p => decide (p.2 > 0)) := by
            generalize (normalizeMatches outCall.2.matchList).zip
                (channelStep ch.q svc1 W_flow0 (fclamp outCall.2.amount 0 bud0)
                  ((normalizeMatches outCall.2.matchList).map (·.gain)) effB1 closing0).mu_matches = ps
            induction ps with
            | nil => rfl
            | cons p ps ih =>
              simp only [List.map_cons, List.any_cons, decide_eq_decide.mpr (rat_mul_pos_iff hlam), ih]
          rw [houtRef, hzip, hposMatch]
          apply letIn_map_post (fun p : W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) =>
            (p.1, p.2.1.map (scaleIntBuf lam), p.2.2.map (scaleToken lam)))
            (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
          · rw [allocateFlow_scale]
            exact routeSupported_scale pieces adp1 adp2 lam hlam hdim.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
          · intro rt1
            dsimp only
            apply letIn_map_post (fun p : W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) × List (Locus × Rat) × Rat =>
              (p.1, p.2.1.map (scaleIntBuf lam), p.2.2.1.map (scaleToken lam),
               p.2.2.2.1.map (fun q => (q.1, lam * q.2)), lam * p.2.2.2.2))
              (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
            · exact routeMatchList_scale _ adp1 adp2 lam hlam hdim.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
            · intro rm2
              dsimp only
              apply letIn_map_post (fun p : W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) =>
                (p.1, p.2.1.map (scaleIntBuf lam), p.2.2.map (scaleToken lam)))
                (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
              · rw [hcs.2.2.2.2.2.2.1, allocateEdges_scale]
                exact routeSupported_scale _ adp1 adp2 lam hlam hdim.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
              · intro rt3
                dsimp only
                apply letIn_map_post (fun p : W × Nat × List (UnhandledChState nM Locus) =>
                  (p.1, p.2.1, p.2.2.map (scaleUnhandledCh lam)))
                  (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
                · have hfold_eu : ∀ (idx0 : Nat) (xs : List (Locus × Rat)) (wA : W) (nidA : Nat)
                      (uchsA : List (UnhandledChState nM Locus)) (mCont : Bool) (remDt0 : Rat),
                      (indexFrom idx0 (xs.map (fun p => (p.1, lam * p.2)))).foldl
                        (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
                          let mpk := if mCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
                          emitUnhandled adp2 acc.1 acc.2.1 acc.2.2 ch.measureId remDt0 ip.2.2 ip.2.1 mpk vr1.run.sourceTag vr1.run.contextId vr1.run.runId)
                        (wA, nidA, uchsA.map (scaleUnhandledCh lam)) =
                      let res := (indexFrom idx0 xs).foldl
                        (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
                          let mpk := if mCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
                          emitUnhandled adp1 acc.1 acc.2.1 acc.2.2 ch.measureId remDt0 ip.2.2 ip.2.1 mpk vr1.run.sourceTag vr1.run.contextId vr1.run.runId)
                        (wA, nidA, uchsA)
                      (res.1, res.2.1, res.2.2.map (scaleUnhandledCh lam)) := by
                    intro idx0 xs; induction xs generalizing idx0 with
                    | nil => intros; rfl
                    | cons x xs ih =>
                      intro wA nidA uchsA mCont remDt0
                      simp only [List.map_cons, indexFrom, List.foldl_cons]
                      rw [emitUnhandled_scale adp1 adp2 lam hlam hdim]
                      exact ih (idx0 + 1) _ _ _ mCont remDt0
                  exact hfold_eu 0 rm2.2.2.2.1 rt3.1 vr1.run.nextChannelId vr1.run.unhandledChs _ _
                · intro eu2
                  dsimp only
                  apply letIn_map_post (fun p : W × Nat × List (UnhandledChState nM Locus) =>
                    (p.1, p.2.1, p.2.2.map (scaleUnhandledCh lam)))
                    (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
                  · rw [hcs.2.2.2.2.2.2.1, allocateEdges_scale]
                    exact emitUnhandled_scale adp1 adp2 lam hlam hdim _ _ _ _ _ _ _ _ _ _ _
                  · intro eu3
                    dsimp only
                    rw [hdim.2.2.2.1, hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2, allocateEdges_scale,
                        ← Rat.mul_add, ledgerWorldSettle_scale]
                    simp only [scaleRunState, List.map_append, List.map_cons, List.map_nil, scaleOutCh, rat_mul_eq_zero_iff hlam]
      let effB1_v := if wz = true then Bandwidth.finite 0 else clampBandwidth ch.effB
      let effB2_v := if wz = true then Bandwidth.finite 0 else clampBandwidth (ch.effB.scale lam)
      let ps := outSupport ch (clampNonneg dTau) effB1_v
      have hps : outSupport (scaleOutCh lam ch) (clampNonneg dTau) effB2_v = ps := by
        dsimp only [effB2_v, ps, effB1_v]
        rw [heffB, outSupport_scale hlam]
      let dtA1_v := activeDuration ps (outDuration wz ch.effB ch.q (clampNonneg dTau) ch.streamKey ch.fedThisTick ch.activeSpan)
      let dtA2_v := activeDuration ps (outDuration wz (ch.effB.scale lam) (lam * ch.q) (clampNonneg dTau) ch.streamKey ch.fedThisTick ch.activeSpan)
      let svc1 := serviceDuration ps effB1_v ch.q dtA1_v
      let svc2 := serviceDuration ps effB2_v (lam * ch.q) dtA2_v
      have hAct : dtA2_v = dtA1_v := congrArg (activeDuration ps) hdtAct
      have hSvc : svc2 = svc1 := by
        dsimp only [svc2, svc1, effB2_v, effB1_v]
        rw [hAct, heffB, serviceDuration_scale hlam]
      let dtC1_v := if wz = true then clampNonneg crd else match ch.effB with | .infinite => clampNonneg dTau | .finite _ => lastEndRem ps (clampNonneg (clampNonneg dTau - dtA1_v))
      let dtC2_v := if wz = true then clampNonneg crd else match ch.effB.scale lam with | .infinite => clampNonneg dTau | .finite _ => lastEndRem ps (clampNonneg (clampNonneg dTau - dtA2_v))
      let fCont1_v := ch.streamKey.isSome || match ch.effB with | .finite b => decide (b > 0) | .infinite => false
      let fCont2_v := ch.streamKey.isSome || match ch.effB.scale lam with | .finite b => decide (b > 0) | .infinite => false
      let isFin1_v := match effB1_v with | .finite b => decide (b > 0 && dtA1_v > 0) | .infinite => false
      let isFin2_v := match effB2_v with | .finite b => decide (b > 0 && dtA2_v > 0) | .infinite => false
      let step1_v := !wz && decide (ch.effB ≠ .infinite)
      let step2_v := !wz && decide (ch.effB.scale lam ≠ .infinite)
      have hne_fin_step : isFin2_v = isFin1_v := by
        simp only [isFin2_v, isFin1_v, effB2_v, effB1_v, dtA2_v, dtA1_v, heffB, hdtAct]
        exact hne_fin _ _
      dsimp only [scaleOutCh, effB2_v] at hps
      simp only [hps]
      exact hbody_core ps effB1_v effB2_v svc1 svc2 dtA1_v dtA2_v dtC1_v dtC2_v fCont1_v fCont2_v
        isFin1_v isFin2_v step1_v step2_v heffB hSvc hAct
        (by dsimp only [dtC2_v, dtC1_v]; rw [hAct]; exact hdtClose ps _) hflowCont hne_fin_step hstepped
    exact ⟨by rw [hbody], by rw [hbody]⟩

private theorem vrInflow_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (tn : Fin nCV) (m0 : Fin nM) (s : Rat) (loc : Locus) (ic : Bool) (sk : StreamKey) (dt : Rat)
    (hs : (0 : Rat) ≤ s) (hs' : (0 : Rat) ≤ lam * s) :
    (vrInflow vr2 tn m0 (lam * s) loc ic sk dt hs').world = (vrInflow vr1 tn m0 s loc ic sk dt hs).world ∧
    (vrInflow vr2 tn m0 (lam * s) loc ic sk dt hs').run =
      scaleRunState lam (vrInflow vr1 tn m0 s loc ic sk dt hs).run := by
  unfold vrInflow; dsimp only; rw [hw, hr]
  refine ⟨rfl, ?_⟩
  simp only [scaleRunState, List.map_cons, scaleToken, ledgerInflow_scale]
  rfl

private theorem vrConvertHeadHop_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (e : ConvEdge nM Rat) (dTau : Rat)
    (htok1 : ∃ t ts, vr1.run.pendingTokens = t :: ts ∧ t.measureId = e.u)
    (htok2 : ∃ t ts, vr2.run.pendingTokens = t :: ts ∧ t.measureId = e.u) :
    (vrConvertHeadHop adp2 vr2 e dTau htok2).world = (vrConvertHeadHop adp1 vr1 e dTau htok1).world ∧
    (vrConvertHeadHop adp2 vr2 e dTau htok2).run =
      scaleRunState lam (vrConvertHeadHop adp1 vr1 e dTau htok1).run := by
  have hproj : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus)
      (htok : ∃ t ts, vr0.run.pendingTokens = t :: ts ∧ t.measureId = e.u)
      (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) (heq : vr0.run.pendingTokens = t :: ts),
      let r := clampNonneg e.rate
      let l := fclamp e.loss 0 1
      let pKey := if t.isContinuous then some (.convLoss t.targetNode.val e.u.val e.v.val t.streamKey) else none
      let eu := emitUnhandled adp0 vr0.world vr0.run.nextChannelId vr0.run.unhandledChs e.u (t.terminalDt dTau) (l * t.amount) t.locus pKey vr0.run.sourceTag vr0.run.contextId vr0.run.runId
      let t' : Token nM nCV Locus := { t with measureId := e.v, amount := r * t.amount, refScale := r * t.refScale, lociWeights := t.lociWeights.map (fun p => (p.1, r * p.2)) }
      (vrConvertHeadHop adp0 vr0 e dTau htok).world = eu.1 ∧
      (vrConvertHeadHop adp0 vr0 e dTau htok).run =
        { vr0.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, pendingTokens := t' :: ts
                     , ledger := ledgerConvertHop vr0.run.ledger e.u e.v r l t.amount } := by
    intro cg0 adp0 vr0 htok t ts heq
    rcases vr0 with ⟨w0, r0, inv0⟩
    cases r0; dsimp only at heq htok ⊢; subst heq
    exact ⟨rfl, rfl⟩
  rcases htok1 with ⟨t, ts, h1, hmu⟩
  have h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
    rw [hr]; simp [scaleRunState, h1]
  have hp1 := hproj adp1 vr1 ⟨t, ts, h1, hmu⟩ t ts h1
  have hp2 := hproj adp2 vr2 htok2 (scaleToken lam t) (ts.map (scaleToken lam)) h2
  rw [hp1.1, hp1.2, hp2.1, hp2.2]
  dsimp only
  rw [hw, hr]
  dsimp only [scaleRunState, scaleToken]
  have hloss : fclamp e.loss 0 1 * (lam * t.amount) = lam * (fclamp e.loss 0 1 * t.amount) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (fclamp e.loss 0 1) lam, Rat.mul_assoc]
  rw [hloss, emitUnhandled_scale adp1 adp2 lam hlam hdim]
  refine ⟨rfl, ?_⟩
  have hrate_a : clampNonneg e.rate * (lam * t.amount) = lam * (clampNonneg e.rate * t.amount) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (clampNonneg e.rate) lam, Rat.mul_assoc]
  have hrate_r : clampNonneg e.rate * (lam * t.refScale) = lam * (clampNonneg e.rate * t.refScale) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (clampNonneg e.rate) lam, Rat.mul_assoc]
  have hlw : (t.lociWeights.map (fun p => (p.1, lam * p.2))).map (fun p => (p.1, clampNonneg e.rate * p.2)) =
             (t.lociWeights.map (fun p => (p.1, clampNonneg e.rate * p.2))).map (fun p => (p.1, lam * p.2)) := by
    rw [List.map_map, List.map_map]; apply List.map_congr_left; intro p _
    dsimp only [Function.comp]; rw [← Rat.mul_assoc, Rat.mul_comm (clampNonneg e.rate) lam, Rat.mul_assoc]
  simp only [List.map_cons, scaleToken, hrate_a, hrate_r, hlw, ledgerConvertHop_scale]
  rfl

private theorem vrConvertHeadAlong_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (route : List (ConvEdge nM Rat)) (dTau : Rat) :
    ∀ (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
      vr2.world = vr1.world → vr2.run = scaleRunState lam vr1.run →
      (vrConvertHeadAlong adp2 vr2 route dTau).world = (vrConvertHeadAlong adp1 vr1 route dTau).world ∧
      (vrConvertHeadAlong adp2 vr2 route dTau).run =
        scaleRunState lam (vrConvertHeadAlong adp1 vr1 route dTau).run := by
  induction route with
  | nil => intro vr1 vr2 hw hr; exact ⟨hw, hr⟩
  | cons e es ih =>
    intro vr1 vr2 hw hr
    have hnil : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus),
        vr0.run.pendingTokens = [] → vrConvertHeadAlong adp0 vr0 (e :: es) dTau = vr0 := by
      intro cg0 adp0 vr0 h0; unfold vrConvertHeadAlong; split
      · rfl
      · rename_i t ts hc; rw [h0] at hc; cases hc
    have hcons : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus)
        (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) (h0 : vr0.run.pendingTokens = t :: ts),
        vrConvertHeadAlong adp0 vr0 (e :: es) dTau =
          if hm : t.measureId = e.u then
            vrConvertHeadAlong adp0 (vrConvertHeadHop adp0 vr0 e dTau ⟨t, ts, h0, hm⟩) es dTau
          else vr0 := by
      intro cg0 adp0 vr0 t ts h0
      rcases vr0 with ⟨w0, r0, inv0⟩
      cases r0; dsimp only at h0 ⊢; subst h0
      rfl
    cases h1 : vr1.run.pendingTokens with
    | nil =>
      have h2 : vr2.run.pendingTokens = [] := by rw [hr]; simp [scaleRunState, h1]
      rw [hnil adp1 vr1 h1, hnil adp2 vr2 h2]; exact ⟨hw, hr⟩
    | cons t ts =>
      have h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
        rw [hr]; simp [scaleRunState, h1]
      rw [hcons adp1 vr1 t ts h1, hcons adp2 vr2 (scaleToken lam t) (ts.map (scaleToken lam)) h2]
      by_cases hm : t.measureId = e.u
      · have hm2 : (scaleToken lam t).measureId = e.u := hm
        simp only [hm, hm2, ↓reduceDIte]
        have hhop := vrConvertHeadHop_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr e dTau ⟨t, ts, h1, hm⟩ ⟨_, _, h2, hm2⟩
        exact ih _ _ hhop.1 hhop.2
      · have hm2 : ¬ ((scaleToken lam t).measureId = e.u) := hm
        simp only [hm, hm2, ↓reduceDIte]; exact ⟨hw, hr⟩

private theorem vrLeakNode_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (v : Fin nCV) (delta dTau : Rat) (isCont : Bool) :
    (vrLeakNode adp2 vr2 v (lam * delta) dTau isCont).world = (vrLeakNode adp1 vr1 v delta dTau isCont).world ∧
    (vrLeakNode adp2 vr2 v (lam * delta) dTau isCont).run =
      scaleRunState lam (vrLeakNode adp1 vr1 v delta dTau isCont).run := by
  have hle_eq : (fclamp (lam * delta) 0 (vr2.run.nodeAcc v) ≤ 0) ↔ (fclamp delta 0 (vr1.run.nodeAcc v) ≤ 0) := by
    have hacc2 : vr2.run.nodeAcc v = lam * vr1.run.nodeAcc v := by rw [hr]; rfl
    rw [hacc2, rat_fclamp_zero_mul_left hlam, rat_mul_le_zero_iff hlam]
  have hle_proj : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus) (d0 : Rat),
      fclamp d0 0 (vr0.run.nodeAcc v) ≤ 0 → vrLeakNode adp0 vr0 v d0 dTau isCont = vr0 := by
    intro cg0 adp0 vr0 d0 h; unfold vrLeakNode; simp [h]
  have hgt_proj : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus) (d0 : Rat),
      ¬ (fclamp d0 0 (vr0.run.nodeAcc v) ≤ 0) →
      let leak := fclamp d0 0 (vr0.run.nodeAcc v)
      let m := (cg0.nodes v).measure
      let loc := (vr0.run.nodeLocus v).getD vr0.run.initLocus
      let pKey := if isCont then some (.nodeLeak v.val) else none
      let eu := emitUnhandled adp0 vr0.world vr0.run.nextChannelId vr0.run.unhandledChs m dTau leak loc pKey vr0.run.sourceTag vr0.run.contextId vr0.run.runId
      (vrLeakNode adp0 vr0 v d0 dTau isCont).world = eu.1 ∧
      (vrLeakNode adp0 vr0 v d0 dTau isCont).run =
        { vr0.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2
                     , nodeAcc := fun u => if u = v then vr0.run.nodeAcc u + (-leak) else vr0.run.nodeAcc u
                     , nodeCleanAcc := fun u => if u = v then
                         fmin (vr0.run.nodeCleanAcc u) (vr0.run.nodeAcc u - leak) else vr0.run.nodeCleanAcc u
                     , nodeZeroRejected := fun u => if u = v ∧ vr0.run.nodeAcc u - leak = 0 then []
                         else vr0.run.nodeZeroRejected u
                     , ledger := ledgerUnhandled vr0.run.ledger m leak } := by
    intro cg0 adp0 vr0 d0 h; unfold vrLeakNode; dsimp only; rw [ite_eq_right h]; exact ⟨rfl, rfl⟩
  by_cases hle : fclamp delta 0 (vr1.run.nodeAcc v) ≤ 0
  · rw [hle_proj adp1 vr1 delta hle, hle_proj adp2 vr2 (lam * delta) (hle_eq.mpr hle)]
    exact ⟨hw, hr⟩
  · have hle2 : ¬ (fclamp (lam * delta) 0 (vr2.run.nodeAcc v) ≤ 0) := fun hh => hle (hle_eq.mp hh)
    have hp1 := hgt_proj adp1 vr1 delta hle
    have hp2 := hgt_proj adp2 vr2 (lam * delta) hle2
    rw [hp1.1, hp1.2, hp2.1, hp2.2]
    dsimp only
    rw [hw, hr]
    dsimp only [scaleRunState, scaleCoreGraph]
    simp only [scaleCoreNode_measure, rat_fclamp_zero_mul_left hlam, emitUnhandled_scale adp1 adp2 lam hlam hdim]
    refine ⟨trivial, ?_⟩
    simp only [ledgerUnhandled_scale, ← rat_mul_sub, rat_mul_eq_zero_iff hlam, rat_fmin_mul_left hlam]
    congr 1 <;> funext u <;> split <;> simp only [Rat.mul_add, Rat.mul_neg] <;> rfl

private theorem vrAccumulateHeadToNode_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (decay : DecayModel) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) (gamma : Rat)
    (htok1 : ∃ t ts, vr1.run.pendingTokens = t :: ts ∧ t.measureId = (cg.nodes t.targetNode).measure)
    (htok2 : ∃ t ts, vr2.run.pendingTokens = t :: ts ∧ t.measureId = ((scaleCoreGraph lam cg).nodes t.targetNode).measure) :
    (vrAccumulateHeadToNode adp2 decay vr2 gamma htok2).world = (vrAccumulateHeadToNode adp1 decay vr1 gamma htok1).world ∧
    (vrAccumulateHeadToNode adp2 decay vr2 gamma htok2).run =
      scaleRunState lam (vrAccumulateHeadToNode adp1 decay vr1 gamma htok1).run := by
  have hproj : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus)
      (htok : ∃ t ts, vr0.run.pendingTokens = t :: ts ∧ t.measureId = (cg0.nodes t.targetNode).measure)
      (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) (heq : vr0.run.pendingTokens = t :: ts),
      let v := t.targetNode
      let m := (cg0.nodes v).measure
      let beta := if t.isContinuous && decide (gamma > 0) && decide (t.effSpan > 0) then fclamp (decay.eval gamma t.effSpan).2 0 1 else 1
      let kept := beta * t.amount
      let leaked := t.amount - kept
      let acc0 := vr0.run.nodeAcc v
      let p0 := if decide (leaked > 0) || !(decide (acc0 > 0) && decide (kept > 0)) then resolvePoolLocus adp0 vr0.world t.locus none (tokenWeightedLoci t 1) else (vr0.world, t.locus)
      let eu := emitUnhandled adp0 p0.1 vr0.run.nextChannelId vr0.run.unhandledChs m t.effSpan leaked p0.2 (some (.nodeLeak v.val)) vr0.run.sourceTag vr0.run.contextId vr0.run.runId
      let m2 := if acc0 > 0 ∧ kept > 0 then
                  let existingOpt := match vr0.run.nodeLocus v with | some oldL => some (oldL, acc0) | none => none
                  let (w1, ml) := resolvePoolLocus adp0 eu.1 p0.2 existingOpt (tokenWeightedLoci t beta)
                  (w1, some ml)
                else if acc0 > 0 then (eu.1, vr0.run.nodeLocus v) else (eu.1, some p0.2)
      (vrAccumulateHeadToNode adp0 decay vr0 gamma htok).world = m2.1 ∧
      (vrAccumulateHeadToNode adp0 decay vr0 gamma htok).run =
        { vr0.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2
                     , nodeCleanAcc := fun u => if u = v ∧ (t.cleanCredit && t.zeroRejected.isEmpty) then
                         vr0.run.nodeCleanAcc u + kept else vr0.run.nodeCleanAcc u
                     , nodeZeroRejected := fun u => if u = v then
                         mergeRejections acc0 kept (vr0.run.nodeZeroRejected u) t.zeroRejected
                         else vr0.run.nodeZeroRejected u
                     , nodeAcc := fun u => if u = v then vr0.run.nodeAcc u + kept else vr0.run.nodeAcc u
                     , nodeLocus := fun u => if u = v then m2.2 else vr0.run.nodeLocus u
                     , pendingTokens := ts, ledger := ledgerUnhandled vr0.run.ledger m leaked } := by
    intro cg0 adp0 vr0 htok t ts heq
    rcases vr0 with ⟨w0, r0, inv0⟩
    cases r0; dsimp only at heq htok ⊢; subst heq
    exact ⟨rfl, rfl⟩
  rcases htok1 with ⟨t, ts, h1, hmeq⟩
  have h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
    rw [hr]; simp [scaleRunState, h1]
  have hp1 := hproj adp1 vr1 ⟨t, ts, h1, hmeq⟩ t ts h1
  have hp2 := hproj adp2 vr2 htok2 (scaleToken lam t) (ts.map (scaleToken lam)) h2
  rw [hp1.1, hp1.2, hp2.1, hp2.2]
  dsimp only
  rw [hw, hr]
  simp only [show (scaleToken lam t).effSpan = t.effSpan from rfl]
  dsimp only [scaleRunState, scaleCoreGraph, scaleToken]
  rw [scaleCoreNode_measure]
  let beta0 : Rat := if t.isContinuous && decide (gamma > 0) && decide (t.effSpan > 0) then fclamp (decay.eval gamma t.effSpan).2 0 1 else 1
  have hkept : beta0 * (lam * t.amount) = lam * (beta0 * t.amount) := by
    rw [← Rat.mul_assoc, Rat.mul_comm beta0 lam, Rat.mul_assoc]
  have hleak : lam * t.amount - lam * (beta0 * t.amount) = lam * (t.amount - beta0 * t.amount) := rat_mul_sub.symm
  have hlpos : decide (lam * (t.amount - beta0 * t.amount) > 0) = decide (t.amount - beta0 * t.amount > 0) := by
    by_cases h : t.amount - beta0 * t.amount > 0
    · simp [h, (rat_mul_pos_iff hlam).mpr h]
    · have h' : ¬ (lam * (t.amount - beta0 * t.amount) > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
      simp [h, h']
  have ha0pos : decide (lam * vr1.run.nodeAcc t.targetNode > 0) = decide (vr1.run.nodeAcc t.targetNode > 0) := by
    by_cases h : vr1.run.nodeAcc t.targetNode > 0
    · simp [h, (rat_mul_pos_iff hlam).mpr h]
    · have h' : ¬ (lam * vr1.run.nodeAcc t.targetNode > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
      simp [h, h']
  have hkpos : decide (lam * (beta0 * t.amount) > 0) = decide (beta0 * t.amount > 0) := by
    by_cases h : beta0 * t.amount > 0
    · simp [h, (rat_mul_pos_iff hlam).mpr h]
    · have h' : ¬ (lam * (beta0 * t.amount) > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
      simp [h, h']
  have htw1 : tokenWeightedLoci (scaleToken lam t) 1 = (tokenWeightedLoci t 1).map (fun p => (p.1, lam * p.2)) :=
    tokenWeightedLoci_scale lam hlam t 1
  have htwb : tokenWeightedLoci (scaleToken lam t) beta0 = (tokenWeightedLoci t beta0).map (fun p => (p.1, lam * p.2)) :=
    tokenWeightedLoci_scale lam hlam t beta0
  have hrp0 := resolvePoolLocus_scale adp1 adp2 lam hlam hdim.1 vr1.world t.locus none (tokenWeightedLoci t 1)
  simp only [Option.map_none] at hrp0
  have hp0_eq :
      (if (decide (lam * (t.amount - beta0 * t.amount) > 0) ||
           !(decide (lam * vr1.run.nodeAcc t.targetNode > 0) && decide (lam * (beta0 * t.amount) > 0))) = true then
         resolvePoolLocus adp2 vr1.world t.locus none (tokenWeightedLoci (scaleToken lam t) 1)
       else (vr1.world, t.locus)) =
      (if (decide (t.amount - beta0 * t.amount > 0) ||
           !(decide (vr1.run.nodeAcc t.targetNode > 0) && decide (beta0 * t.amount > 0))) = true then
         resolvePoolLocus adp1 vr1.world t.locus none (tokenWeightedLoci t 1)
       else (vr1.world, t.locus)) := by
    rw [hlpos, ha0pos, hkpos, htw1, hrp0]
  change
    (let p0 := if (decide (lam * t.amount - beta0 * (lam * t.amount) > 0) ||
                   !(decide (lam * vr1.run.nodeAcc t.targetNode > 0) && decide (beta0 * (lam * t.amount) > 0))) = true then
                 resolvePoolLocus adp2 vr1.world t.locus none (tokenWeightedLoci (scaleToken lam t) 1)
               else (vr1.world, t.locus)
     let eu := emitUnhandled adp2 p0.1 vr1.run.nextChannelId (vr1.run.unhandledChs.map (scaleUnhandledCh lam))
                 (cg.nodes t.targetNode).measure t.effSpan (lam * t.amount - beta0 * (lam * t.amount)) p0.2
                 (some (.nodeLeak t.targetNode.val)) vr1.run.sourceTag vr1.run.contextId vr1.run.runId
     let m2 := if lam * vr1.run.nodeAcc t.targetNode > 0 ∧ beta0 * (lam * t.amount) > 0 then
                 let existingOpt := match vr1.run.nodeLocus t.targetNode with
                   | some oldL => some (oldL, lam * vr1.run.nodeAcc t.targetNode)
                   | none => none
                 let (w1, ml) := resolvePoolLocus adp2 eu.1 p0.2 existingOpt (tokenWeightedLoci (scaleToken lam t) beta0)
                 (w1, some ml)
               else if lam * vr1.run.nodeAcc t.targetNode > 0 then (eu.1, vr1.run.nodeLocus t.targetNode)
               else (eu.1, some p0.2)
     m2.1) = _ ∧
    (let p0 := if (decide (lam * t.amount - beta0 * (lam * t.amount) > 0) ||
                   !(decide (lam * vr1.run.nodeAcc t.targetNode > 0) && decide (beta0 * (lam * t.amount) > 0))) = true then
                 resolvePoolLocus adp2 vr1.world t.locus none (tokenWeightedLoci (scaleToken lam t) 1)
               else (vr1.world, t.locus)
     let eu := emitUnhandled adp2 p0.1 vr1.run.nextChannelId (vr1.run.unhandledChs.map (scaleUnhandledCh lam))
                 (cg.nodes t.targetNode).measure t.effSpan (lam * t.amount - beta0 * (lam * t.amount)) p0.2
                 (some (.nodeLeak t.targetNode.val)) vr1.run.sourceTag vr1.run.contextId vr1.run.runId
     let m2 := if lam * vr1.run.nodeAcc t.targetNode > 0 ∧ beta0 * (lam * t.amount) > 0 then
                 let existingOpt := match vr1.run.nodeLocus t.targetNode with
                   | some oldL => some (oldL, lam * vr1.run.nodeAcc t.targetNode)
                   | none => none
                 let (w1, ml) := resolvePoolLocus adp2 eu.1 p0.2 existingOpt (tokenWeightedLoci (scaleToken lam t) beta0)
                 (w1, some ml)
               else if lam * vr1.run.nodeAcc t.targetNode > 0 then (eu.1, vr1.run.nodeLocus t.targetNode)
               else (eu.1, some p0.2)
     ({ vr1.run with
        nextChannelId := eu.2.1, unhandledChs := eu.2.2
      , nodeAcc := fun u => if u = t.targetNode then lam * vr1.run.nodeAcc u + beta0 * (lam * t.amount) else lam * vr1.run.nodeAcc u
      , nodeCleanAcc := fun u => if u = t.targetNode ∧ (t.cleanCredit && t.zeroRejected.isEmpty) then
          lam * vr1.run.nodeCleanAcc u + beta0 * (lam * t.amount) else lam * vr1.run.nodeCleanAcc u
      , nodeZeroRejected := fun u => if u = t.targetNode then
          mergeRejections (lam * vr1.run.nodeAcc t.targetNode) (beta0 * (lam * t.amount))
            (vr1.run.nodeZeroRejected u) t.zeroRejected else vr1.run.nodeZeroRejected u
      , nodeLocus := fun u => if u = t.targetNode then m2.2 else vr1.run.nodeLocus u
      , intBufs := vr1.run.intBufs.map (scaleIntBuf lam), inChannels := vr1.run.inChannels.map (scaleInCh lam)
      , outChannels := vr1.run.outChannels.map (scaleOutCh lam), pendingTokens := ts.map (scaleToken lam)
      , ledger := ledgerUnhandled (fun m => scaleLedger lam (vr1.run.ledger m)) (cg.nodes t.targetNode).measure (lam * t.amount - beta0 * (lam * t.amount)) } : RunState nM nC nCV Locus)) = _
  rw [hkept, hleak, hp0_eq]
  dsimp only
  rw [emitUnhandled_scale adp1 adp2 lam hlam hdim]
  let p0 := if (decide (t.amount - beta0 * t.amount > 0) ||
                !(decide (vr1.run.nodeAcc t.targetNode > 0) && decide (beta0 * t.amount > 0))) = true then
              resolvePoolLocus adp1 vr1.world t.locus none (tokenWeightedLoci t 1)
            else (vr1.world, t.locus)
  let eu0 := emitUnhandled adp1 p0.1 vr1.run.nextChannelId vr1.run.unhandledChs (cg.nodes t.targetNode).measure t.effSpan
               (t.amount - beta0 * t.amount) p0.2 (some (.nodeLeak t.targetNode.val)) vr1.run.sourceTag vr1.run.contextId vr1.run.runId
  have hmerge2 :
      (if lam * vr1.run.nodeAcc t.targetNode > 0 ∧ lam * (beta0 * t.amount) > 0 then
        let existingOpt := match vr1.run.nodeLocus t.targetNode with
          | some oldL => some (oldL, lam * vr1.run.nodeAcc t.targetNode)
          | none => none
        let (w1, ml) := resolvePoolLocus adp2 eu0.1 p0.2 existingOpt (tokenWeightedLoci (scaleToken lam t) beta0)
        (w1, some ml)
      else if lam * vr1.run.nodeAcc t.targetNode > 0 then (eu0.1, vr1.run.nodeLocus t.targetNode)
      else (eu0.1, some p0.2)) =
      (if vr1.run.nodeAcc t.targetNode > 0 ∧ beta0 * t.amount > 0 then
        let existingOpt := match vr1.run.nodeLocus t.targetNode with
          | some oldL => some (oldL, vr1.run.nodeAcc t.targetNode)
          | none => none
        let (w1, ml) := resolvePoolLocus adp1 eu0.1 p0.2 existingOpt (tokenWeightedLoci t beta0)
        (w1, some ml)
      else if vr1.run.nodeAcc t.targetNode > 0 then (eu0.1, vr1.run.nodeLocus t.targetNode)
      else (eu0.1, some p0.2)) := by
    have h1' : (lam * vr1.run.nodeAcc t.targetNode > 0) ↔ (vr1.run.nodeAcc t.targetNode > 0) := rat_mul_pos_iff hlam
    have h2' : (lam * (beta0 * t.amount) > 0) ↔ (beta0 * t.amount > 0) := rat_mul_pos_iff hlam
    by_cases ha : vr1.run.nodeAcc t.targetNode > 0
    · by_cases hk : beta0 * t.amount > 0
      · simp only [ha, hk, h1'.mpr ha, h2'.mpr hk, and_self, ↓reduceIte, htwb]
        have hex : (match vr1.run.nodeLocus t.targetNode with
                    | some oldL => some (oldL, lam * vr1.run.nodeAcc t.targetNode)
                    | none => none) =
                   (match vr1.run.nodeLocus t.targetNode with
                    | some oldL => some (oldL, vr1.run.nodeAcc t.targetNode)
                    | none => none).map (fun p : Locus × Rat => (p.1, lam * p.2)) := by
          cases vr1.run.nodeLocus t.targetNode <;> rfl
        rw [hex, resolvePoolLocus_scale adp1 adp2 lam hlam hdim.1]
      · have hk' : ¬ (lam * (beta0 * t.amount) > 0) := fun hp => hk (h2'.mp hp)
        simp [ha, hk, h1'.mpr ha, hk']
    · have ha' : ¬ (lam * vr1.run.nodeAcc t.targetNode > 0) := fun hp => ha (h1'.mp hp)
      simp [ha, ha']
  dsimp only
  rw [hmerge2]
  refine ⟨rfl, ?_⟩
  simp only [ledgerUnhandled_scale, mergeRejections, rat_mul_gt_zero_iff hlam]
  congr 1 <;> funext u <;> split <;> simp only [Rat.mul_add] <;> rfl

private theorem vrFireFromNode_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (v : Fin nCV) (amt dTau : Rat) (loc : Locus) (es : List (CoreEdge nCV))
    (hamt1 : (0 : Rat) ≤ amt ∧ amt ≤ vr1.run.nodeAcc v)
    (hamt2 : (0 : Rat) ≤ lam * amt ∧ lam * amt ≤ vr2.run.nodeAcc v) :
    (vrFireFromNode adp2 vr2 v (lam * amt) dTau loc (es.map (scaleCoreEdge lam)) hamt2).world =
      (vrFireFromNode adp1 vr1 v amt dTau loc es hamt1).world ∧
    (vrFireFromNode adp2 vr2 v (lam * amt) dTau loc (es.map (scaleCoreEdge lam)) hamt2).run =
      scaleRunState lam (vrFireFromNode adp1 vr1 v amt dTau loc es hamt1).run := by
  unfold vrFireFromNode; dsimp only; rw [hw, hr]
  dsimp only [scaleRunState, scaleCoreGraph]
  simp only [rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]
  rw [scaleCoreNode_measure, allocateEdges_scale, routeAllocated_scale adp1 adp2 lam hlam hdim.1 (cleanCredit := _), emitUnhandled_scale adp1 adp2 lam hlam hdim]
  refine ⟨rfl, ?_⟩
  simp only [ledgerUnhandled_scale, ← rat_mul_sub, rat_mul_eq_zero_iff hlam, rat_clampNonneg_mul_left hlam]
  congr 1 <;> funext u <;> split <;> simp only [Rat.mul_add, Rat.mul_neg] <;> rfl

private theorem vrRouteHeadInternal_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (dTau qEps : Rat)
    (htok1 : ∃ t ts, vr1.run.pendingTokens = t :: ts)
    (htok2 : ∃ t ts, vr2.run.pendingTokens = t :: ts) :
    (vrRouteHeadInternal adp2 vr2 dTau qEps htok2).world = (vrRouteHeadInternal adp1 vr1 dTau qEps htok1).world ∧
    (vrRouteHeadInternal adp2 vr2 dTau qEps htok2).run =
      scaleRunState lam (vrRouteHeadInternal adp1 vr1 dTau qEps htok1).run := by
  have hproj : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus)
      (htok : ∃ t ts, vr0.run.pendingTokens = t :: ts)
      (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) (heq : vr0.run.pendingTokens = t :: ts),
      let pKey := if t.isContinuous then some (.routerSpill t.targetNode.val t.streamKey) else none
      if (decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps * t.refScale)) = true then
        let eu := emitUnhandled adp0 vr0.world vr0.run.nextChannelId vr0.run.unhandledChs t.measureId (t.terminalDt dTau) t.amount t.locus pKey vr0.run.sourceTag vr0.run.contextId vr0.run.runId
        (vrRouteHeadInternal adp0 vr0 dTau qEps htok).world = eu.1 ∧
        (vrRouteHeadInternal adp0 vr0 dTau qEps htok).run =
          { vr0.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, pendingTokens := ts
                       , ledger := ledgerUnhandled vr0.run.ledger t.measureId t.amount }
      else
        let al := allocateEdges (coreOutEdges cg0 t.targetNode) t.amount
        let rt := routeAllocated adp0 vr0.world t.measureId t.locus t.isContinuous t.streamKey dTau al.1 vr0.run.intBufs ts (t.zeroHops + 1) t.refScale t.zeroRejected (some (fmin t.spanDt dTau)) (t.cleanCredit && t.zeroRejected.isEmpty)
        let eu := emitUnhandled adp0 rt.1 vr0.run.nextChannelId vr0.run.unhandledChs t.measureId (t.terminalDt dTau) al.2 t.locus pKey vr0.run.sourceTag vr0.run.contextId vr0.run.runId
        (vrRouteHeadInternal adp0 vr0 dTau qEps htok).world = eu.1 ∧
        (vrRouteHeadInternal adp0 vr0 dTau qEps htok).run =
          { vr0.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, intBufs := rt.2.1, pendingTokens := rt.2.2
                       , ledger := ledgerUnhandled vr0.run.ledger t.measureId al.2 } := by
    intro cg0 adp0 vr0 htok t ts heq
    rcases vr0 with ⟨w0, r0, inv0⟩
    cases r0; dsimp only at heq htok ⊢; subst heq
    unfold vrRouteHeadInternal
    dsimp only
    by_cases hlt : (decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps * t.refScale)) = true
    · rw [ite_eq_left hlt, ite_eq_left hlt]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hlt, ite_eq_right hlt]; exact ⟨rfl, rfl⟩
  rcases htok1 with ⟨t, ts, h1⟩
  have h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
    rw [hr]; simp [scaleRunState, h1]
  have hp1 := hproj adp1 vr1 ⟨t, ts, h1⟩ t ts h1
  have hp2 := hproj adp2 vr2 htok2 (scaleToken lam t) (ts.map (scaleToken lam)) h2
  have hlt_iff : ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale) ↔ (t.amount < qEps * t.refScale) := by
    dsimp only [scaleToken]
    have hcomm : qEps * (lam * t.refScale) = lam * (qEps * t.refScale) := by
      rw [← Rat.mul_assoc, Rat.mul_comm qEps lam, Rat.mul_assoc]
    rw [hcomm, rat_mul_lt_mul_iff_left hlam]
  have hcond_eq : (decide ((scaleToken lam t).zeroHops ≥ nCV) && decide (qEps > 0) && decide ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale)) =
                  (decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps * t.refScale)) := by
    have hd : decide ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale) = decide (t.amount < qEps * t.refScale) := by
      by_cases h : t.amount < qEps * t.refScale
      · simp [h, hlt_iff.mpr h]
      · have h' : ¬ ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale) := fun hh => h (hlt_iff.mp hh)
        simp [h, h']
    rw [hd]; rfl
  by_cases hlt : (decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps * t.refScale)) = true
  · have hlt2 : (decide ((scaleToken lam t).zeroHops ≥ nCV) && decide (qEps > 0) && decide ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale)) = true :=
      hcond_eq.trans hlt
    dsimp only at hp1 hp2
    rw [ite_eq_left hlt] at hp1; rw [ite_eq_left hlt2] at hp2
    rw [hp1.1, hp1.2, hp2.1, hp2.2, hw, hr]; dsimp only [scaleRunState, scaleToken]
    rw [emitUnhandled_scale adp1 adp2 lam hlam hdim]
    exact ⟨rfl, by simp only [ledgerUnhandled_scale]; rfl⟩
  · have hlt2 : ¬ ((decide ((scaleToken lam t).zeroHops ≥ nCV) && decide (qEps > 0) && decide ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale)) = true) :=
      fun hh => hlt (hcond_eq.symm.trans hh)
    dsimp only at hp1 hp2
    rw [ite_eq_right hlt] at hp1; rw [ite_eq_right hlt2] at hp2
    rw [hp1.1, hp1.2, hp2.1, hp2.2, hw, hr]; dsimp only [scaleRunState, scaleToken]
    rw [coreOutEdges_scale, allocateEdges_scale, routeAllocated_scale adp1 adp2 lam hlam hdim.1 (cleanCredit := _) (spanDt := some (fmin t.spanDt dTau)),
        emitUnhandled_scale adp1 adp2 lam hlam hdim]
    exact ⟨rfl, by simp only [ledgerUnhandled_scale]; rfl⟩

private theorem vrStepOneIntBuf_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) (eid : Nat) :
    (vrStepOneIntBuf adp2 vr2 eid).world = (vrStepOneIntBuf adp1 vr1 eid).world ∧
    (vrStepOneIntBuf adp2 vr2 eid).run = scaleRunState lam (vrStepOneIntBuf adp1 vr1 eid).run := by
  unfold vrStepOneIntBuf; dsimp only; rw [hw, hr]; dsimp only [scaleRunState]
  rw [stepOneIntBufList_scale adp1 adp2 lam hlam hdim.1]
  exact ⟨rfl, by simp [List.map_append]⟩

private theorem vrDropHeadUnhandled_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h1 : vr1.run.pendingTokens = t :: ts)
    (h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam))
    (dTau : Rat) (pk : Option UnhandledKey) :
    (vrDropHeadUnhandled adp2 vr2 (scaleToken lam t) (ts.map (scaleToken lam)) h2 dTau pk).world =
      (vrDropHeadUnhandled adp1 vr1 t ts h1 dTau pk).world ∧
    (vrDropHeadUnhandled adp2 vr2 (scaleToken lam t) (ts.map (scaleToken lam)) h2 dTau pk).run =
      scaleRunState lam (vrDropHeadUnhandled adp1 vr1 t ts h1 dTau pk).run := by
  unfold vrDropHeadUnhandled; dsimp only; rw [hw, hr]; dsimp only [scaleRunState, scaleToken]
  rw [emitUnhandled_scale adp1 adp2 lam hlam hdim]
  exact ⟨rfl, by simp [ledgerUnhandled_scale]⟩

private theorem vrFeedHeadToOutCh_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (htok1 : ∃ t ts, vr1.run.pendingTokens = t :: ts)
    (htok2 : ∃ t ts, vr2.run.pendingTokens = t :: ts)
    (cId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat) :
    (vrFeedHeadToOutCh adp2 vr2 htok2 cId params (topoB.scale lam) tickDt).world =
      (vrFeedHeadToOutCh adp1 vr1 htok1 cId params topoB tickDt).world ∧
    (vrFeedHeadToOutCh adp2 vr2 htok2 cId params (topoB.scale lam) tickDt).run =
      scaleRunState lam (vrFeedHeadToOutCh adp1 vr1 htok1 cId params topoB tickDt).run := by
  have hproj : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus)
      (htok : ∃ t ts, vr0.run.pendingTokens = t :: ts) (tB : Bandwidth Rat)
      (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) (heq : vr0.run.pendingTokens = t :: ts),
      let r := vrFeedHeadToOutCh adp0 vr0 htok cId params tB tickDt
      let wr := if t.blockedAt t.targetNode then
          let d := vrDropBlockedOutHead adp0 vr0 t ts heq tickDt
          (d.world, d.run)
        else vrFeedHeadToOutChWorldRun adp0 vr0 t ts cId params tB tickDt
      r.world = wr.1 ∧ r.run = wr.2 := by
    intro cg0 adp0 vr0 htok tB t ts heq
    dsimp only
    unfold vrFeedHeadToOutCh; split
    · rename_i hnil; rw [heq] at hnil; cases hnil
    · rename_i t' ts' hcons; rw [heq] at hcons; cases hcons; split <;> exact ⟨rfl, rfl⟩
  rcases htok1 with ⟨t, ts, h1⟩
  have h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
    rw [hr]; simp [scaleRunState, h1]
  have hp1 := hproj adp1 vr1 ⟨t, ts, h1⟩ topoB t ts h1
  have hp2 := hproj adp2 vr2 htok2 (topoB.scale lam) _ _ h2
  rw [hp1.1, hp1.2, hp2.1, hp2.2]
  have hblock : (scaleToken lam t).blockedAt (scaleToken lam t).targetNode = t.blockedAt t.targetNode := rfl
  rw [hblock]
  split
  · exact vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr t ts h1 h2 (t.terminalDt (clampNonneg (fmin t.remDt tickDt))) (if t.isContinuous then some (.restSpill t.targetNode.val t.streamKey) else none)
  have hbody :
      vrFeedHeadToOutChWorldRun adp2 vr2 (scaleToken lam t) (ts.map (scaleToken lam)) cId params (topoB.scale lam) tickDt =
      let res := vrFeedHeadToOutChWorldRun adp1 vr1 t ts cId params topoB tickDt
      (res.1, scaleRunState lam res.2) := by
    rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
    rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
    dsimp only [AdapterScalePair] at hdim
    unfold vrFeedHeadToOutChWorldRun; dsimp only; rw [hw, hr]; dsimp only [scaleRunState]
    rw [refillOutCh_scale ⟨o1, s1, c1, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hdim.1]
    cases href : refillOutCh ⟨o1, s1, c1, m1, d1⟩ vr1.world t tickDt vr1.run.outChannels with
    | some p => simp only [Option.map_some]
    | none =>
      simp only [Option.map_none]
      have htw := tokenWeightedLoci_scale lam hlam t 1
      have hrp := resolvePoolLocus_scale ⟨o1, s1, c1, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hdim.1 vr1.world t.locus none (tokenWeightedLoci t 1)
      simp only [Option.map_none] at hrp
      have hrp' : resolvePoolLocus ⟨o2, s2, c2, m2, d2⟩ vr1.world (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) =
                  resolvePoolLocus ⟨o1, s1, c1, m1, d1⟩ vr1.world t.locus none (tokenWeightedLoci t 1) := by
        rw [htw]; exact hrp
      rw [hrp']
      simp only [scaleToken]
      let p0 := resolvePoolLocus ⟨o1, s1, c1, m1, d1⟩ vr1.world t.locus none (tokenWeightedLoci t 1)
      have hop := hdim.2.1 p0.1
        { channel := mkCh vr1.run.contextId vr1.run.runId vr1.run.nextChannelId, direction := .out
        , measureId := t.measureId, conceptId := some cId
        , params := params, topologyBandwidth := topoB, locus := p0.2, sourceTag := vr1.run.sourceTag }
      cases h1o : o1 p0.1
        { channel := mkCh vr1.run.contextId vr1.run.runId vr1.run.nextChannelId, direction := .out
        , measureId := t.measureId, conceptId := some cId
        , params := params, topologyBandwidth := topoB, locus := p0.2, sourceTag := vr1.run.sourceTag } with
      | mk w1raw rep =>
        simp only [h1o] at hop
        dsimp only [p0] at hop
        simp only [hop]
        have hclose_rest :
            ∀ (w1' : W) (eb : Bandwidth Rat),
            (let fsk := if t.isContinuous = true then t.streamKey else StreamKey.outFlow vr1.run.nextChannelId
             let wClose := c2 w1' { channel := mkCh vr1.run.contextId vr1.run.runId vr1.run.nextChannelId, direction := .out, measureId := t.measureId, conceptId := some cId, reason := .byWorld, params := params, locus := rep.newLocus.getD p0.2, sourceTag := vr1.run.sourceTag }
             let restAl := allocateEdges (coreExitEdges (scaleCoreGraph lam cg) t.targetNode .rest) (lam * t.amount)
             let avail0 := clampNonneg (fmin t.remDt tickDt)
             let restSpan := if t.isContinuous then fmin t.effSpan avail0 else 0
             let routeSpan := if t.isContinuous then some restSpan else none
             let spillDt := if t.isContinuous then restSpan else avail0
             let spillKey := if t.isContinuous then some (UnhandledKey.restSpill t.targetNode.val fsk) else none
             let rt := routeAllocated ⟨o2, s2, c2, m2, d2⟩ wClose t.measureId (rep.newLocus.getD p0.2) t.isContinuous fsk avail0 restAl.1 (vr1.run.intBufs.map (scaleIntBuf lam)) (ts.map (scaleToken lam)) (t.zeroHops + 1) (lam * t.refScale) (.node t.targetNode :: t.zeroRejected) routeSpan false
             let eu := emitUnhandled ⟨o2, s2, c2, m2, d2⟩ rt.1 (vr1.run.nextChannelId + 1) (vr1.run.unhandledChs.map (scaleUnhandledCh lam)) t.measureId spillDt restAl.2 (rep.newLocus.getD p0.2) spillKey vr1.run.sourceTag vr1.run.contextId vr1.run.runId
             let ch : OutChState nM nC nCV Locus := { channelId := vr1.run.nextChannelId, nodeId := t.targetNode, measureId := t.measureId, conceptId := cId, params := params, effB := clampBandwidth (eb.scale lam), q := 0, refScale := lam * t.refScale, openLocus := p0.2, locus := rep.newLocus.getD p0.2, streamKey := none, flowStreamKey := fsk, fedThisTick := true, steppedThisTick := true, closed := true, availDt := 0, zeroHops := t.zeroHops, zeroRejected := [] }
             (eu.1, { vr1.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, nodeAcc := fun v => lam * vr1.run.nodeAcc v, nodeCleanAcc := fun v => lam * vr1.run.nodeCleanAcc v, intBufs := rt.2.1, inChannels := vr1.run.inChannels.map (scaleInCh lam), outChannels := vr1.run.outChannels.map (scaleOutCh lam) ++ [ch], pendingTokens := rt.2.2, ledger := ledgerUnhandled (fun m => scaleLedger lam (vr1.run.ledger m)) t.measureId restAl.2 })) =
            (let fsk := if t.isContinuous = true then t.streamKey else StreamKey.outFlow vr1.run.nextChannelId
             let wClose := c1 w1' { channel := mkCh vr1.run.contextId vr1.run.runId vr1.run.nextChannelId, direction := .out, measureId := t.measureId, conceptId := some cId, reason := .byWorld, params := params, locus := rep.newLocus.getD p0.2, sourceTag := vr1.run.sourceTag }
             let restAl := allocateEdges (coreExitEdges cg t.targetNode .rest) t.amount
             let avail0 := clampNonneg (fmin t.remDt tickDt)
             let restSpan := if t.isContinuous then fmin t.effSpan avail0 else 0
             let routeSpan := if t.isContinuous then some restSpan else none
             let spillDt := if t.isContinuous then restSpan else avail0
             let spillKey := if t.isContinuous then some (UnhandledKey.restSpill t.targetNode.val fsk) else none
             let rt := routeAllocated ⟨o1, s1, c1, m1, d1⟩ wClose t.measureId (rep.newLocus.getD p0.2) t.isContinuous fsk avail0 restAl.1 vr1.run.intBufs ts (t.zeroHops + 1) t.refScale (.node t.targetNode :: t.zeroRejected) routeSpan false
             let eu := emitUnhandled ⟨o1, s1, c1, m1, d1⟩ rt.1 (vr1.run.nextChannelId + 1) vr1.run.unhandledChs t.measureId spillDt restAl.2 (rep.newLocus.getD p0.2) spillKey vr1.run.sourceTag vr1.run.contextId vr1.run.runId
             let ch : OutChState nM nC nCV Locus := { channelId := vr1.run.nextChannelId, nodeId := t.targetNode, measureId := t.measureId, conceptId := cId, params := params, effB := clampBandwidth eb, q := 0, refScale := t.refScale, openLocus := p0.2, locus := rep.newLocus.getD p0.2, streamKey := none, flowStreamKey := fsk, fedThisTick := true, steppedThisTick := true, closed := true, availDt := 0, zeroHops := t.zeroHops, zeroRejected := [] }
             (eu.1, scaleRunState lam { vr1.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, intBufs := rt.2.1, outChannels := vr1.run.outChannels ++ [ch], pendingTokens := rt.2.2, ledger := ledgerUnhandled vr1.run.ledger t.measureId restAl.2 })) := by
          intro w1' eb
          simp only [coreExitEdges_scale, allocateEdges_scale]
          have hwc : c2 w1' { channel := mkCh vr1.run.contextId vr1.run.runId vr1.run.nextChannelId, direction := .out, measureId := t.measureId, conceptId := some cId, reason := .byWorld, params := params, locus := rep.newLocus.getD p0.2, sourceTag := vr1.run.sourceTag } =
                     c1 w1' { channel := mkCh vr1.run.contextId vr1.run.runId vr1.run.nextChannelId, direction := .out, measureId := t.measureId, conceptId := some cId, reason := .byWorld, params := params, locus := rep.newLocus.getD p0.2, sourceTag := vr1.run.sourceTag } :=
            congrFun (congrFun hdim.2.2.2.1 w1') _
          rw [hwc,
              routeAllocated_scale ⟨o1, s1, c1, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hdim.1 (spanDt := _) (cleanCredit := false),
              emitUnhandled_scale ⟨o1, s1, c1, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hdim,
              clampBandwidth_scale hlam]
          simp only [scaleRunState, List.map_append, List.map_cons, List.map_nil, scaleOutCh, Rat.mul_zero, ledgerUnhandled_scale]
        cases hEB : rep.effectiveB with
        | infinite =>
          simp only [bwScale_inf]
          cases rep.shouldClose with
          | true =>
            simp only [↓reduceIte]
            have h := hclose_rest w1raw .infinite
            simp only [bwScale_inf] at h
            exact h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, scaleOutCh, clampBandwidth, bwScale_inf, recordArrival, rat_mul_gt_zero_iff hlam]
            by_cases ht : t.amount > 0 <;> simp only [ht, ↓reduceIte] <;> rfl
        | finite b0 =>
          simp only [bwScale_finite]
          have hcb : clampBandwidth (.finite (lam * b0)) = (clampBandwidth (.finite b0)).scale lam := by
            simpa only [bwScale_finite] using clampBandwidth_scale hlam (.finite b0)
          by_cases hneg : b0 < 0
          · have hneg' : lam * b0 < 0 := (rat_mul_lt_zero_iff hlam).mpr hneg
            have hd := (hdim.2.2.2.2 w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId vr1.run.nextChannelId), reported := b0, clamped := 0 }).1 (Or.inl rfl)
            simp only [Rat.mul_zero] at hd
            simp only [hneg, hneg', ↓reduceIte, hd]
            cases rep.shouldClose with
            | true =>
              simp only [↓reduceIte]
              have h := hclose_rest (d1 w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId vr1.run.nextChannelId), reported := b0, clamped := 0 }) (.finite b0)
              simp only [bwScale_finite] at h
              exact h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, scaleOutCh, hcb, recordArrival, rat_mul_gt_zero_iff hlam]
              by_cases ht : t.amount > 0 <;> simp only [ht, ↓reduceIte] <;> rfl
          · have hneg' : ¬ (lam * b0 < 0) := fun hp => hneg ((rat_mul_lt_zero_iff hlam).mp hp)
            simp only [hneg, hneg', ↓reduceIte]
            cases rep.shouldClose with
            | true =>
              simp only [↓reduceIte]
              have h := hclose_rest w1raw (.finite b0)
              simp only [bwScale_finite] at h
              exact h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, scaleOutCh, hcb, recordArrival, rat_mul_gt_zero_iff hlam]
              by_cases ht : t.amount > 0 <;> simp only [ht, ↓reduceIte] <;> rfl
  exact ⟨by rw [hbody], by rw [hbody]⟩

private theorem vrPromoteByPred_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (p1 p2 : Token nM nCV Locus → Bool)
    (hp : ∀ t, p2 (scaleToken lam t) = p1 t)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrPromoteByPred (scaleCoreGraph lam cg) p2 vr2).world = (vrPromoteByPred cg p1 vr1).world ∧
    (vrPromoteByPred (scaleCoreGraph lam cg) p2 vr2).run =
      scaleRunState lam (vrPromoteByPred cg p1 vr1).run := by
  have hex : ∀ ts : List (Token nM nCV Locus),
      extractFirst p2 (ts.map (scaleToken lam)) =
      (extractFirst p1 ts).map (fun q => (scaleToken lam q.1, q.2.map (scaleToken lam))) := by
    intro ts; induction ts with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, extractFirst, hp]
      cases p1 x with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
        cases extractFirst p1 xs <;> rfl
  have hex_eq : extractFirst p2 vr2.run.pendingTokens =
      (extractFirst p1 vr1.run.pendingTokens).map
        (fun q => (scaleToken lam q.1, q.2.map (scaleToken lam))) := by
    rw [hr]; exact hex vr1.run.pendingTokens
  have hnone : ∀ {cg0 : CoreGraph nM nC nCV} (p0 : Token nM nCV Locus → Bool) (vr0 : VerifiedRun cg0 W Locus),
      extractFirst p0 vr0.run.pendingTokens = none →
      vrPromoteByPred cg0 p0 vr0 = vr0 := by
    intro cg0 p0 vr0 hn; unfold vrPromoteByPred; split
    · rfl
    · rename_i pt rest hs; rw [hn] at hs; cases hs
  have hsome : ∀ {cg0 : CoreGraph nM nC nCV} (p0 : Token nM nCV Locus → Bool) (vr0 : VerifiedRun cg0 W Locus)
      (pt : Token nM nCV Locus) (rest : List (Token nM nCV Locus)),
      extractFirst p0 vr0.run.pendingTokens = some (pt, rest) →
      (vrPromoteByPred cg0 p0 vr0).world = vr0.world ∧
      (vrPromoteByPred cg0 p0 vr0).run = { vr0.run with pendingTokens := pt :: rest } := by
    intro cg0 p0 vr0 pt rest hs; unfold vrPromoteByPred; split
    · rename_i hn; rw [hs] at hn; cases hn
    · rename_i pt' rest' hs'; rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl⟩
  cases h1 : extractFirst p1 vr1.run.pendingTokens with
  | none =>
    have h2 : extractFirst p2 vr2.run.pendingTokens = none := by rw [hex_eq, h1]; rfl
    rw [hnone p1 vr1 h1, hnone p2 vr2 h2]; exact ⟨hw, hr⟩
  | some q =>
    rcases q with ⟨pt, rest⟩
    have h2 : extractFirst p2 vr2.run.pendingTokens =
        some (scaleToken lam pt, rest.map (scaleToken lam)) := by rw [hex_eq, h1]; rfl
    rw [(hsome p1 vr1 pt rest h1).1, (hsome p1 vr1 pt rest h1).2,
        (hsome p2 vr2 _ _ h2).1, (hsome p2 vr2 _ _ h2).2]
    rw [hw, hr]; simp [scaleRunState, List.map_cons]

private theorem vrPromotePassThrough_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrPromotePassThrough (scaleCoreGraph lam cg) vr2).world = (vrPromotePassThrough cg vr1).world ∧
    (vrPromotePassThrough (scaleCoreGraph lam cg) vr2).run =
      scaleRunState lam (vrPromotePassThrough cg vr1).run := by
  apply vrPromoteByPred_scale lam (isPassThroughToken cg) (isPassThroughToken (scaleCoreGraph lam cg)) _ vr1 vr2 hw hr
  intro t; unfold isPassThroughToken scaleCoreGraph scaleToken
  dsimp only
  have hisp_nd : ∀ nd : CoreNode nM nC,
      (decide (t.measureId ≠ (scaleCoreNode lam nd).measure) ||
        match scaleCoreNode lam nd with | .router _ => true | _ => false) =
      (decide (t.measureId ≠ nd.measure) ||
        match nd with | .router _ => true | _ => false) := by
    intro nd; cases nd <;> rfl
  exact hisp_nd (cg.nodes t.targetNode)

private theorem hasUpstreamReadyStage2_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (se : List Nat) (v : Fin nCV) :
    hasUpstreamReadyStage2 (scaleCoreGraph lam cg) (scaleRunState lam r) se v =
    hasUpstreamReadyStage2 cg r se v := by
  unfold hasUpstreamReadyStage2
  have h1 : (r.intBufs.map (scaleIntBuf lam)).any (fun b =>
      !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) &&
      coreReach (scaleCoreGraph lam cg) b.targetNode v) =
      r.intBufs.any (fun b =>
      !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) &&
      coreReach cg b.targetNode v) := by
    induction r.intBufs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.any_cons, ih]
      have hq : decide ((scaleIntBuf lam b).q > 0) = decide (b.q > 0) :=
        decide_eq_decide.mpr (rat_mul_pos_iff hlam)
      have he : (scaleIntBuf lam b).edgeId = b.edgeId := rfl
      have hd : (scaleIntBuf lam b).availDt = b.availDt := rfl
      have ht : (scaleIntBuf lam b).targetNode = b.targetNode := rfl
      rw [hq, he, hd, ht, coreReach_scaleCoreGraph]
  have h2 : (r.outChannels.map (scaleOutCh lam)).any (fun c =>
      !c.closed && !c.steppedThisTick && decide (c.q > 0) &&
      (decide (c.effB = .infinite) || (decide (c.availDt > 0) && decide (c.effB ≠ .finite 0))) &&
      coreReach (scaleCoreGraph lam cg) c.nodeId v) =
      r.outChannels.any (fun c =>
      !c.closed && !c.steppedThisTick && decide (c.q > 0) &&
      (decide (c.effB = .infinite) || (decide (c.availDt > 0) && decide (c.effB ≠ .finite 0))) &&
      coreReach cg c.nodeId v) := by
    induction r.outChannels with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.any_cons, ih]
      have hq : decide ((scaleOutCh lam c).q > 0) = decide (c.q > 0) :=
        decide_eq_decide.mpr (rat_mul_pos_iff hlam)
      have hinf : decide ((scaleOutCh lam c).effB = .infinite) = decide (c.effB = .infinite) :=
        decide_eq_decide.mpr (bandwidth_scale_eq_inf_iff lam c.effB)
      have hnz : decide ((scaleOutCh lam c).effB ≠ .finite 0) = decide (c.effB ≠ .finite 0) :=
        decide_eq_decide.mpr (not_congr (bandwidth_scale_eq_zero_iff hlam c.effB))
      have hcl : (scaleOutCh lam c).closed = c.closed := rfl
      have hst : (scaleOutCh lam c).steppedThisTick = c.steppedThisTick := rfl
      have hdt : (scaleOutCh lam c).availDt = c.availDt := rfl
      have hnd : (scaleOutCh lam c).nodeId = c.nodeId := rfl
      rw [hcl, hst, hq, hinf, hnz, hdt, hnd, coreReach_scaleCoreGraph]
  dsimp only [scaleRunState]
  rw [h1, h2]
  congr 1
  rw [List.any_map]
  apply list_any_congr
  intro t _
  simp only [Function.comp, scaleToken, coreReach_scaleCoreGraph]
  change ((match scaleCoreNode lam (cg.nodes t.targetNode) with
      | .worldOut _ _ _ _ => true | _ => false) && _) = _
  cases cg.nodes t.targetNode <;> rfl

private theorem isDeferredExactLifToken_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (se : List Nat) (t : Token nM nCV Locus) :
    isDeferredExactLifToken (scaleCoreGraph lam cg) (scaleRunState lam r) se (scaleToken lam t) =
    isDeferredExactLifToken cg r se t := by
  unfold isDeferredExactLifToken
  have hm : ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure = (cg.nodes t.targetNode).measure :=
    scaleCoreNode_measure lam (cg.nodes t.targetNode)
  have htm : (scaleToken lam t).measureId = t.measureId := rfl
  have htt : (scaleToken lam t).targetNode = t.targetNode := rfl
  rw [htm, hm]
  by_cases hne : t.measureId ≠ (cg.nodes t.targetNode).measure
  · simp [hne]
  · simp only [hne, ↓reduceIte]
    change (match scaleCoreNode lam (cg.nodes t.targetNode) with
      | .lif _ _ _ => hasUpstreamReadyStage2 (scaleCoreGraph lam cg) (scaleRunState lam r) se t.targetNode
      | _ => false) = _
    cases cg.nodes t.targetNode with
    | router _ => rfl
    | worldOut _ _ _ _ => rfl
    | lif _ _ _ => exact hasUpstreamReadyStage2_scale lam hlam cg r se t.targetNode

private theorem isCascadeTokenDeferred_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cg : CoreGraph nM nC nCV) (cfg : RunConfig)
    (defOpt : Option (List Nat)) (r : RunState nM nC nCV Locus) (t : Token nM nCV Locus) :
    isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt (scaleRunState lam r) (scaleToken lam t) =
    isCascadeTokenDeferred cg cfg defOpt r t := by
  unfold isCascadeTokenDeferred
  cases cfg.stepMode <;> cases defOpt <;> first | rfl | exact isDeferredExactLifToken_scale lam hlam cg r _ t

private theorem hasStrictUpstreamPendingTok_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {Locus : Type}
    (lam : Rat) (r : RunState nM nC nCV Locus) (tok : Token nM nCV Locus) :
    hasStrictUpstreamPendingTok (scaleCoreGraph lam cg) (scaleRunState lam r) (scaleToken lam tok) =
      hasStrictUpstreamPendingTok cg r tok := by
  unfold hasStrictUpstreamPendingTok
  have hm : ((scaleCoreGraph lam cg).nodes (scaleToken lam tok).targetNode).measure = (cg.nodes tok.targetNode).measure :=
    scaleCoreNode_measure lam (cg.nodes tok.targetNode)
  have htm : (scaleToken lam tok).measureId = tok.measureId := rfl
  rw [htm, hm]
  by_cases hne : tok.measureId ≠ (cg.nodes tok.targetNode).measure
  · simp [hne]
  · simp only [hne, ↓reduceIte]
    change (match scaleCoreNode lam (cg.nodes tok.targetNode) with
      | .lif _ _ _ =>
        (r.pendingTokens.map (scaleToken lam)).any (fun other =>
          coreReach (scaleCoreGraph lam cg) other.targetNode tok.targetNode &&
          !(coreReach (scaleCoreGraph lam cg) tok.targetNode other.targetNode))
      | _ => false) = _
    cases cg.nodes tok.targetNode with
    | router _ => rfl
    | worldOut _ _ _ _ => rfl
    | lif _ _ _ =>
      change (r.pendingTokens.map (scaleToken lam)).any (fun other =>
          coreReach (scaleCoreGraph lam cg) other.targetNode tok.targetNode &&
          !(coreReach (scaleCoreGraph lam cg) tok.targetNode other.targetNode)) =
        r.pendingTokens.any (fun other =>
          coreReach cg other.targetNode tok.targetNode &&
          !(coreReach cg tok.targetNode other.targetNode))
      induction r.pendingTokens with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.any_cons, scaleToken]
        rw [coreReach_scaleCoreGraph, coreReach_scaleCoreGraph, ih]

private theorem bisectLifCrossing_scale (decay : DecayModel) (availDecay theta gamma a0 amt dTau lam : Rat)
    (hlam : (0 : Rat) < lam) :
    bisectLifCrossing decay availDecay (lam * theta) gamma (lam * a0) (lam * amt) dTau =
    bisectLifCrossing decay availDecay theta gamma a0 amt dTau := by
  unfold bisectLifCrossing
  have hamt : (lam * amt ≤ 0) ↔ (amt ≤ 0) := rat_mul_le_zero_iff hlam
  by_cases h0 : dTau ≤ 0 ∨ amt ≤ 0
  · have h0' : dTau ≤ 0 ∨ lam * amt ≤ 0 := h0.imp id hamt.mpr
    simp [h0, h0']
  · have h0' : ¬ (dTau ≤ 0 ∨ lam * amt ≤ 0) := fun hh => h0 (hh.imp id hamt.mp)
    simp only [h0, h0', ↓reduceIte]
    by_cases hg : gamma ≤ 0
    · simp only [hg, ↓reduceIte]
      have hnum : (lam * theta - lam * a0) * dTau = lam * ((theta - a0) * dTau) := by
        rw [← rat_mul_sub, Rat.mul_assoc]
      rw [hnum, rat_mul_div_mul_left hlam]
    · simp only [hg, ↓reduceIte]
      have hgo : ∀ (eval1 eval2 : Rat → Rat), (∀ tau, eval2 tau = lam * eval1 tau) →
          ∀ (k : Nat) (lo hi : Rat),
          bisectLifCrossing.go (lam * theta) eval2 k lo hi =
          bisectLifCrossing.go theta eval1 k lo hi := by
        intro eval1 eval2 hev k
        induction k with
        | zero => intros; rfl
        | succ k ih =>
          intro lo hi
          unfold bisectLifCrossing.go
          dsimp only
          rw [hev ((lo + hi) / 2)]
          by_cases hge : eval1 ((lo + hi) / 2) ≥ theta
          · simp only [hge, (rat_mul_ge_mul_iff_left hlam).mpr hge, ↓reduceIte]
            exact ih lo ((lo + hi) / 2)
          · have hge' : ¬ (lam * eval1 ((lo + hi) / 2) ≥ lam * theta) := fun hh => hge ((rat_mul_ge_mul_iff_left hlam).mp hh)
            simp only [hge, hge', ↓reduceIte]
            exact ih ((lo + hi) / 2) hi
      have hev : ∀ tau : Rat,
          (let dTauEff := fmin (clampNonneg tau) (clampNonneg availDecay)
           let aFactor := if dTauEff > 0 then fclamp (decay.eval gamma dTauEff).1 0 1 else 1
           let bFactor := fclamp (decay.eval gamma tau).2 0 1
           aFactor * (lam * a0) + bFactor * (lam * amt * (tau / dTau))) =
          lam * (let dTauEff := fmin (clampNonneg tau) (clampNonneg availDecay)
                 let aFactor := if dTauEff > 0 then fclamp (decay.eval gamma dTauEff).1 0 1 else 1
                 let bFactor := fclamp (decay.eval gamma tau).2 0 1
                 aFactor * a0 + bFactor * (amt * (tau / dTau))) := by
        intro tau; dsimp only
        rw [Rat.mul_add, ← Rat.mul_assoc _ lam a0, Rat.mul_comm _ lam, Rat.mul_assoc lam _ a0,
            Rat.mul_assoc lam amt (tau / dTau),
            ← Rat.mul_assoc _ lam (amt * (tau / dTau)), Rat.mul_comm _ lam,
            Rat.mul_assoc lam _ (amt * (tau / dTau))]
      rw [hgo _ _ hev 32 0 dTau]

private theorem findNextLifRemDt_scale {nM nCV : Nat} {Locus : Type}
    (lam : Rat) (v : Fin nCV) (m : Fin nM) (dt : Rat) (xs : List (Token nM nCV Locus)) :
    findNextLifRemDt v m dt (xs.map (scaleToken lam)) = findNextLifRemDt v m dt xs := by
  unfold findNextLifRemDt
  rw [List.foldl_map]
  rfl

private theorem lifNextEventOpt_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cfg : RunConfig) (r : RunState nM nC nCV Locus)
    (tickDt : Rat) (tok : Token nM nCV Locus) :
    lifNextEventOpt (scaleCoreGraph lam cg) cfg (scaleRunState lam r) tickDt (scaleToken lam tok) =
      lifNextEventOpt cg cfg r tickDt tok := by
  rcases tok with ⟨tn, mid, amt, rs, loc, lw, ic, sk, rdt, span, zh, zr⟩
  unfold lifNextEventOpt scaleToken scaleRunState
  dsimp only
  have hndEq : (scaleCoreGraph lam cg).nodes tn = scaleCoreNode lam (cg.nodes tn) := rfl
  rw [hndEq]
  cases hnd : cg.nodes tn with
  | router _ => dsimp only [scaleCoreNode]
  | worldOut _ _ _ _ => dsimp only [scaleCoreNode]
  | lif m0 theta gamma =>
    dsimp only [scaleCoreNode]
    have hth : decide (lam * theta > 0) = decide (theta > 0) :=
      decide_eq_decide.mpr (rat_mul_gt_zero_iff hlam)
    rw [hth]
    by_cases hskip : (decide (mid ≠ m0) || !decide (theta > 0)) = true
    · simp only [hskip, ↓reduceIte]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hmaxRem : ∀ (xs : List (Token nM nCV Locus)) (init : Rat),
          (xs.map (scaleToken lam)).foldl (fun acc x =>
            if decide (x.targetNode = tn ∧ x.measureId = m0) then fmax acc x.remDt else acc) init =
          xs.foldl (fun acc x =>
            if decide (x.targetNode = tn ∧ x.measureId = m0) then fmax acc x.remDt else acc) init := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, scaleToken]; exact ih _
      rw [hmaxRem r.pendingTokens rdt]
      generalize hmrDef : r.pendingTokens.foldl (fun acc x =>
        if decide (x.targetNode = tn ∧ x.measureId = m0) then fmax acc x.remDt else acc) rdt = maxRem
      have hge0 : decide (lam * r.nodeAcc tn ≥ lam * theta) = decide (r.nodeAcc tn ≥ theta) := by
        exact decide_eq_decide.mpr (rat_mul_ge_mul_iff_left hlam)
      rw [hge0]
      by_cases hready : decide (r.nodeAcc tn ≥ theta) = true
      · simp [hready]
      · simp only [hready, Bool.false_eq_true, ↓reduceIte]
        have hany : ∀ (xs : List (Token nM nCV Locus)),
            (xs.map (scaleToken lam)).any (fun x =>
              decide (x.targetNode = tn ∧ x.measureId = m0 ∧ x.remDt = maxRem) && !x.isContinuous) =
            xs.any (fun x =>
              decide (x.targetNode = tn ∧ x.measureId = m0 ∧ x.remDt = maxRem) && !x.isContinuous) := by
          intro xs; induction xs with
          | nil => rfl
          | cons x xs ih => simp only [List.map_cons, List.any_cons, scaleToken]; rw [ih]
        rw [hany r.pendingTokens]
        have hposAcc : decide (lam * r.nodeAcc tn > 0) = decide (r.nodeAcc tn > 0) :=
          decide_eq_decide.mpr (rat_mul_gt_zero_iff hlam)
        have hltAcc : decide (lam * r.nodeAcc tn < lam * theta) = decide (r.nodeAcc tn < theta) :=
          decide_eq_decide.mpr (rat_mul_lt_mul_iff_left hlam)
        generalize hstepPre : fmin (clampNonneg (clampNonneg (tickDt - clampNonneg maxRem) - r.nodeDecayedDt tn))
            (clampNonneg (tickDt - r.nodeDecayedDt tn)) = stepPre
        have haPre :
            (if (decide (gamma > 0) && decide (lam * r.nodeAcc tn > 0) &&
                 decide (lam * r.nodeAcc tn < lam * theta) && decide (stepPre > 0)) = true
             then fclamp (cfg.decayModel.eval gamma stepPre).1 0 1 * (lam * r.nodeAcc tn)
             else lam * r.nodeAcc tn) =
            lam * (if (decide (gamma > 0) && decide (r.nodeAcc tn > 0) &&
                       decide (r.nodeAcc tn < theta) && decide (stepPre > 0)) = true
                   then fclamp (cfg.decayModel.eval gamma stepPre).1 0 1 * r.nodeAcc tn
                   else r.nodeAcc tn) := by
          rw [hposAcc, hltAcc]
          split
          · rw [← Rat.mul_assoc, Rat.mul_comm _ lam, Rat.mul_assoc]
          · rfl
        by_cases hdisc : r.pendingTokens.any (fun x =>
            decide (x.targetNode = tn ∧ x.measureId = m0 ∧ x.remDt = maxRem) && !x.isContinuous) = true
        · simp only [hdisc, ↓reduceIte]
        · simp only [hdisc, Bool.false_eq_true, ↓reduceIte, findNextLifRemDt_scale]
          let width := clampNonneg (maxRem - (findNextLifRemDt tn m0 maxRem r.pendingTokens).getD 0)
          let active := fun x : Token nM nCV Locus =>
            decide (x.targetNode = tn ∧ x.measureId = m0 ∧ x.remDt = maxRem) && x.isContinuous
          let add := fun (acc : Rat) (x : Token nM nCV Locus) =>
            if active x then acc + x.amount * (width / x.effSpan) else acc
          have hsum : ∀ (xs : List (Token nM nCV Locus)) (init : Rat),
              (xs.map (scaleToken lam)).foldl add (lam * init) = lam * xs.foldl add init := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons x xs ih =>
              intro init
              simp only [List.map_cons, List.foldl_cons]
              rw [show add (lam * init) (scaleToken lam x) = lam * add init x by
                unfold add
                rw [show active (scaleToken lam x) = active x from rfl]
                split
                · rw [Rat.mul_add, show (scaleToken lam x).amount = lam * x.amount from rfl,
                      Rat.mul_assoc]; rfl
                · rfl]
              exact ih _
          have hsa := hsum r.pendingTokens 0
          rw [Rat.mul_zero] at hsa
          dsimp only [add, active, width] at hsa
          rw [haPre, hsa, decide_eq_decide.mpr (rat_mul_lt_mul_iff_left hlam),
              decide_eq_decide.mpr (rat_mul_gt_zero_iff hlam)]
          have hend (a b u w : Rat) :
              a * (lam * u) + b * (lam * w) = lam * (a * u + b * w) := by
            rw [Rat.mul_add, ← Rat.mul_assoc a lam, Rat.mul_comm a lam, Rat.mul_assoc lam,
                ← Rat.mul_assoc b lam, Rat.mul_comm b lam, Rat.mul_assoc lam]
          rw [hend, decide_eq_decide.mpr (rat_mul_ge_mul_iff_left hlam),
              bisectLifCrossing_scale _ _ _ _ _ _ _ lam hlam]

private theorem vrPromoteEarliestLifEvent_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cfg : RunConfig) (defOpt : Option (List Nat)) (tickDt : Rat)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrPromoteEarliestLifEvent (scaleCoreGraph lam cg) cfg defOpt tickDt vr2).world =
      (vrPromoteEarliestLifEvent cg cfg defOpt tickDt vr1).world ∧
    (vrPromoteEarliestLifEvent (scaleCoreGraph lam cg) cfg defOpt tickDt vr2).run =
      scaleRunState lam (vrPromoteEarliestLifEvent cg cfg defOpt tickDt vr1).run := by
  unfold vrPromoteEarliestLifEvent
  cases hmode : cfg.stepMode with
  | fixed => exact ⟨hw, hr⟩
  | exactSubstep =>
    cases hpt : vr1.run.pendingTokens with
    | nil =>
      have hpt2 : vr2.run.pendingTokens = [] := by rw [hr]; simp [scaleRunState, hpt]
      rw [hpt2]; exact ⟨hw, hr⟩
    | cons t ts =>
      have hpt2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
        rw [hr]; simp [scaleRunState, hpt]
      rw [hpt2]
      have hdef : isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt vr2.run (scaleToken lam t) =
                  isCascadeTokenDeferred cg cfg defOpt vr1.run t := by
        rw [hr]; exact isCascadeTokenDeferred_scale lam hlam cg cfg defOpt vr1.run t
      by_cases hd : isCascadeTokenDeferred cg cfg defOpt vr1.run t = true
      · have hd2 : isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt vr2.run (scaleToken lam t) = true := hdef.trans hd
        simp only [hd, hd2]; exact ⟨hw, hr⟩
      · have hd2 : ¬ (isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt vr2.run (scaleToken lam t) = true) := by
          rw [hdef]; exact hd
        simp only [hd, hd2, Bool.false_eq_true, ↓reduceIte]
        have hnd : (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode = scaleCoreNode lam (cg.nodes t.targetNode) := rfl
        rw [hnd]
        cases hnode : cg.nodes t.targetNode with
        | router _ => exact ⟨hw, hr⟩
        | worldOut _ _ _ _ => exact ⟨hw, hr⟩
        | lif m0 theta gamma =>
          dsimp only [scaleCoreNode]
          have hmeas : (scaleToken lam t).measureId = t.measureId := rfl
          rw [hmeas]
          by_cases hm : t.measureId ≠ m0
          · rw [ite_eq_left hm, ite_eq_left hm]; exact ⟨hw, hr⟩
          · rw [ite_eq_right hm, ite_eq_right hm]
            let k1 := lifEventKey cg cfg defOpt vr1.run tickDt
            let k2 := lifEventKey (scaleCoreGraph lam cg) cfg defOpt vr2.run tickDt
            have hkey (x : Token nM nCV Locus) : k2 (scaleToken lam x) = k1 x := by
              unfold k2 k1 lifEventKey
              rw [hr, isCascadeTokenDeferred_scale lam hlam cg cfg defOpt vr1.run x,
                  lifNextEventOpt_scale lam hlam cfg vr1.run tickDt x,
                  hasStrictUpstreamPendingTok_scale lam vr1.run x]
            have hkeys : (scaleToken lam t :: ts.map (scaleToken lam)).map k2 = (t :: ts).map k1 := by
              rw [← List.map_cons, List.map_map, show k2 ∘ scaleToken lam = k1 from funext hkey]
            rw [hkeys]
            cases ((t :: ts).map k1).foldl bestLifEvent none with
            | none => exact ⟨hw, hr⟩
            | some best =>
              apply vrPromoteByPred_scale lam
              · intro x
                change decide (k2 (scaleToken lam x) = some best) = decide (k1 x = some best)
                rw [hkey]
              · exact hw
              · exact hr

private theorem vrPromoteEarliestLifWindow_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cfg : RunConfig) (defOpt : Option (List Nat))
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrPromoteEarliestLifWindow (scaleCoreGraph lam cg) cfg defOpt vr2).world =
      (vrPromoteEarliestLifWindow cg cfg defOpt vr1).world ∧
    (vrPromoteEarliestLifWindow (scaleCoreGraph lam cg) cfg defOpt vr2).run =
      scaleRunState lam (vrPromoteEarliestLifWindow cg cfg defOpt vr1).run := by
  unfold vrPromoteEarliestLifWindow
  cases hmode : cfg.stepMode with
  | fixed => exact ⟨hw, hr⟩
  | exactSubstep =>
    cases hpt : vr1.run.pendingTokens with
    | nil =>
      have hpt2 : vr2.run.pendingTokens = [] := by rw [hr]; simp [scaleRunState, hpt]
      rw [hpt2]; exact ⟨hw, hr⟩
    | cons t ts =>
      have hpt2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
        rw [hr]; simp [scaleRunState, hpt]
      rw [hpt2]
      have hdef : isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt vr2.run (scaleToken lam t) =
                  isCascadeTokenDeferred cg cfg defOpt vr1.run t := by
        rw [hr]; exact isCascadeTokenDeferred_scale lam hlam cg cfg defOpt vr1.run t
      by_cases hd : isCascadeTokenDeferred cg cfg defOpt vr1.run t = true
      · have hd2 : isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt vr2.run (scaleToken lam t) = true :=
          hdef.trans hd
        simp only [hd, hd2]; exact ⟨hw, hr⟩
      · have hd2 : ¬ (isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt vr2.run (scaleToken lam t) = true) := by
          rw [hdef]; exact hd
        simp only [hd, hd2, Bool.false_eq_true, ↓reduceIte]
        have hnd : (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode = scaleCoreNode lam (cg.nodes t.targetNode) := rfl
        have hmeas : ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure = (cg.nodes t.targetNode).measure :=
          scaleCoreNode_measure lam (cg.nodes t.targetNode)
        rw [hmeas, hnd]
        cases hnode : cg.nodes t.targetNode with
        | router _ => exact ⟨hw, hr⟩
        | worldOut _ _ _ _ => exact ⟨hw, hr⟩
        | lif m0 theta gamma =>
          dsimp only [scaleCoreNode]
          have hfold_rem : ∀ (xs : List (Token nM nCV Locus)) (init : Rat),
              (xs.map (scaleToken lam)).foldl (fun acc x =>
                if decide (x.targetNode = (scaleToken lam t).targetNode ∧ x.measureId = (scaleToken lam t).measureId) then fmax acc x.remDt else acc) init =
              xs.foldl (fun acc x =>
                if decide (x.targetNode = t.targetNode ∧ x.measureId = t.measureId) then fmax acc x.remDt else acc) init := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, scaleToken]; exact ih _
          have hany_disc : ∀ (xs : List (Token nM nCV Locus)) (mr : Rat),
              (xs.map (scaleToken lam)).any (fun x =>
                decide (x.targetNode = (scaleToken lam t).targetNode ∧ x.measureId = (scaleToken lam t).measureId ∧ x.remDt = mr) && !x.isContinuous) =
              xs.any (fun x =>
                decide (x.targetNode = t.targetNode ∧ x.measureId = t.measureId ∧ x.remDt = mr) && !x.isContinuous) := by
            intro xs mr; induction xs with
            | nil => rfl
            | cons x xs ih => simp only [List.map_cons, List.any_cons]; rw [ih]; rfl
          by_cases hm : t.measureId ≠ m0
          · have hm1 : t.measureId ≠ (CoreNode.lif (nC := nC) m0 theta gamma).measure := hm
            have hm2 : (scaleToken lam t).measureId ≠ (CoreNode.lif (nC := nC) m0 theta gamma).measure := hm
            rw [ite_eq_left hm1, ite_eq_left hm2]; exact ⟨hw, hr⟩
          · have hm1 : ¬ (t.measureId ≠ (CoreNode.lif (nC := nC) m0 theta gamma).measure) := hm
            have hm2 : ¬ ((scaleToken lam t).measureId ≠ (CoreNode.lif (nC := nC) m0 theta gamma).measure) := hm
            rw [ite_eq_right hm1, ite_eq_right hm2]
            let mr1 := ts.foldl (fun acc x =>
              if decide (x.targetNode = t.targetNode ∧ x.measureId = t.measureId) then fmax acc x.remDt else acc) t.remDt
            have hmr : (ts.map (scaleToken lam)).foldl (fun acc x =>
              if decide (x.targetNode = (scaleToken lam t).targetNode ∧ x.measureId = (scaleToken lam t).measureId) then fmax acc x.remDt else acc) (scaleToken lam t).remDt = mr1 :=
              hfold_rem ts t.remDt
            have hd_eq : (scaleToken lam t :: ts.map (scaleToken lam)).any (fun x =>
                decide (x.targetNode = (scaleToken lam t).targetNode ∧ x.measureId = (scaleToken lam t).measureId ∧ x.remDt = mr1) && !x.isContinuous) =
                (t :: ts).any (fun x =>
                decide (x.targetNode = t.targetNode ∧ x.measureId = t.measureId ∧ x.remDt = mr1) && !x.isContinuous) := by
              have := hany_disc (t :: ts) mr1
              simpa [List.map_cons] using this
            apply vrPromoteByPred_scale lam
            · intro tok
              change (decide (tok.targetNode = (scaleToken lam t).targetNode ∧ tok.measureId = (scaleToken lam t).measureId ∧
                tok.remDt = (ts.map (scaleToken lam)).foldl (fun acc x =>
                  if decide (x.targetNode = (scaleToken lam t).targetNode ∧ x.measureId = (scaleToken lam t).measureId) then fmax acc x.remDt else acc) (scaleToken lam t).remDt) &&
                if ((scaleToken lam t :: ts.map (scaleToken lam)).any (fun x =>
                  decide (x.targetNode = (scaleToken lam t).targetNode ∧ x.measureId = (scaleToken lam t).measureId ∧
                    x.remDt = (ts.map (scaleToken lam)).foldl (fun acc x =>
                      if decide (x.targetNode = (scaleToken lam t).targetNode ∧ x.measureId = (scaleToken lam t).measureId) then fmax acc x.remDt else acc) (scaleToken lam t).remDt) && !x.isContinuous)) = true
                then !tok.isContinuous else true) = _
              rw [hmr, hd_eq]
              rfl
            · exact hw
            · exact hr

private theorem mixedLifEvent_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : 0 < lam) (cg : CoreGraph nM nC nCV) (cfg : RunConfig)
    (r : RunState nM nC nCV Locus) (tickDt : Rat) :
    mixedLifEvent (scaleCoreGraph lam cg) cfg (scaleRunState lam r) tickDt =
      mixedLifEvent cg cfg r tickDt := by
  unfold mixedLifEvent
  rw [show (scaleRunState lam r).pendingTokens = r.pendingTokens.map (scaleToken lam) from rfl]
  cases cfg.stepMode <;> cases r.pendingTokens with
  | nil => rfl
  | cons t ts =>
    first | rfl | simp only [List.map_cons, List.any_map, lifNextEventOpt_scale lam hlam]; rfl

private theorem alignLifInputs_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (cg : CoreGraph nM nC nCV) (mode : StepMode) (xs : List (Token nM nCV Locus)) (eventRem : Option Rat) :
    alignLifInputs (scaleCoreGraph lam cg) mode (xs.map (scaleToken lam)) eventRem =
    (alignLifInputs cg mode xs eventRem).map (scaleToken lam) := by
  have hportion (t : Token nM nCV Locus) (f r d : Rat) :
      (scaleToken lam t).portion f r d = scaleToken lam (t.portion f r d) := by
    have hmul (a : Rat) : f * (lam * a) = lam * (f * a) := by
      rw [← Rat.mul_assoc, Rat.mul_comm f lam, Rat.mul_assoc]
    simp only [Token.portion, scaleToken, List.map_map, Function.comp_def, hmul]
  have hpiece (t x : Token nM nCV Locus) (w : Rat) :
      alignLifToken (scaleToken lam t) w (scaleToken lam x) =
      (alignLifToken t w x).map (scaleToken lam) := by
    unfold alignLifToken
    simp only [show (scaleToken lam x).effSpan = x.effSpan from rfl,
      show (scaleToken lam x).remDt = x.remDt from rfl,
      show (scaleToken lam t).remDt = t.remDt from rfl, hportion]
    rw [show (scaleToken lam x).isContinuous = x.isContinuous from rfl,
        show (scaleToken lam x).targetNode = x.targetNode from rfl,
        show (scaleToken lam t).targetNode = t.targetNode from rfl,
        show (scaleToken lam x).measureId = x.measureId from rfl,
        show (scaleToken lam t).measureId = t.measureId from rfl]
    split <;> rfl
  cases mode with
  | fixed => rfl
  | exactSubstep =>
    cases xs with
    | nil => rfl
    | cons t ts =>
      simp only [List.map_cons, alignLifInputs]
      rw [show (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode =
            scaleCoreNode lam (cg.nodes t.targetNode) from rfl]
      cases cg.nodes t.targetNode with
      | router _ | worldOut _ _ _ _ => rfl
      | lif m th g =>
        dsimp only [scaleCoreNode]
        rw [show (scaleToken lam t).isContinuous = t.isContinuous from rfl,
            show (scaleToken lam t).measureId = t.measureId from rfl]
        split
        · rw [← List.map_cons, List.flatMap_map, List.map_flatMap]
          congr 1
          funext x
          rw [List.foldl_map]
          exact hpiece t x _
        · rfl

private theorem vrPromoteCascadeReady_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cfg : RunConfig) (defOpt : Option (List Nat)) (tickDt : Rat)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrPromoteCascadeReady (scaleCoreGraph lam cg) cfg defOpt tickDt vr2).world =
      (vrPromoteCascadeReady cg cfg defOpt tickDt vr1).world ∧
    (vrPromoteCascadeReady (scaleCoreGraph lam cg) cfg defOpt tickDt vr2).run =
      scaleRunState lam (vrPromoteCascadeReady cg cfg defOpt tickDt vr1).run := by
  unfold vrPromoteCascadeReady
  have hp := vrPromotePassThrough_scale lam vr1 vr2 hw hr
  have hp1 :
      (match cfg.stepMode, defOpt with
       | .exactSubstep, some stepped =>
         vrPromoteByPred (scaleCoreGraph lam cg)
           (fun tok => !isDeferredExactLifToken (scaleCoreGraph lam cg) (vrPromotePassThrough (scaleCoreGraph lam cg) vr2).run stepped tok)
           (vrPromotePassThrough (scaleCoreGraph lam cg) vr2)
       | _, _ => vrPromotePassThrough (scaleCoreGraph lam cg) vr2).world =
      (match cfg.stepMode, defOpt with
       | .exactSubstep, some stepped =>
         vrPromoteByPred cg (fun tok => !isDeferredExactLifToken cg (vrPromotePassThrough cg vr1).run stepped tok)
           (vrPromotePassThrough cg vr1)
       | _, _ => vrPromotePassThrough cg vr1).world ∧
      (match cfg.stepMode, defOpt with
       | .exactSubstep, some stepped =>
         vrPromoteByPred (scaleCoreGraph lam cg)
           (fun tok => !isDeferredExactLifToken (scaleCoreGraph lam cg) (vrPromotePassThrough (scaleCoreGraph lam cg) vr2).run stepped tok)
           (vrPromotePassThrough (scaleCoreGraph lam cg) vr2)
       | _, _ => vrPromotePassThrough (scaleCoreGraph lam cg) vr2).run =
      scaleRunState lam
        (match cfg.stepMode, defOpt with
         | .exactSubstep, some stepped =>
           vrPromoteByPred cg (fun tok => !isDeferredExactLifToken cg (vrPromotePassThrough cg vr1).run stepped tok)
             (vrPromotePassThrough cg vr1)
         | _, _ => vrPromotePassThrough cg vr1).run := by
    cases cfg.stepMode with
    | fixed => exact hp
    | exactSubstep =>
      cases defOpt with
      | none => exact hp
      | some stepped =>
        apply vrPromoteByPred_scale lam
          (fun tok => !isDeferredExactLifToken cg (vrPromotePassThrough cg vr1).run stepped tok)
          (fun tok => !isDeferredExactLifToken (scaleCoreGraph lam cg) (vrPromotePassThrough (scaleCoreGraph lam cg) vr2).run stepped tok)
          (fun tok => by rw [hp.2, isDeferredExactLifToken_scale lam hlam cg _ stepped tok])
          _ _ hp.1 hp.2
  have hp2 :
      ∀ (u1 : VerifiedRun cg W Locus) (u2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
        u2.world = u1.world → u2.run = scaleRunState lam u1.run →
        (match cfg.stepMode with
         | .exactSubstep =>
           vrPromoteByPred (scaleCoreGraph lam cg) (fun tok =>
             !isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt u2.run tok &&
             !hasStrictUpstreamPendingTok (scaleCoreGraph lam cg) u2.run tok) u2
         | .fixed => u2).world =
        (match cfg.stepMode with
         | .exactSubstep =>
           vrPromoteByPred cg (fun tok =>
             !isCascadeTokenDeferred cg cfg defOpt u1.run tok &&
             !hasStrictUpstreamPendingTok cg u1.run tok) u1
         | .fixed => u1).world ∧
        (match cfg.stepMode with
         | .exactSubstep =>
           vrPromoteByPred (scaleCoreGraph lam cg) (fun tok =>
             !isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt u2.run tok &&
             !hasStrictUpstreamPendingTok (scaleCoreGraph lam cg) u2.run tok) u2
         | .fixed => u2).run =
        scaleRunState lam
          (match cfg.stepMode with
           | .exactSubstep =>
             vrPromoteByPred cg (fun tok =>
               !isCascadeTokenDeferred cg cfg defOpt u1.run tok &&
               !hasStrictUpstreamPendingTok cg u1.run tok) u1
           | .fixed => u1).run := by
    intro u1 u2 huw hur
    cases cfg.stepMode with
    | fixed => exact ⟨huw, hur⟩
    | exactSubstep =>
      apply vrPromoteByPred_scale lam
        (fun tok => !isCascadeTokenDeferred cg cfg defOpt u1.run tok && !hasStrictUpstreamPendingTok cg u1.run tok)
        (fun tok => !isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt u2.run tok && !hasStrictUpstreamPendingTok (scaleCoreGraph lam cg) u2.run tok)
        (fun tok => by rw [hur, isCascadeTokenDeferred_scale lam hlam cg cfg defOpt u1.run tok, hasStrictUpstreamPendingTok_scale lam u1.run tok])
        u1 u2 huw hur
  have hp2' := hp2 _ _ hp1.1 hp1.2
  have hp3 := vrPromoteEarliestLifEvent_scale lam hlam cfg defOpt tickDt _ _ hp2'.1 hp2'.2
  have hp4 := vrPromoteEarliestLifWindow_scale lam hlam cfg defOpt _ _ hp3.1 hp3.2
  have halign (a : VerifiedRun cg W Locus) (b : VerifiedRun (scaleCoreGraph lam cg) W Locus)
      (he : b.run = scaleRunState lam a.run) :
      (vrAlignLifInputs cfg.stepMode b (mixedLifEvent (scaleCoreGraph lam cg) cfg b.run tickDt)).run =
        scaleRunState lam (vrAlignLifInputs cfg.stepMode a (mixedLifEvent cg cfg a.run tickDt)).run := by
    unfold vrAlignLifInputs
    dsimp only
    rw [he, mixedLifEvent_scale lam hlam]
    simp only [scaleRunState, alignLifInputs_scale]
  exact ⟨hp4.1, halign _ _ hp4.2⟩

private theorem vrCoalesceWithHead_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (lam : Rat) (hlam : (0 : Rat) < lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h1 : vr1.run.pendingTokens = t :: ts)
    (h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam)) :
    (vrCoalesceWithHead (scaleCoreGraph lam cg) vr2 (scaleToken lam t) (ts.map (scaleToken lam)) h2).world =
      (vrCoalesceWithHead cg vr1 t ts h1).world ∧
    (vrCoalesceWithHead (scaleCoreGraph lam cg) vr2 (scaleToken lam t) (ts.map (scaleToken lam)) h2).run =
      scaleRunState lam (vrCoalesceWithHead cg vr1 t ts h1).run := by
  have hcan : ∀ t2 : Token nM nCV Locus,
      canCoalesceToken (scaleCoreGraph lam cg) (scaleToken lam t) (scaleToken lam t2) =
      canCoalesceToken cg t t2 := by
    intro t2; unfold canCoalesceToken scaleCoreGraph scaleToken
    dsimp only; generalize cg.nodes t.targetNode = nd; cases nd <;> rfl
  have hsp : ∀ xs : List (Token nM nCV Locus),
      splitCoalesce (canCoalesceToken (scaleCoreGraph lam cg) (scaleToken lam t)) (xs.map (scaleToken lam)) =
      let p := splitCoalesce (canCoalesceToken cg t) xs
      (p.1.map (scaleToken lam), p.2.map (scaleToken lam)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, splitCoalesce, hcan, ih]
      cases canCoalesceToken cg t x <;> rfl
  have hfold_amt : ∀ (xs : List (Token nM nCV Locus)) (init : Rat),
      (xs.map (scaleToken lam)).foldl (fun a x => a + x.amount) (lam * init) =
      lam * xs.foldl (fun a x => a + x.amount) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, scaleToken, ← Rat.mul_add]; exact ih _
  have hfold_ref : ∀ (xs : List (Token nM nCV Locus)) (init : Rat),
      (xs.map (scaleToken lam)).foldl (fun a x => fmax a x.refScale) (lam * init) =
      lam * xs.foldl (fun a x => fmax a x.refScale) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, scaleToken, rat_fmax_mul_left hlam]
      exact ih _
  have hfold_zh : ∀ (xs : List (Token nM nCV Locus)) (init : Nat),
      (xs.map (scaleToken lam)).foldl (fun a x => max a x.zeroHops) init =
      xs.foldl (fun a x => max a x.zeroHops) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, scaleToken]; exact ih _
  have hfold_dt : ∀ (xs : List (Token nM nCV Locus)) (init : Rat),
      (xs.map (scaleToken lam)).foldl (fun a x => fmax a x.remDt) init =
      xs.foldl (fun a x => fmax a x.remDt) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, scaleToken]; exact ih _
  have hraw : ∀ x : Token nM nCV Locus,
      rawTokenLoci (scaleToken lam x) = (rawTokenLoci x).map (fun p => (p.1, lam * p.2)) := by
    intro x; unfold rawTokenLoci scaleToken; cases x.lociWeights <;> rfl
  have hflat : ∀ xs : List (Token nM nCV Locus),
      (xs.map (scaleToken lam)).flatMap rawTokenLoci =
      (xs.flatMap rawTokenLoci).map (fun p => (p.1, lam * p.2)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.map_cons, List.flatMap_cons, hraw, ih, List.map_append]
  have hcoal :
      coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam)) =
      let r := coalesceHeadTokens cg t ts
      (scaleToken lam r.1, r.2.map (scaleToken lam)) := by
    unfold coalesceHeadTokens
    rw [hsp]
    dsimp only
    cases hms : (splitCoalesce (canCoalesceToken cg t) ts).1 with
    | nil => rfl
    | cons m ms =>
      simp only [List.map_cons]
      have ha0 := hfold_amt (m :: ms) 0; rw [Rat.mul_zero] at ha0
      have href := hfold_ref (m :: ms) t.refScale
      change (List.map (scaleToken lam) (m :: ms)).foldl (fun a x => fmax a x.refScale)
        (scaleToken lam t).refScale = _ at href
      have hzh := hfold_zh (m :: ms) t.zeroHops
      have hdt := hfold_dt (m :: ms) t.remDt
      have hfl := hflat (t :: m :: ms)
      simp only [List.map_cons] at hfl ha0 href hzh hdt
      have hzh' : List.foldl (fun a x => max a x.zeroHops) (scaleToken lam t).zeroHops (scaleToken lam m :: ms.map (scaleToken lam)) =
                  List.foldl (fun a x => max a x.zeroHops) t.zeroHops (m :: ms) := hzh
      have hdt' : List.foldl (fun a x => fmax a x.remDt) (scaleToken lam t).remDt (scaleToken lam m :: ms.map (scaleToken lam)) =
                  List.foldl (fun a x => fmax a x.remDt) t.remDt (m :: ms) := hdt
      have hzr : (scaleToken lam m :: ms.map (scaleToken lam)).flatMap (·.zeroRejected) =
          (m :: ms).flatMap (·.zeroRejected) := by
        rw [← List.map_cons, List.flatMap_map]
        rfl
      have hspan : List.foldl (fun a x => fmax a x.spanDt) (scaleToken lam t).spanDt
            (scaleToken lam m :: ms.map (scaleToken lam)) =
          List.foldl (fun a x => fmax a x.spanDt) t.spanDt (m :: ms) := by
        rw [← List.map_cons, List.foldl_map]
        rfl
      rw [ha0, href, hzh', hdt', hspan, hfl, hzr]
      dsimp only [scaleToken]
      rw [maxWeightLocus_scale_invariant t.locus lam hlam]
      simp only [← Rat.mul_add]
  unfold vrCoalesceWithHead; dsimp only; rw [hw, hr, hcoal]
  exact ⟨rfl, by simp [scaleRunState, List.map_cons]⟩

private theorem vrDecaySingleLifNode_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (v : Fin nCV) (theta gamma tau tickDt : Rat) :
    (vrDecaySingleLifNode adp2 cfg vr2 v (lam * theta) gamma tau tickDt).world =
      (vrDecaySingleLifNode adp1 cfg vr1 v theta gamma tau tickDt).world ∧
    (vrDecaySingleLifNode adp2 cfg vr2 v (lam * theta) gamma tau tickDt).run =
      scaleRunState lam (vrDecaySingleLifNode adp1 cfg vr1 v theta gamma tau tickDt).run := by
  unfold vrDecaySingleLifNode
  have hdec : vr2.run.nodeDecayedDt v = vr1.run.nodeDecayedDt v := by rw [hr]; rfl
  rw [hdec]
  by_cases hle : fmin (clampNonneg tau) (clampNonneg (tickDt - vr1.run.nodeDecayedDt v)) ≤ 0
  · simp only [hle, ↓reduceIte]; exact ⟨hw, hr⟩
  · simp only [hle, ↓reduceIte]
    have hmark_w : (vrSetNodeDecayedDt vr2 (fun u => if u = v then vr2.run.nodeDecayedDt u + fmin (clampNonneg tau) (clampNonneg (tickDt - vr1.run.nodeDecayedDt v)) else vr2.run.nodeDecayedDt u)).world =
                   (vrSetNodeDecayedDt vr1 (fun u => if u = v then vr1.run.nodeDecayedDt u + fmin (clampNonneg tau) (clampNonneg (tickDt - vr1.run.nodeDecayedDt v)) else vr1.run.nodeDecayedDt u)).world := hw
    have hmark_r : (vrSetNodeDecayedDt vr2 (fun u => if u = v then vr2.run.nodeDecayedDt u + fmin (clampNonneg tau) (clampNonneg (tickDt - vr1.run.nodeDecayedDt v)) else vr2.run.nodeDecayedDt u)).run =
                   scaleRunState lam (vrSetNodeDecayedDt vr1 (fun u => if u = v then vr1.run.nodeDecayedDt u + fmin (clampNonneg tau) (clampNonneg (tickDt - vr1.run.nodeDecayedDt v)) else vr1.run.nodeDecayedDt u)).run := by
      unfold vrSetNodeDecayedDt; dsimp only; rw [hr]; rfl
    have hcond : (gamma > 0 ∧ lam * vr1.run.nodeAcc v > 0 ∧ lam * vr1.run.nodeAcc v < lam * theta) ↔
                 (gamma > 0 ∧ vr1.run.nodeAcc v > 0 ∧ vr1.run.nodeAcc v < theta) := by
      rw [rat_mul_gt_zero_iff hlam, rat_mul_lt_mul_iff_left hlam]
    have hacc2 : (vrSetNodeDecayedDt vr2 (fun u => if u = v then vr2.run.nodeDecayedDt u + fmin (clampNonneg tau) (clampNonneg (tickDt - vr1.run.nodeDecayedDt v)) else vr2.run.nodeDecayedDt u)).run.nodeAcc v =
                 lam * vr1.run.nodeAcc v := by rw [hmark_r]; rfl
    have hacc1 : (vrSetNodeDecayedDt vr1 (fun u => if u = v then vr1.run.nodeDecayedDt u + fmin (clampNonneg tau) (clampNonneg (tickDt - vr1.run.nodeDecayedDt v)) else vr1.run.nodeDecayedDt u)).run.nodeAcc v =
                 vr1.run.nodeAcc v := rfl
    rw [hacc2, hacc1]
    by_cases hc : gamma > 0 ∧ vr1.run.nodeAcc v > 0 ∧ vr1.run.nodeAcc v < theta
    · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
      have hraw : (1 - fclamp (cfg.decayModel.eval gamma (fmin (clampNonneg tau) (clampNonneg (tickDt - vr1.run.nodeDecayedDt v)))).1 0 1) * (lam * vr1.run.nodeAcc v) =
                  lam * ((1 - fclamp (cfg.decayModel.eval gamma (fmin (clampNonneg tau) (clampNonneg (tickDt - vr1.run.nodeDecayedDt v)))).1 0 1) * vr1.run.nodeAcc v) := by
        rw [← Rat.mul_assoc, Rat.mul_comm (1 - _) lam, Rat.mul_assoc]
      rw [hraw]
      exact vrLeakNode_scale adp1 adp2 lam hlam hdim _ _ hmark_w hmark_r v _ _ true
    · have hc' : ¬ (gamma > 0 ∧ lam * vr1.run.nodeAcc v > 0 ∧ lam * vr1.run.nodeAcc v < lam * theta) :=
        fun hh => hc (hcond.mp hh)
      simp only [hc, hc', ↓reduceIte]
      exact ⟨hmark_w, hmark_r⟩

private theorem vrSplitHeadToken_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (amt1Raw tau0 remDt2 : Rat)
    (htok1 : ∃ t ts, vr1.run.pendingTokens = t :: ts)
    (htok2 : ∃ t ts, vr2.run.pendingTokens = t :: ts) :
    (vrSplitHeadToken vr2 (lam * amt1Raw) tau0 remDt2 htok2).world =
      (vrSplitHeadToken vr1 amt1Raw tau0 remDt2 htok1).world ∧
    (vrSplitHeadToken vr2 (lam * amt1Raw) tau0 remDt2 htok2).run =
      scaleRunState lam (vrSplitHeadToken vr1 amt1Raw tau0 remDt2 htok1).run := by
  have hproj : ∀ {cg0 : CoreGraph nM nC nCV} (vr0 : VerifiedRun cg0 W Locus) (a1Raw : Rat)
      (htok : ∃ t ts, vr0.run.pendingTokens = t :: ts)
      (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) (heq : vr0.run.pendingTokens = t :: ts),
      let a1 := fclamp a1Raw 0 t.amount
      let a2 := t.amount - a1
      let frac1 := if t.amount > 0 then a1 / t.amount else 0
      let frac2 := if t.amount > 0 then a2 / t.amount else 0
      let t1 : Token nM nCV Locus := { t with amount := a1, refScale := frac1 * t.refScale, lociWeights := t.lociWeights.map (fun p => (p.1, frac1 * p.2)), remDt := tau0, spanDt := if t.isContinuous then tau0 else 0 }
      let t2 : Token nM nCV Locus := { t with amount := a2, refScale := frac2 * t.refScale, lociWeights := t.lociWeights.map (fun p => (p.1, frac2 * p.2)), remDt := remDt2, spanDt := t.tailSpan remDt2 }
      (vrSplitHeadToken vr0 a1Raw tau0 remDt2 htok).world = vr0.world ∧
      (vrSplitHeadToken vr0 a1Raw tau0 remDt2 htok).run =
        { vr0.run with pendingTokens := if a2 = 0 then t1 :: ts else t1 :: t2 :: ts } := by
    intro cg0 vr0 a1Raw htok t ts heq
    rcases vr0 with ⟨w0, r0, inv0⟩
    cases r0; dsimp only at heq htok ⊢; subst heq
    unfold vrSplitHeadToken splitHeadTokenFirst splitHeadTokenTail
    by_cases hz : t.amount - fclamp a1Raw 0 t.amount = 0 <;> simp [hz]
  rcases htok1 with ⟨t, ts, h1⟩
  have h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
    rw [hr]; simp [scaleRunState, h1]
  have hp1 := hproj vr1 amt1Raw ⟨t, ts, h1⟩ t ts h1
  have hp2 := hproj vr2 (lam * amt1Raw) htok2 (scaleToken lam t) (ts.map (scaleToken lam)) h2
  rw [hp1.1, hp1.2, hp2.1, hp2.2]
  dsimp only
  rw [hw, hr]; dsimp only [scaleRunState, scaleToken]
  simp only [rat_fclamp_zero_mul_left hlam, ← rat_mul_sub]
  have hpos : (lam * t.amount > 0) ↔ (t.amount > 0) := rat_mul_pos_iff hlam
  have hf1 : (if lam * t.amount > 0 then (lam * fclamp amt1Raw 0 t.amount) / (lam * t.amount) else 0) =
             (if t.amount > 0 then fclamp amt1Raw 0 t.amount / t.amount else 0) := by
    by_cases h : t.amount > 0
    · simp [h, hpos.mpr h, rat_mul_div_mul_left hlam]
    · have h' : ¬ (lam * t.amount > 0) := fun hp => h (hpos.mp hp)
      simp [h, h']
  have hf2 : (if lam * t.amount > 0 then (lam * (t.amount - fclamp amt1Raw 0 t.amount)) / (lam * t.amount) else 0) =
             (if t.amount > 0 then (t.amount - fclamp amt1Raw 0 t.amount) / t.amount else 0) := by
    by_cases h : t.amount > 0
    · simp [h, hpos.mpr h, rat_mul_div_mul_left hlam]
    · have h' : ¬ (lam * t.amount > 0) := fun hp => h (hpos.mp hp)
      simp [h, h']
  simp only [hf1, hf2, rat_mul_eq_zero_iff hlam]
  refine ⟨trivial, ?_⟩
  have hsc_comm : ∀ (f : Rat),
      f * (lam * t.refScale) = lam * (f * t.refScale) ∧
      (t.lociWeights.map (fun p => (p.1, lam * p.2))).map (fun p => (p.1, f * p.2)) =
      (t.lociWeights.map (fun p => (p.1, f * p.2))).map (fun p => (p.1, lam * p.2)) := fun f => by
    refine ⟨by rw [← Rat.mul_assoc, Rat.mul_comm f lam, Rat.mul_assoc], ?_⟩
    rw [List.map_map, List.map_map]; apply List.map_congr_left; intro p _
    dsimp only [Function.comp]; rw [← Rat.mul_assoc, Rat.mul_comm f lam, Rat.mul_assoc]
  by_cases hz : t.amount - fclamp amt1Raw 0 t.amount = 0
  · simp only [hz, ↓reduceIte, List.map_cons, scaleToken,
               (hsc_comm _).1, (hsc_comm _).2] <;> rfl
  · simp only [hz, ↓reduceIte, List.map_cons, scaleToken,
               (hsc_comm _).1, (hsc_comm _).2] <;> rfl

private theorem vrFireWhileReady_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (v : Fin nCV) (theta remDt : Rat) (fuel : Nat) :
    ∀ (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
      vr2.world = vr1.world → vr2.run = scaleRunState lam vr1.run →
      let r1 := vrFireWhileReady adp1 v theta remDt vr1 fuel
      let r2 := vrFireWhileReady adp2 v (lam * theta) remDt vr2 fuel
      r2.1.world = r1.1.world ∧ r2.1.run = scaleRunState lam r1.1.run ∧ r2.2 = r1.2 := by
  induction fuel with
  | zero => intro vr1 vr2 hw hr; exact ⟨hw, hr, rfl⟩
  | succ fuel' ih =>
    intro vr1 vr2 hw hr
    dsimp only
    unfold vrFireWhileReady
    have hcond : (lam * theta > 0 ∧ vr2.run.nodeAcc v ≥ lam * theta) ↔
                 (theta > 0 ∧ vr1.run.nodeAcc v ≥ theta) := by
      rw [hr]; dsimp only [scaleRunState]
      rw [rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]
    by_cases hc : theta > 0 ∧ vr1.run.nodeAcc v ≥ theta
    · have hc2 : lam * theta > 0 ∧ vr2.run.nodeAcc v ≥ lam * theta := hcond.mpr hc
      rw [dite_eq_left hc, dite_eq_left hc2]
      have hloc : vr2.run.nodeLocus v = vr1.run.nodeLocus v := by rw [hr]; rfl
      have hinit : vr2.run.initLocus = vr1.run.initLocus := by rw [hr]; rfl
      have hf := vrFireFromNode_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr v theta remDt
                   ((vr1.run.nodeLocus v).getD vr1.run.initLocus) (coreOutEdges cg v)
                   ⟨Rat.le_of_lt hc.1, hc.2⟩ ⟨Rat.le_of_lt hc2.1, hc2.2⟩
      have hstep_eq :
          vrFireFromNode adp2 vr2 v (lam * theta) remDt ((vr2.run.nodeLocus v).getD vr2.run.initLocus)
            (coreOutEdges (scaleCoreGraph lam cg) v) ⟨Rat.le_of_lt hc2.1, hc2.2⟩ =
          vrFireFromNode adp2 vr2 v (lam * theta) remDt ((vr1.run.nodeLocus v).getD vr1.run.initLocus)
            ((coreOutEdges cg v).map (scaleCoreEdge lam)) ⟨Rat.le_of_lt hc2.1, hc2.2⟩ := by
        rw [hloc, hinit, coreOutEdges_scale]
      dsimp only
      rw [hstep_eq]
      exact ih _ _ hf.1 hf.2
    · have hc2 : ¬ (lam * theta > 0 ∧ vr2.run.nodeAcc v ≥ lam * theta) := fun hh => hc (hcond.mp hh)
      rw [dite_eq_right hc, dite_eq_right hc2]
      exact ⟨hw, hr, rfl⟩

/-! ## 6. Full `vrResolveCascade` & 4-Stage Pipeline Homogeneity -/

private theorem decide_rat_mul_gt_zero {lam a : Rat} (hlam : (0 : Rat) < lam) :
    decide (lam * a > 0) = decide (a > 0) :=
  decide_eq_decide.mpr (rat_mul_gt_zero_iff hlam)

private theorem decide_rat_mul_ge_mul {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    decide (lam * a ≥ lam * b) = decide (a ≥ b) :=
  decide_eq_decide.mpr (rat_mul_ge_mul_iff_left hlam)

private theorem decide_rat_mul_lt_mul {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    decide (lam * a < lam * b) = decide (a < b) :=
  decide_eq_decide.mpr (rat_mul_lt_mul_iff_left hlam)

private theorem foldl_worldList_scale {W α β : Type} (sc : α → β)
    (f1 : W × List α → α → W × List α)
    (f2 : W × List β → β → W × List β)
    (hstep : ∀ (w : W) (acc : List α) (x : α),
      let r := f1 (w, acc) x
      f2 (w, acc.map sc) (sc x) = (r.1, r.2.map sc)) :
    ∀ (xs : List α) (w : W) (acc : List α),
      let r := xs.foldl f1 (w, acc)
      (xs.map sc).foldl f2 (w, acc.map sc) = (r.1, r.2.map sc) := by
  intro xs; induction xs with
  | nil => intros; rfl
  | cons x rest ih =>
    intro w acc; simp only [List.map_cons, List.foldl_cons]
    rw [hstep w acc x]; exact ih _ _

private theorem foldl_worldListNat_scale {W α α' β β' : Type} (scIn : α → α') (scOut : β → β')
    (f1 : W × List β × Nat → α → W × List β × Nat)
    (f2 : W × List β' × Nat → α' → W × List β' × Nat)
    (hstep : ∀ (w : W) (acc : List β) (n : Nat) (x : α),
      let r := f1 (w, acc, n) x
      f2 (w, acc.map scOut, n) (scIn x) = (r.1, r.2.1.map scOut, r.2.2)) :
    ∀ (xs : List α) (w : W) (acc : List β) (n : Nat),
      let r := xs.foldl f1 (w, acc, n)
      (xs.map scIn).foldl f2 (w, acc.map scOut, n) = (r.1, r.2.1.map scOut, r.2.2) := by
  intro xs; induction xs with
  | nil => intros; rfl
  | cons x rest ih =>
    intro w acc n; simp only [List.map_cons, List.foldl_cons]
    rw [hstep w acc n x]; exact ih _ _ _

private theorem vrDropHeadUnhandled_congr {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    {t1 t2 : Token nM nCV Locus} {ts1 ts2 : List (Token nM nCV Locus)}
    (ht : t1 = t2) (hts : ts1 = ts2)
    (h1 : vr.run.pendingTokens = t1 :: ts1) (h2 : vr.run.pendingTokens = t2 :: ts2)
    (dt1 dt2 : Rat) (hdt : dt1 = dt2)
    (pk1 pk2 : Option UnhandledKey) (hpk : pk1 = pk2) :
    vrDropHeadUnhandled adp vr t1 ts1 h1 dt1 pk1 = vrDropHeadUnhandled adp vr t2 ts2 h2 dt2 pk2 := by
  subst ht; subst hts; subst hdt; subst hpk; rfl

private theorem vrAccumulateLifWindow_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp1 adp2 : Adapter nM nC W Locus)
    (dm : DecayModel) (head : Token nM nCV Locus)
    (lam : Rat) (hlam : 0 < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (gm : Rat) (ht1 ht2) :
    (vrAccumulateLifWindow adp2 dm (scaleToken lam head) vr2 gm ht2).world =
      (vrAccumulateLifWindow adp1 dm head vr1 gm ht1).world ∧
    (vrAccumulateLifWindow adp2 dm (scaleToken lam head) vr2 gm ht2).run =
      scaleRunState lam (vrAccumulateLifWindow adp1 dm head vr1 gm ht1).run := by
  let a1 := vrAccumulateHeadToNode adp1 dm vr1 gm ht1
  let a2 := vrAccumulateHeadToNode adp2 dm vr2 gm ht2
  let b1 := vrPromoteByPred cg head.complementaryWindow a1
  let b2 := vrPromoteByPred (scaleCoreGraph lam cg) (scaleToken lam head).complementaryWindow a2
  have ha := vrAccumulateHeadToNode_scale adp1 adp2 dm lam hlam hdim vr1 vr2 hw hr gm ht1 ht2
  have hb := vrPromoteByPred_scale lam head.complementaryWindow (scaleToken lam head).complementaryWindow
    (fun _ => rfl) a1 a2 ha.1 ha.2
  have hp : b2.run.pendingTokens = b1.run.pendingTokens.map (scaleToken lam) := by
    unfold b2; rw [hb.2]; rfl
  unfold vrAccumulateLifWindow
  dsimp only
  split
  · rename_i h2
    split
    · exact ha
    · rename_i t ts h1; rw [h1] at hp; rw [hp] at h2; cases h2
  · rename_i t2 ts2 h2
    split <;> rename_i hv <;> split
    all_goals
      first
      | rename_i t ts h1
        have he : scaleToken lam t :: ts.map (scaleToken lam) = t2 :: ts2 := by
          rw [← List.map_cons, ← h1, ← hp]; exact h2
        injection he with ht hts
        subst t2 ts2
        have hc := vrCoalesceWithHead_scale lam hlam b1 b2 hb.1 hb.2 t ts h1 h2
        have hm : ((scaleToken lam head).complementaryWindow (scaleToken lam t) = true ∧
            (scaleToken lam t).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure) ↔
            (head.complementaryWindow t = true ∧ t.measureId = (cg.nodes t.targetNode).measure) := by
          change (head.complementaryWindow t = true ∧ t.measureId = (scaleCoreNode lam (cg.nodes t.targetNode)).measure) ↔ _
          rw [scaleCoreNode_measure]
        first
        | rw [dite_eq_left (hm.mp hv)]
          exact vrAccumulateHeadToNode_scale adp1 adp2 dm lam hlam hdim _ _ hc.1 hc.2 gm _ _
        | rw [dite_eq_right (mt hm.mpr hv)]
          exact ha
      | rename_i h1; rw [h1] at hp; rw [hp] at h2; cases h2

private theorem vrResolveLifExactStep_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (vrC1 : VerifiedRun cg W Locus) (vrC2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vrC2.world = vrC1.world) (hr : vrC2.run = scaleRunState lam vrC1.run)
    (v : Fin nCV) (theta gamma tickDt : Rat)
    (tC1 : Token nM nCV Locus) (tsC1 : List (Token nM nCV Locus))
    (tC2 : Token nM nCV Locus) (tsC2 : List (Token nM nCV Locus))
    (htC : tC2 = scaleToken lam tC1) (htsC : tsC2 = tsC1.map (scaleToken lam))
    (hC1 : vrC1.run.pendingTokens = tC1 :: tsC1) (hC2 : vrC2.run.pendingTokens = tC2 :: tsC2)
    (hmC1 : tC1.measureId = (cg.nodes tC1.targetNode).measure)
    (hmC2 : tC2.measureId = ((scaleCoreGraph lam cg).nodes tC2.targetNode).measure)
    (fuel' : Nat) :
    let r1 := vrResolveLifExactStep adp1 cfg vrC1 v theta gamma tickDt tC1 tsC1 hC1 hmC1 fuel'
    let r2 := vrResolveLifExactStep adp2 cfg vrC2 v (lam * theta) gamma tickDt tC2 tsC2 hC2 hmC2 fuel'
    r2.1.world = r1.1.world ∧ r2.1.run = scaleRunState lam r1.1.run ∧ r2.2 = r1.2 := by
  subst htC; subst htsC
  unfold vrResolveLifExactStep
  dsimp only
  have ha0 : vrC2.run.nodeAcc v = lam * vrC1.run.nodeAcc v := by rw [hr]; rfl
  have hdec0 : vrC2.run.nodeDecayedDt v = vrC1.run.nodeDecayedDt v := by rw [hr]; rfl
  have hrem : (scaleToken lam tC1).remDt = tC1.remDt := rfl
  have hspan : (scaleToken lam tC1).effSpan = tC1.effSpan := rfl
  simp only [ha0, hdec0, hrem, hspan, decide_rat_mul_gt_zero hlam, decide_rat_mul_ge_mul hlam]
  by_cases hfire0 : (decide (theta > 0) && decide (vrC1.run.nodeAcc v ≥ theta)) = true
  · rw [ite_eq_left hfire0, ite_eq_left hfire0]
    have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim v theta tC1.remDt fuel' vrC1 vrC2 hw hr
    exact ⟨hfw.1, hfw.2.1, congrArg (min · fuel') hfw.2.2⟩
  · rw [ite_eq_right hfire0, ite_eq_right hfire0]
    let preDecay := clampNonneg (clampNonneg (tickDt - clampNonneg tC1.remDt) - vrC1.run.nodeDecayedDt v)
    let vrPre1 := vrDecaySingleLifNode adp1 cfg vrC1 v theta gamma preDecay tickDt
    let vrPre2 := vrDecaySingleLifNode adp2 cfg vrC2 v (lam * theta) gamma preDecay tickDt
    have hpre := vrDecaySingleLifNode_scale adp1 adp2 cfg lam hlam hdim vrC1 vrC2 hw hr v theta gamma preDecay tickDt
    have haPre : vrPre2.run.nodeAcc v = lam * vrPre1.run.nodeAcc v := by
      dsimp only [vrPre2, vrPre1]; rw [hpre.2]; rfl
    have hdecPre : vrPre2.run.nodeDecayedDt v = vrPre1.run.nodeDecayedDt v := by
      dsimp only [vrPre2, vrPre1]; rw [hpre.2]; rfl
    have hcont_eq :
        ((scaleToken lam tC1).isContinuous && decide (theta > 0) && decide (vrPre2.run.nodeAcc v < lam * theta) &&
         decide (tC1.remDt > 0) && decide ((scaleToken lam tC1).amount > 0)) =
        (tC1.isContinuous && decide (theta > 0) && decide (vrPre1.run.nodeAcc v < theta) &&
         decide (tC1.remDt > 0) && decide (tC1.amount > 0)) := by
      congr 1
      · congr 1
        · congr 1
          · rw [haPre]; exact decide_rat_mul_lt_mul hlam
      · exact decide_rat_mul_gt_zero hlam
    by_cases hcontB : (tC1.isContinuous && decide (theta > 0) && decide (vrPre1.run.nodeAcc v < theta) &&
           decide (tC1.remDt > 0) && decide (tC1.amount > 0)) = true
    · have hcontB2 : ((scaleToken lam tC1).isContinuous && decide (theta > 0) && decide (vrPre2.run.nodeAcc v < lam * theta) &&
           decide (tC1.remDt > 0) && decide ((scaleToken lam tC1).amount > 0)) = true :=
        hcont_eq.trans hcontB
      rw [ite_eq_left hcontB, ite_eq_left hcontB2]
      let availDecay := clampNonneg (tickDt - vrPre1.run.nodeDecayedDt v)
      let nextRemOpt := findNextLifRemDt v tC1.measureId tC1.remDt (tC1 :: tsC1)
      let nextRemOpt2 := findNextLifRemDt v (scaleToken lam tC1).measureId tC1.remDt
        (scaleToken lam tC1 :: tsC1.map (scaleToken lam))
      have hnextOpt : nextRemOpt2 = nextRemOpt :=
        findNextLifRemDt_scale lam v tC1.measureId tC1.remDt (tC1 :: tsC1)
      let rNext : Rat := nextRemOpt.getD 0
      let rNext2 : Rat := nextRemOpt2.getD 0
      have hrNext : rNext2 = rNext := congrArg (Option.getD · 0) hnextOpt
      have hisSome : nextRemOpt2.isSome = nextRemOpt.isSome := congrArg Option.isSome hnextOpt
      let winDt : Rat := clampNonneg (tC1.remDt - rNext)
      let winDt2 : Rat := clampNonneg (tC1.remDt - rNext2)
      have hwinDt : winDt2 = winDt := by dsimp only [winDt2, winDt]; rw [hrNext]
      let winAmt1 : Rat := if nextRemOpt.isSome then tC1.amount * (winDt / tC1.effSpan) else tC1.amount
      let winAmt2 : Rat := if nextRemOpt2.isSome then (scaleToken lam tC1).amount * (winDt2 / tC1.effSpan) else (scaleToken lam tC1).amount
      have hwinAmt : winAmt2 = lam * winAmt1 := by
        dsimp only [winAmt2, winAmt1, scaleToken]
        rw [hisSome, hwinDt]
        cases nextRemOpt.isSome with
        | false => rfl
        | true => simp only [↓reduceIte, Rat.mul_assoc]
      let effWinDecay := fmin winDt availDecay
      let aWin := if decide (effWinDecay > 0) && decide (gamma > 0)
                  then fclamp (cfg.decayModel.eval gamma effWinDecay).1 0 1 else 1
      let bWin := if decide (gamma > 0)
                  then fclamp (cfg.decayModel.eval gamma winDt).2 0 1 else 1
      have haEnd :
          (if (decide (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v)) > 0) && decide (gamma > 0)) = true
           then fclamp (cfg.decayModel.eval gamma (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v)))).1 0 1 else 1) * vrPre2.run.nodeAcc v +
          (if decide (gamma > 0) = true then fclamp (cfg.decayModel.eval gamma winDt2).2 0 1 else 1) * winAmt2 =
          lam * (aWin * vrPre1.run.nodeAcc v + bWin * winAmt1) := by
        rw [hwinDt, haPre, hdecPre, hwinAmt]
        dsimp only [aWin, bWin, effWinDecay, availDecay]
        rw [Rat.mul_add, ← Rat.mul_assoc _ lam, Rat.mul_comm _ lam, Rat.mul_assoc lam,
            ← Rat.mul_assoc _ lam, Rat.mul_comm _ lam, Rat.mul_assoc lam]
      have hpre1 : vrPre1.run.pendingTokens = tC1 :: tsC1 :=
        (vrDecaySingleLifNode_pendingTokens adp1 cfg vrC1 v theta gamma preDecay tickDt).trans hC1
      have hpre2 : vrPre2.run.pendingTokens = scaleToken lam tC1 :: tsC1.map (scaleToken lam) :=
        (vrDecaySingleLifNode_pendingTokens adp2 cfg vrC2 v (lam * theta) gamma preDecay tickDt).trans hC2
      by_cases hcross : aWin * vrPre1.run.nodeAcc v + bWin * winAmt1 ≥ theta
      · have hcross2 :
            (if (decide (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v)) > 0) && decide (gamma > 0)) = true
             then fclamp (cfg.decayModel.eval gamma (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v)))).1 0 1 else 1) * vrPre2.run.nodeAcc v +
            (if decide (gamma > 0) = true then fclamp (cfg.decayModel.eval gamma winDt2).2 0 1 else 1) * winAmt2 ≥ lam * theta := by
          rw [haEnd]; exact (rat_mul_ge_mul_iff_left hlam).mpr hcross
        rw [ite_eq_left hcross, ite_eq_left hcross2]
        have htau : bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2 =
                    bisectLifCrossing cfg.decayModel effWinDecay theta gamma (vrPre1.run.nodeAcc v) winAmt1 winDt := by
          rw [hwinDt, hdecPre, haPre, hwinAmt]; exact bisectLifCrossing_scale cfg.decayModel effWinDecay theta gamma _ winAmt1 winDt lam hlam
        let tau0 := bisectLifCrossing cfg.decayModel effWinDecay theta gamma (vrPre1.run.nodeAcc v) winAmt1 winDt
        let remAfter := clampNonneg (tC1.remDt - tau0)
        have hsp_eq : vrSplitHeadToken vrPre2
            ((scaleToken lam tC1).amount * (bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2 / tC1.effSpan))
            (bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2)
            (clampNonneg (tC1.remDt - bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2))
            ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩ =
            vrSplitHeadToken vrPre2 (lam * (tC1.amount * (tau0 / tC1.effSpan))) tau0 remAfter
              ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩ := by
          rw [htau]; dsimp only [scaleToken, tau0, remAfter]; rw [Rat.mul_assoc]
        have hsp := vrSplitHeadToken_scale lam hlam vrPre1 vrPre2 hpre.1 hpre.2
          (tC1.amount * (tau0 / tC1.effSpan)) tau0 remAfter ⟨tC1, tsC1, hpre1⟩ ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩
        have hdec2 := vrDecaySingleLifNode_scale adp1 adp2 cfg lam hlam hdim _ _ hsp.1 hsp.2 v theta gamma tau0 tickDt
        let vrSp1 := vrSplitHeadToken vrPre1 (tC1.amount * (tau0 / tC1.effSpan)) tau0 remAfter ⟨tC1, tsC1, hpre1⟩
        let vrDec1 := vrDecaySingleLifNode adp1 cfg vrSp1 v theta gamma tau0 tickDt
        let vrSp2 := vrSplitHeadToken vrPre2
          ((scaleToken lam tC1).amount * (bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2 / tC1.effSpan))
          (bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2)
          (clampNonneg (tC1.remDt - bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2))
          ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩
        let vrDec2 := vrDecaySingleLifNode adp2 cfg vrSp2 v (lam * theta) gamma
          (bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2) tickDt
        have hdec_rw : vrDec2 = vrDecaySingleLifNode adp2 cfg
              (vrSplitHeadToken vrPre2 (lam * (tC1.amount * (tau0 / tC1.effSpan))) tau0 remAfter ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩)
              v (lam * theta) gamma tau0 tickDt := by
          dsimp only [vrDec2, vrSp2]; rw [hsp_eq, htau]
        have hacc := vrAccumulateHeadToNode_scale adp1 adp2 cfg.decayModel lam hlam hdim vrDec1 vrDec2
          (by rw [hdec_rw]; exact hdec2.1) (by rw [hdec_rw]; exact hdec2.2) gamma
          ⟨_, _, (vrDecaySingleLifNode_pendingTokens adp1 cfg vrSp1 v theta gamma tau0 tickDt).trans
            (vrSplitHeadToken_pendingTokens vrPre1 _ _ _ tC1 tsC1 hpre1), hmC1⟩
          ⟨_, _, (vrDecaySingleLifNode_pendingTokens adp2 cfg vrSp2 v (lam * theta) gamma _ tickDt).trans
            (vrSplitHeadToken_pendingTokens vrPre2 _ _ _ (scaleToken lam tC1) (tsC1.map (scaleToken lam)) hpre2), hmC2⟩
        let vrA1 := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec1 gamma
          ⟨_, _, (vrDecaySingleLifNode_pendingTokens adp1 cfg vrSp1 v theta gamma tau0 tickDt).trans
            (vrSplitHeadToken_pendingTokens vrPre1 _ _ _ tC1 tsC1 hpre1), hmC1⟩
        let vrA2 := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec2 gamma
          ⟨_, _, (vrDecaySingleLifNode_pendingTokens adp2 cfg vrSp2 v (lam * theta) gamma _ tickDt).trans
            (vrSplitHeadToken_pendingTokens vrPre2 _ _ _ (scaleToken lam tC1) (tsC1.map (scaleToken lam)) hpre2), hmC2⟩
        have hrem_eq : clampNonneg (tC1.remDt - bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2) =
                       remAfter := by rw [htau]
        have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim v theta remAfter fuel' vrA1 vrA2 hacc.1 hacc.2
        have hfw_eq : vrFireWhileReady adp2 v (lam * theta)
            (clampNonneg (tC1.remDt - bisectLifCrossing cfg.decayModel (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v))) (lam * theta) gamma (vrPre2.run.nodeAcc v) winAmt2 winDt2))
            vrA2 fuel' = vrFireWhileReady adp2 v (lam * theta) remAfter vrA2 fuel' := by
          rw [hrem_eq]
        exact ⟨(congrArg (fun p => p.1.world) hfw_eq).trans hfw.1,
               (congrArg (fun p => p.1.run) hfw_eq).trans hfw.2.1,
               congrArg (min · fuel') ((congrArg Prod.snd hfw_eq).trans hfw.2.2)⟩
      · have hcross2 : ¬ (
            (if (decide (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v)) > 0) && decide (gamma > 0)) = true
             then fclamp (cfg.decayModel.eval gamma (fmin winDt2 (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v)))).1 0 1 else 1) * vrPre2.run.nodeAcc v +
            (if decide (gamma > 0) = true then fclamp (cfg.decayModel.eval gamma winDt2).2 0 1 else 1) * winAmt2 ≥ lam * theta) := by
          rw [haEnd]; exact fun hh => hcross ((rat_mul_ge_mul_iff_left hlam).mp hh)
        rw [ite_eq_right hcross, ite_eq_right hcross2]
        by_cases hsome : nextRemOpt.isSome = true
        · have hsome2 : nextRemOpt2.isSome = true := hisSome.trans hsome
          rw [ite_eq_left hsome, ite_eq_left hsome2]
          have hsp_eq : vrSplitHeadToken vrPre2 winAmt2 winDt2 rNext2 ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩ =
              vrSplitHeadToken vrPre2 (lam * winAmt1) winDt rNext ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩ := by
            rw [hwinAmt, hwinDt, hrNext]
          have hsp := vrSplitHeadToken_scale lam hlam vrPre1 vrPre2 hpre.1 hpre.2
            winAmt1 winDt rNext ⟨tC1, tsC1, hpre1⟩ ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩
          have hdec2 := vrDecaySingleLifNode_scale adp1 adp2 cfg lam hlam hdim _ _ hsp.1 hsp.2 v theta gamma winDt tickDt
          let vrSp1 := vrSplitHeadToken vrPre1 winAmt1 winDt rNext ⟨tC1, tsC1, hpre1⟩
          let vrDec1 := vrDecaySingleLifNode adp1 cfg vrSp1 v theta gamma winDt tickDt
          let vrSp2 := vrSplitHeadToken vrPre2 winAmt2 winDt2 rNext2 ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩
          let vrDec2 := vrDecaySingleLifNode adp2 cfg vrSp2 v (lam * theta) gamma winDt2 tickDt
          have hdec_rw : vrDec2 = vrDecaySingleLifNode adp2 cfg
                (vrSplitHeadToken vrPre2 (lam * winAmt1) winDt rNext ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), hpre2⟩)
                v (lam * theta) gamma winDt tickDt := by
            dsimp only [vrDec2, vrSp2]; rw [hsp_eq, hwinDt]
          have hacc := vrAccumulateLifWindow_scale adp1 adp2 cfg.decayModel tC1 lam hlam hdim vrDec1 vrDec2
            (by rw [hdec_rw]; exact hdec2.1) (by rw [hdec_rw]; exact hdec2.2) gamma
            ⟨_, _, (vrDecaySingleLifNode_pendingTokens adp1 cfg vrSp1 v theta gamma winDt tickDt).trans
              (vrSplitHeadToken_pendingTokens vrPre1 _ _ _ tC1 tsC1 hpre1), hmC1⟩
            ⟨_, _, (vrDecaySingleLifNode_pendingTokens adp2 cfg vrSp2 v (lam * theta) gamma winDt2 tickDt).trans
              (vrSplitHeadToken_pendingTokens vrPre2 _ _ _ (scaleToken lam tC1) (tsC1.map (scaleToken lam)) hpre2), hmC2⟩
          let vrA1 := vrAccumulateLifWindow adp1 cfg.decayModel tC1 vrDec1 gamma
            ⟨_, _, (vrDecaySingleLifNode_pendingTokens adp1 cfg vrSp1 v theta gamma winDt tickDt).trans
              (vrSplitHeadToken_pendingTokens vrPre1 _ _ _ tC1 tsC1 hpre1), hmC1⟩
          let vrA2 := vrAccumulateLifWindow adp2 cfg.decayModel (scaleToken lam tC1) vrDec2 gamma
            ⟨_, _, (vrDecaySingleLifNode_pendingTokens adp2 cfg vrSp2 v (lam * theta) gamma winDt2 tickDt).trans
              (vrSplitHeadToken_pendingTokens vrPre2 _ _ _ (scaleToken lam tC1) (tsC1.map (scaleToken lam)) hpre2), hmC2⟩
          have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim v theta rNext fuel' vrA1 vrA2 hacc.1 hacc.2
          have hfw_eq : vrFireWhileReady adp2 v (lam * theta) rNext2 vrA2 fuel' =
              vrFireWhileReady adp2 v (lam * theta) rNext vrA2 fuel' := by rw [hrNext]
          exact ⟨(congrArg (fun p => p.1.world) hfw_eq).trans hfw.1,
                 (congrArg (fun p => p.1.run) hfw_eq).trans hfw.2.1,
                 congrArg (min · fuel') ((congrArg Prod.snd hfw_eq).trans hfw.2.2)⟩
        · have hsome2 : ¬ (nextRemOpt2.isSome = true) := by rw [hisSome]; exact hsome
          rw [ite_eq_right hsome, ite_eq_right hsome2]
          have hdec2 := vrDecaySingleLifNode_scale adp1 adp2 cfg lam hlam hdim vrPre1 vrPre2 hpre.1 hpre.2 v theta gamma tC1.remDt tickDt
          have hacc := vrAccumulateLifWindow_scale adp1 adp2 cfg.decayModel tC1 lam hlam hdim _ _ hdec2.1 hdec2.2 gamma
            ⟨tC1, tsC1, (vrDecaySingleLifNode_pendingTokens ..).trans ((vrDecaySingleLifNode_pendingTokens ..).trans hC1), hmC1⟩
            ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), (vrDecaySingleLifNode_pendingTokens ..).trans ((vrDecaySingleLifNode_pendingTokens ..).trans hC2), hmC2⟩
          have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim v theta (clampNonneg (tC1.remDt - tC1.effSpan)) fuel' _ _ hacc.1 hacc.2
          exact ⟨hfw.1, hfw.2.1, congrArg (min · fuel') hfw.2.2⟩
    · have hcontB2 : ¬ (((scaleToken lam tC1).isContinuous && decide (theta > 0) && decide (vrPre2.run.nodeAcc v < lam * theta) &&
           decide (tC1.remDt > 0) && decide ((scaleToken lam tC1).amount > 0)) = true) :=
        fun hh => hcontB (hcont_eq.symm.trans hh)
      rw [ite_eq_right hcontB, ite_eq_right hcontB2]
      have hacc := vrAccumulateHeadToNode_scale adp1 adp2 cfg.decayModel lam hlam hdim vrPre1 vrPre2 hpre.1 hpre.2 gamma
        ⟨tC1, tsC1, (vrDecaySingleLifNode_pendingTokens ..).trans hC1, hmC1⟩
        ⟨scaleToken lam tC1, tsC1.map (scaleToken lam), (vrDecaySingleLifNode_pendingTokens ..).trans hC2, hmC2⟩
      have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim v theta tC1.remDt fuel' _ _ hacc.1 hacc.2
      exact ⟨hfw.1, hfw.2.1, congrArg (min · fuel') hfw.2.2⟩

private theorem vrResolvePendingStep_nil {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (defOpt : Option (List Nat) := none)
    (h : (vrPromoteCascadeReady cg cfg defOpt tickDt vr).run.pendingTokens = []) :
    vrResolvePendingStep clex adp cfg vr tickDt fuel' defOpt =
    let vrP := vrPromoteCascadeReady cg cfg defOpt tickDt vr
    .inl vrP := by
  unfold vrResolvePendingStep; dsimp only; split
  · rfl
  · rename_i _ _ hc; rw [h] at hc; cases hc

private theorem vrResolvePendingStep_cons {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (defOpt : Option (List Nat) := none)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : (vrPromoteCascadeReady cg cfg defOpt tickDt vr).run.pendingTokens = t :: ts) :
    vrResolvePendingStep clex adp cfg vr tickDt fuel' defOpt =
    let vrP := vrPromoteCascadeReady cg cfg defOpt tickDt vr
    if isCascadeTokenDeferred cg cfg defOpt vrP.run t then .inl vrP
    else
      let v := t.targetNode
      if hne : t.measureId ≠ (cg.nodes v).measure then
        match clex.routes t.measureId (cg.nodes v).measure with
        | some route => .inr (vrConvertHeadAlong adp vrP route.edges (fmin t.remDt tickDt), fuel')
        | none => .inr (vrDropHeadUnhandled adp vrP t ts h (t.terminalDt (fmin t.remDt tickDt)) none, fuel')
      else
        have hmeq : t.measureId = (cg.nodes v).measure := Classical.byContradiction hne
        let qEps := clampNonneg cfg.quantumEpsilon
        match cg.nodes v with
        | .router _ => .inr (vrRouteHeadInternal adp vrP (fmin t.remDt tickDt) qEps ⟨t, ts, h⟩, fuel')
        | .lif _ theta gamma =>
          let vrC := vrCoalesceWithHead cg vrP t ts h
          let tC := (coalesceHeadTokens cg t ts).1
          let tsC := (coalesceHeadTokens cg t ts).2
          have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens cg vrP t ts h
          have hmeta := coalesceHeadTokens_meta cg t ts
          have hmC : tC.measureId = (cg.nodes tC.targetNode).measure := by rw [hmeta.1, hmeta.2]; exact hmeq
          match cfg.stepMode with
          | .fixed =>
            let vr1 := vrAccumulateHeadToNode adp cfg.decayModel vrC gamma ⟨tC, tsC, hC, hmC⟩
            let fireRes := vrFireWhileReady adp v theta tC.remDt vr1 fuel'
            .inr (fireRes.1, min fireRes.2 fuel')
          | .exactSubstep =>
            .inr (vrResolveLifExactStep adp cfg vrC v theta gamma tickDt tC tsC hC hmC fuel')
        | .worldOut _ conceptId params topoB =>
          let vrC := vrCoalesceWithHead cg vrP t ts h
          let tC := (coalesceHeadTokens cg t ts).1
          let tsC := (coalesceHeadTokens cg t ts).2
          have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens cg vrP t ts h
          if tC.blockedAt v then
            .inr (vrDropBlockedOutHead adp vrC tC tsC hC tickDt, fuel')
          else if decide (tC.zeroHops ≥ nCV) && decide (qEps > 0) && decide (tC.amount < qEps * tC.refScale) then
            let pKey := if tC.isContinuous then some (.routerSpill v.val tC.streamKey) else none
            .inr (vrDropHeadUnhandled adp vrC tC tsC hC (tC.terminalDt (fmin tC.remDt tickDt)) pKey, fuel')
          else
            .inr (vrFeedHeadToOutCh adp vrC ⟨tC, tsC, hC⟩ conceptId params topoB tickDt, fuel') := by
  unfold vrResolvePendingStep; dsimp only; split
  · rename_i hc; rw [h] at hc; cases hc
  · rename_i t' ts' hc
    have hpair : t' = t ∧ ts' = ts := by rw [h] at hc; cases hc; exact ⟨rfl, rfl⟩
    rcases hpair with ⟨rfl, rfl⟩; rfl

private theorem vrResolvePendingStep_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (tickDt : Rat) (fuel' : Nat) (defOpt : Option (List Nat) := none)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    match vrResolvePendingStep clex adp1 cfg vr1 tickDt fuel' defOpt,
          vrResolvePendingStep clex adp2 cfg vr2 tickDt fuel' defOpt with
    | .inl d1, .inl d2 => d2.world = d1.world ∧ d2.run = scaleRunState lam d1.run
    | .inr (n1, f1), .inr (n2, f2) => n2.world = n1.world ∧ n2.run = scaleRunState lam n1.run ∧ f2 = f1
    | _, _ => False := by
  have hp := vrPromoteCascadeReady_scale lam hlam cfg defOpt tickDt vr1 vr2 hw hr
  let vrP1 := vrPromoteCascadeReady cg cfg defOpt tickDt vr1
  let vrP2 := vrPromoteCascadeReady (scaleCoreGraph lam cg) cfg defOpt tickDt vr2
  cases h1 : vrP1.run.pendingTokens with
  | nil =>
    have h2 : vrP2.run.pendingTokens = [] := by
      dsimp only [vrP2]; rw [hp.2]; simp [scaleRunState, vrP1, h1]
    rw [vrResolvePendingStep_nil clex adp1 cfg vr1 tickDt fuel' defOpt h1,
        vrResolvePendingStep_nil clex adp2 cfg vr2 tickDt fuel' defOpt h2]
    exact hp
  | cons t ts =>
    have hc2 : vrP2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
      dsimp only [vrP2]; rw [hp.2]; simp [scaleRunState, vrP1, h1]
    rw [vrResolvePendingStep_cons clex adp1 cfg vr1 tickDt fuel' defOpt t ts h1,
        vrResolvePendingStep_cons clex adp2 cfg vr2 tickDt fuel' defOpt (scaleToken lam t) (ts.map (scaleToken lam)) hc2]
    dsimp only
    have hdef_eq : isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt vrP2.run (scaleToken lam t) =
                   isCascadeTokenDeferred cg cfg defOpt vrP1.run t := by
      dsimp only [vrP2]; rw [hp.2]
      exact isCascadeTokenDeferred_scale lam hlam cg cfg defOpt vrP1.run t
    rw [hdef_eq]
    cases isCascadeTokenDeferred cg cfg defOpt vrP1.run t with
    | true => simp only [↓reduceIte]; exact hp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmeas_eq : ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure = (cg.nodes t.targetNode).measure :=
        scaleCoreNode_measure lam (cg.nodes t.targetNode)
      by_cases hne : t.measureId ≠ (cg.nodes t.targetNode).measure
      · have hne2 : (scaleToken lam t).measureId ≠ ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure := by
          rw [hmeas_eq]; exact hne
        rw [dite_eq_left hne, dite_eq_left hne2]
        have htm : (scaleToken lam t).measureId = t.measureId := rfl
        have htdt : (scaleToken lam t).remDt = t.remDt := rfl
        simp only [htm, hmeas_eq, htdt]
        cases clex.routes t.measureId (cg.nodes t.targetNode).measure with
        | some route =>
          have hconv := vrConvertHeadAlong_scale adp1 adp2 lam hlam hdim route.edges (fmin t.remDt tickDt) vrP1 vrP2 hp.1 hp.2
          exact ⟨hconv.1, hconv.2, rfl⟩
        | none =>
          have hdrop := vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vrP1 vrP2 hp.1 hp.2 t ts h1 hc2 (t.terminalDt (fmin t.remDt tickDt)) none
          exact ⟨hdrop.1, hdrop.2, rfl⟩
      · have heq : t.measureId = (cg.nodes t.targetNode).measure := Classical.byContradiction hne
        have hne2 : ¬ ((scaleToken lam t).measureId ≠ ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure) := by
          rw [hmeas_eq]; exact hne
        rw [dite_eq_right hne, dite_eq_right hne2]
        have hnd_cases : (∃ m, cg.nodes t.targetNode = .router m) ∨
            (∃ m conceptId params topoB, cg.nodes t.targetNode = .worldOut m conceptId params topoB) ∨
            (∃ m theta gamma, cg.nodes t.targetNode = .lif m theta gamma) := by
          cases cg.nodes t.targetNode with
          | router m => exact Or.inl ⟨m, rfl⟩
          | worldOut m c ps tb => exact Or.inr (Or.inl ⟨m, c, ps, tb, rfl⟩)
          | lif m th gm => exact Or.inr (Or.inr ⟨m, th, gm, rfl⟩)
        rcases hnd_cases with ⟨m, hnd⟩ | ⟨m, conceptId, params, topoB, hnd⟩ | ⟨m, theta, gamma, hnd⟩
        · have hnd2 : (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode = .router m := by
            change scaleCoreNode lam (cg.nodes t.targetNode) = _; rw [hnd]; rfl
          simp only [hnd, hnd2]
          have htdt : (scaleToken lam t).remDt = t.remDt := rfl
          rw [htdt]
          have hrt := vrRouteHeadInternal_scale adp1 adp2 lam hlam hdim vrP1 vrP2 hp.1 hp.2 (fmin t.remDt tickDt) (clampNonneg cfg.quantumEpsilon) ⟨t, ts, h1⟩ ⟨_, _, hc2⟩
          exact ⟨hrt.1, hrt.2, trivial⟩
        · have hnd2 : (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode = .worldOut m conceptId params (topoB.scale lam) := by
            change scaleCoreNode lam (cg.nodes t.targetNode) = _; rw [hnd]; rfl
          simp only [hnd, hnd2]
          have hco := vrCoalesceWithHead_scale lam hlam vrP1 vrP2 hp.1 hp.2 t ts h1 hc2
          let vrC1 := vrCoalesceWithHead cg vrP1 t ts h1
          let vrC2 := vrCoalesceWithHead (scaleCoreGraph lam cg) vrP2 (scaleToken lam t) (ts.map (scaleToken lam)) hc2
          have htC_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1 =
                        scaleToken lam (coalesceHeadTokens cg t ts).1 := by
            have hrun := congrArg RunState.pendingTokens hco.2
            simp only [vrCoalesceWithHead, scaleRunState, List.map_cons, List.cons.injEq] at hrun; exact hrun.1
          have htsC_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).2 =
                         (coalesceHeadTokens cg t ts).2.map (scaleToken lam) := by
            have hrun := congrArg RunState.pendingTokens hco.2
            simp only [vrCoalesceWithHead, scaleRunState, List.map_cons, List.cons.injEq] at hrun; exact hrun.2
          let tC1 := (coalesceHeadTokens cg t ts).1
          let tsC1 := (coalesceHeadTokens cg t ts).2
          have hzr_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.blockedAt (scaleToken lam t).targetNode =
                        tC1.blockedAt t.targetNode := by
            rw [htC_eq]; rfl
          rw [hzr_eq]
          cases tC1.blockedAt t.targetNode with
          | true =>
            simp only [↓reduceIte, vrDropBlockedOutHead]
            have hdrop := vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vrC1 vrC2 hco.1 hco.2 tC1 tsC1 rfl (by rw [hco.2]; rfl) (tC1.terminalDt (clampNonneg (fmin tC1.remDt tickDt))) (if tC1.isContinuous then some (.restSpill tC1.targetNode.val tC1.streamKey) else none)
            have hdrop' := vrDropHeadUnhandled_congr adp2 vrC2 htC_eq htsC_eq (vrCoalesceWithHead_pendingTokens ..) (by rw [hco.2]; rfl)
              ((coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.terminalDt (clampNonneg (fmin (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.remDt tickDt)))
              (tC1.terminalDt (clampNonneg (fmin tC1.remDt tickDt))) (by rw [htC_eq]; rfl)
              (if (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.isContinuous then some (.restSpill (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.targetNode.val (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.streamKey) else none)
              (if tC1.isContinuous then some (.restSpill tC1.targetNode.val tC1.streamKey) else none)
              (by rw [htC_eq]; rfl)
            rw [hdrop']; exact ⟨hdrop.1, hdrop.2, trivial⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hqcond_eq :
                (decide ((coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.zeroHops ≥ nCV) &&
                 decide (clampNonneg cfg.quantumEpsilon > 0) &&
                 decide ((coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.amount <
                   clampNonneg cfg.quantumEpsilon * (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.refScale)) =
                (decide (tC1.zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) &&
                 decide (tC1.amount < clampNonneg cfg.quantumEpsilon * tC1.refScale)) := by
              rw [htC_eq]
              congr 1
              apply decide_eq_decide.mpr
              change lam * tC1.amount < clampNonneg cfg.quantumEpsilon * (lam * tC1.refScale) ↔
                     tC1.amount < clampNonneg cfg.quantumEpsilon * tC1.refScale
              have hc : clampNonneg cfg.quantumEpsilon * (lam * tC1.refScale) =
                        lam * (clampNonneg cfg.quantumEpsilon * tC1.refScale) := by
                rw [← Rat.mul_assoc, Rat.mul_comm _ lam, Rat.mul_assoc]
              rw [hc, rat_mul_lt_mul_iff_left hlam]
            rw [hqcond_eq]
            cases (decide (tC1.zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) &&
                   decide (tC1.amount < clampNonneg cfg.quantumEpsilon * tC1.refScale)) with
            | true =>
              simp only [↓reduceIte]
              have hdrop := vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vrC1 vrC2 hco.1 hco.2 tC1 tsC1 rfl (by rw [hco.2]; rfl) (tC1.terminalDt (fmin tC1.remDt tickDt))
                (if tC1.isContinuous then some (.routerSpill t.targetNode.val tC1.streamKey) else none)
              have hdrop' := vrDropHeadUnhandled_congr adp2 vrC2 htC_eq htsC_eq (vrCoalesceWithHead_pendingTokens ..) (by rw [hco.2]; rfl)
                ((coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.terminalDt (fmin (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.remDt tickDt))
                (tC1.terminalDt (fmin tC1.remDt tickDt)) (by rw [htC_eq]; rfl)
                (if (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.isContinuous
                 then some (.routerSpill (scaleToken lam t).targetNode.val (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.streamKey) else none)
                (if tC1.isContinuous then some (.routerSpill t.targetNode.val tC1.streamKey) else none)
                (by rw [htC_eq]; rfl)
              rw [hdrop']; exact ⟨hdrop.1, hdrop.2, trivial⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hfeed := vrFeedHeadToOutCh_scale adp1 adp2 lam hlam hdim vrC1 vrC2 hco.1 hco.2
                ⟨tC1, tsC1, vrCoalesceWithHead_pendingTokens ..⟩ ⟨_, _, vrCoalesceWithHead_pendingTokens ..⟩ conceptId params topoB tickDt
              exact ⟨hfeed.1, hfeed.2, trivial⟩
        · have hnd2 : (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode = .lif m (lam * theta) gamma := by
            change scaleCoreNode lam (cg.nodes t.targetNode) = _; rw [hnd]; rfl
          simp only [hnd, hnd2]
          have hco := vrCoalesceWithHead_scale lam hlam vrP1 vrP2 hp.1 hp.2 t ts h1 hc2
          let vrC1 := vrCoalesceWithHead cg vrP1 t ts h1
          let vrC2 := vrCoalesceWithHead (scaleCoreGraph lam cg) vrP2 (scaleToken lam t) (ts.map (scaleToken lam)) hc2
          have htC_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1 =
                        scaleToken lam (coalesceHeadTokens cg t ts).1 := by
            have hrun := congrArg RunState.pendingTokens hco.2
            simp only [vrCoalesceWithHead, scaleRunState, List.map_cons, List.cons.injEq] at hrun; exact hrun.1
          have htsC_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).2 =
                         (coalesceHeadTokens cg t ts).2.map (scaleToken lam) := by
            have hrun := congrArg RunState.pendingTokens hco.2
            simp only [vrCoalesceWithHead, scaleRunState, List.map_cons, List.cons.injEq] at hrun; exact hrun.2
          let tC1 := (coalesceHeadTokens cg t ts).1
          let tsC1 := (coalesceHeadTokens cg t ts).2
          have hrem_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.remDt = tC1.remDt := by
            rw [htC_eq]; rfl
          cases cfg.stepMode with
          | fixed =>
            dsimp only
            rw [hrem_eq]
            have hacc := vrAccumulateHeadToNode_scale adp1 adp2 cfg.decayModel lam hlam hdim vrC1 vrC2 hco.1 hco.2 gamma
              ⟨tC1, tsC1, vrCoalesceWithHead_pendingTokens .., by have hm := coalesceHeadTokens_meta cg t ts; rw [hm.1, hm.2]; exact heq⟩
              ⟨_, _, vrCoalesceWithHead_pendingTokens .., by have hm := coalesceHeadTokens_meta (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam)); rw [hm.1, hm.2, hmeas_eq]; exact heq⟩
            have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim t.targetNode theta tC1.remDt fuel' _ _ hacc.1 hacc.2
            exact ⟨hfw.1, hfw.2.1, congrArg (min · fuel') hfw.2.2⟩
          | exactSubstep =>
            exact vrResolveLifExactStep_scale adp1 adp2 cfg lam hlam hdim vrC1 vrC2 hco.1 hco.2
              t.targetNode theta gamma tickDt tC1 tsC1 _ _ htC_eq htsC_eq
              (vrCoalesceWithHead_pendingTokens ..) (vrCoalesceWithHead_pendingTokens ..)
              (by have hm := coalesceHeadTokens_meta cg t ts; rw [hm.1, hm.2]; exact heq)
              (by have hm := coalesceHeadTokens_meta (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam)); rw [hm.1, hm.2, hmeas_eq]; exact heq)
              fuel'

private theorem vrResolveCascadeStep_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (tickDt : Rat) (fuel' : Nat) (defOpt : Option (List Nat) := none)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    match vrResolveCascadeStep clex adp1 cfg vr1 tickDt fuel' defOpt,
          vrResolveCascadeStep clex adp2 cfg vr2 tickDt fuel' defOpt with
    | .inl d1, .inl d2 => d2.world = d1.world ∧ d2.run = scaleRunState lam d1.run
    | .inr (n1, f1), .inr (n2, f2) => n2.world = n1.world ∧ n2.run = scaleRunState lam n1.run ∧ f2 = f1
    | _, _ => False := by
  unfold vrResolveCascadeStep
  have hfind : firstReadyLif (scaleCoreGraph lam cg) vr2.run = firstReadyLif cg vr1.run := by
    unfold firstReadyLif
    congr 1; funext v; rw [hr]; dsimp only [scaleCoreGraph, scaleRunState]
    cases cg.nodes v with
    | router _ => rfl | worldOut _ _ _ _ => rfl
    | lif _ th _ =>
      simp only [scaleCoreNode]
      exact decide_eq_decide.mpr ⟨fun hh => ⟨(rat_mul_gt_zero_iff hlam).mp hh.1, (rat_mul_ge_mul_iff_left hlam).mp hh.2⟩,
                                  fun hh => ⟨(rat_mul_gt_zero_iff hlam).mpr hh.1, (rat_mul_ge_mul_iff_left hlam).mpr hh.2⟩⟩
  rw [hfind]
  cases firstReadyLif cg vr1.run with
  | none => exact vrResolvePendingStep_scale clex adp1 adp2 cfg lam hlam hdim tickDt fuel' defOpt vr1 vr2 hw hr
  | some v =>
    dsimp only
    have hnd_eq : (scaleCoreGraph lam cg).nodes v = scaleCoreNode lam (cg.nodes v) := rfl
    rw [hnd_eq]
    cases cg.nodes v with
    | router _ => simp only [scaleCoreNode]; exact ⟨hw, hr⟩
    | worldOut _ _ _ _ => simp only [scaleCoreNode]; exact ⟨hw, hr⟩
    | lif _ th gm =>
      simp only [scaleCoreNode]
      have hcond : (lam * th > 0 ∧ vr2.run.nodeAcc v ≥ lam * th) ↔ (th > 0 ∧ vr1.run.nodeAcc v ≥ th) := by
        rw [hr]; dsimp only [scaleRunState]
        rw [rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]
      by_cases hc : th > 0 ∧ vr1.run.nodeAcc v ≥ th
      · have hc2 : lam * th > 0 ∧ vr2.run.nodeAcc v ≥ lam * th := hcond.mpr hc
        rw [dite_eq_left hc, dite_eq_left hc2]
        have hloc : vr2.run.nodeLocus v = vr1.run.nodeLocus v := by rw [hr]; rfl
        have hinit : vr2.run.initLocus = vr1.run.initLocus := by rw [hr]; rfl
        have hf := vrFireFromNode_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr v th tickDt
          ((vr1.run.nodeLocus v).getD vr1.run.initLocus) (coreOutEdges cg v)
          ⟨Rat.le_of_lt hc.1, hc.2⟩ ⟨Rat.le_of_lt hc2.1, hc2.2⟩
        have hfeq : vrFireFromNode adp2 vr2 v (lam * th) tickDt ((vr2.run.nodeLocus v).getD vr2.run.initLocus)
            (coreOutEdges (scaleCoreGraph lam cg) v) ⟨Rat.le_of_lt hc2.1, hc2.2⟩ =
            vrFireFromNode adp2 vr2 v (lam * th) tickDt ((vr1.run.nodeLocus v).getD vr1.run.initLocus)
            ((coreOutEdges cg v).map (scaleCoreEdge lam)) ⟨Rat.le_of_lt hc2.1, hc2.2⟩ := by
          rw [hloc, hinit, coreOutEdges_scale]
        rw [hfeq]; exact ⟨hf.1, hf.2, rfl⟩
      · have hc2 : ¬ (lam * th > 0 ∧ vr2.run.nodeAcc v ≥ lam * th) := fun hh => hc (hcond.mp hh)
        rw [dite_eq_right hc, dite_eq_right hc2]; exact ⟨hw, hr⟩

private theorem vrResolveCascade_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam) (tickDt : Rat)
    (defOpt : Option (List Nat) := none) :
    ∀ (fuel : Nat) (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
      vr2.world = vr1.world → vr2.run = scaleRunState lam vr1.run →
      let r1 := vrResolveCascade clex adp1 cfg vr1 tickDt fuel defOpt
      let r2 := vrResolveCascade clex adp2 cfg vr2 tickDt fuel defOpt
      r2.1.world = r1.1.world ∧ r2.1.run = scaleRunState lam r1.1.run ∧ r2.2 = r1.2 := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro vr1 vr2 hw hr
    cases fuel with
    | zero => unfold vrResolveCascade; exact ⟨hw, hr, rfl⟩
    | succ fuel' =>
      dsimp only
      conv => lhs; unfold vrResolveCascade
      conv => rhs; unfold vrResolveCascade
      have hs := vrResolveCascadeStep_scale clex adp1 adp2 cfg lam hlam hdim tickDt fuel' defOpt vr1 vr2 hw hr
      cases h1 : vrResolveCascadeStep clex adp1 cfg vr1 tickDt fuel' defOpt with
      | inl d1 =>
        rw [h1] at hs
        cases h2 : vrResolveCascadeStep clex adp2 cfg vr2 tickDt fuel' defOpt with
        | inl d2 => rw [h2] at hs; exact ⟨hs.1, hs.2, rfl⟩
        | inr _ => rw [h2] at hs; exact False.elim hs
      | inr p1 =>
        rw [h1] at hs
        cases h2 : vrResolveCascadeStep clex adp2 cfg vr2 tickDt fuel' defOpt with
        | inl _ => rw [h2] at hs; exact False.elim hs
        | inr p2 =>
          rw [h2] at hs
          rcases p1 with ⟨n1, f1⟩; rcases p2 with ⟨n2, f2⟩
          dsimp only at hs ⊢
          rw [hs.2.2]
          exact ih (min f1 fuel') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) n1 n2 hs.1 hs.2.1

private theorem vrEnsureInEntriesOpened_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrEnsureInEntriesOpened adp2 vr2).world = (vrEnsureInEntriesOpened adp1 vr1).world ∧
    (vrEnsureInEntriesOpened adp2 vr2).run = scaleRunState lam (vrEnsureInEntriesOpened adp1 vr1).run := by
  have hop_eq : vr2.run.inEntriesOpened = vr1.run.inEntriesOpened := by rw [hr]; rfl
  have htrue : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus),
      vr0.run.inEntriesOpened = true → vrEnsureInEntriesOpened adp0 vr0 = vr0 := by
    intro cg0 adp0 vr0 ht; unfold vrEnsureInEntriesOpened; simp [ht]
  have hfalse : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus),
      vr0.run.inEntriesOpened = false →
      let res := cg0.inEntries.foldl (openAutoInStep adp0 vr0.run.contextId vr0.run.runId vr0.run.sourceTag vr0.run.initLocus) (vr0.world, [], vr0.run.nextChannelId)
      (vrEnsureInEntriesOpened adp0 vr0).world = res.1 ∧
      (vrEnsureInEntriesOpened adp0 vr0).run = { vr0.run with inEntriesOpened := true, nextChannelId := res.2.2, inChannels := res.2.1 } := by
    intro cg0 adp0 vr0 hf; unfold vrEnsureInEntriesOpened; simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial⟩
  cases hio : vr1.run.inEntriesOpened with
  | true =>
    rw [htrue adp1 vr1 hio, htrue adp2 vr2 (hop_eq.trans hio)]; exact ⟨hw, hr⟩
  | false =>
    have hp1 := hfalse adp1 vr1 hio
    have hp2 := hfalse adp2 vr2 (hop_eq.trans hio)
    rw [hp1.1, hp1.2, hp2.1, hp2.2]
    rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
    rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
    dsimp only [AdapterScalePair] at hdim
    have hfold := foldl_worldListNat_scale (scaleInEntry lam) (scaleInCh lam)
      (openAutoInStep ⟨o1, s1, c1, m1, d1⟩ vr1.run.contextId vr1.run.runId vr1.run.sourceTag vr1.run.initLocus)
      (openAutoInStep ⟨o2, s2, c2, m2, d2⟩ vr1.run.contextId vr1.run.runId vr1.run.sourceTag vr1.run.initLocus)
      (fun wA chsA nidA p => by
        dsimp only [openAutoInStep, scaleInEntry]
        have hop := hdim.2.1 wA
          { channel := mkCh vr1.run.contextId vr1.run.runId nidA, direction := .inp, measureId := p.measure, conceptId := none
          , params := [], topologyBandwidth := p.topoB, locus := vr1.run.initLocus, sourceTag := vr1.run.sourceTag }
        cases h1 : o1 wA
          { channel := mkCh vr1.run.contextId vr1.run.runId nidA, direction := .inp, measureId := p.measure, conceptId := none
          , params := [], topologyBandwidth := p.topoB, locus := vr1.run.initLocus, sourceTag := vr1.run.sourceTag } with
        | mk w1raw rep =>
          simp only [h1] at hop
          have hop' : o2 wA
              { channel := mkCh vr1.run.contextId vr1.run.runId nidA, direction := .inp, measureId := p.measure, conceptId := none
              , params := [], topologyBandwidth := p.topoB.scale lam, locus := vr1.run.initLocus, sourceTag := vr1.run.sourceTag } =
              (w1raw, { rep with effectiveB := rep.effectiveB.scale lam }) := hop
          rw [hop']; dsimp only
          have hw1 :
              (match rep.effectiveB.scale lam with
               | .finite b => if b < 0 then d2 w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId nidA), reported := b, clamped := 0 } else w1raw
               | .infinite => w1raw) =
              (match rep.effectiveB with
               | .finite b => if b < 0 then d1 w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId nidA), reported := b, clamped := 0 } else w1raw
               | .infinite => w1raw) := by
            cases rep.effectiveB with
            | infinite => rfl
            | finite b =>
              simp only [bwScale_finite]
              by_cases hn : b < 0
              · simp only [hn, (rat_mul_lt_zero_iff hlam).mpr hn, ↓reduceIte]
                have hdiag := (hdim.2.2.2.2 w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId nidA), reported := b, clamped := 0 }).1 (Or.inl rfl)
                simpa [Rat.mul_zero] using hdiag
              · have hn' : ¬ (lam * b < 0) := fun hp => hn ((rat_mul_lt_zero_iff hlam).mp hp)
                simp only [hn, hn', ↓reduceIte]
          simp only [clampBandwidth_scale hlam, bandwidth_scale_eq_zero_iff hlam, hdim.2.2.2.1,
                     List.map_append, List.map_singleton, scaleInCh]
          cases hcl : (rep.shouldClose || decide (clampBandwidth rep.effectiveB = .finite 0))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact Prod.ext hw1 rfl
          · simp only [↓reduceIte]
            exact Prod.ext (congrArg (fun w => c1 w _) hw1) rfl)
      cg.inEntries vr1.world [] vr1.run.nextChannelId
    simp only [List.map_nil] at hfold
    dsimp only; rw [hw, hr]; dsimp only [scaleRunState, scaleCoreGraph]
    rw [hfold]; exact ⟨rfl, rfl⟩

private theorem vrWakeInChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrWakeInChannels adp2 vr2).world = (vrWakeInChannels adp1 vr1).world ∧
    (vrWakeInChannels adp2 vr2).run = scaleRunState lam (vrWakeInChannels adp1 vr1).run := by
  rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
  rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
  dsimp only [AdapterScalePair] at hdim
  unfold vrWakeInChannels
  have hids : (vr2.run.inChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)) =
              (vr1.run.inChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)) := by
    rw [hr]; dsimp only [scaleRunState]
    induction vr1.run.inChannels with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]
      rfl
  rw [hids]; clear hids
  generalize vr1.run.inChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none) = ids
  induction ids generalizing vr1 vr2 with
  | nil => exact ⟨hw, hr⟩
  | cons cid ids ih =>
    simp only [List.foldl_cons]
    have hfind : (vr2.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed)) =
                 (vr1.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed)).map (scaleInCh lam) := by
      rw [hr]; dsimp only [scaleRunState]
      induction vr1.run.inChannels with
      | nil => rfl
      | cons c cs ihc =>
        simp only [List.map_cons, List.find?_cons]
        have hd : decide ((scaleInCh lam c).channelId = cid ∧ (!(scaleInCh lam c).closed) = true) =
                  decide (c.channelId = cid ∧ (!c.closed) = true) := rfl
        rw [hd]
        cases decide (c.channelId = cid ∧ (!c.closed) = true) with
        | true => rfl
        | false => exact ihc
    apply ih
    · rw [hfind]
      cases vr1.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
      | none => exact hw
      | some ch =>
        simp only [Option.map_some]
        rw [hw, hr]; dsimp only [scaleRunState, scaleInCh]
        have hst := hdim.2.2.1 vr1.world
          { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := 0, budget := .finite 0, locus := ch.locus, sourceTag := vr1.run.sourceTag }
        rw [bwScale_finite, Rat.mul_zero] at hst
        cases h1 : s1 vr1.world
          { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := 0, budget := .finite 0, locus := ch.locus, sourceTag := vr1.run.sourceTag } with
        | mk w1raw rep =>
          simp only [h1] at hst
          have hw1 :
              (if lam * rep.amount ≠ 0 then d2 w1raw { code := .suppliedClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId ch.channelId), reported := lam * rep.amount, clamped := 0 } else w1raw) =
              (if rep.amount ≠ 0 then d1 w1raw { code := .suppliedClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId ch.channelId), reported := rep.amount, clamped := 0 } else w1raw) := by
            by_cases hnz : rep.amount ≠ 0
            · have hnz' : lam * rep.amount ≠ 0 := fun hh => hnz ((rat_mul_eq_zero_iff hlam).mp hh)
              rw [ite_eq_left hnz, ite_eq_left hnz']
              have hd := (hdim.2.2.2.2 w1raw { code := .suppliedClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId ch.channelId), reported := rep.amount, clamped := 0 }).1 (Or.inr (Or.inl rfl))
              simpa [Rat.mul_zero] using hd
            · have hnz' : ¬ (lam * rep.amount ≠ 0) := fun hh => hnz (fun h0 => hh (by rw [h0, Rat.mul_zero]))
              rw [ite_eq_right hnz, ite_eq_right hnz']
          simp only [hst]; rw [hw1, hdim.2.2.2.1]
    · rw [hfind]
      cases vr1.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
      | none => exact hr
      | some ch =>
        simp only [Option.map_some]
        rw [hw, hr]; dsimp only [scaleRunState, scaleInCh]
        have hst := hdim.2.2.1 vr1.world
          { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := 0, budget := .finite 0, locus := ch.locus, sourceTag := vr1.run.sourceTag }
        rw [bwScale_finite, Rat.mul_zero] at hst
        cases h1 : s1 vr1.world
          { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := 0, budget := .finite 0, locus := ch.locus, sourceTag := vr1.run.sourceTag } with
        | mk w1raw rep =>
          simp only [h1] at hst
          rw [hst]
          congr 1
          rw [List.map_map, List.map_map]
          apply List.map_congr_left; intro c _; dsimp only [Function.comp]
          by_cases hcid : c.channelId = cid
          · simp only [hcid, ↓reduceIte, scaleInCh]
          · simp only [hcid, ↓reduceIte, scaleInCh]

private theorem vrStepInChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dTau : Rat)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrStepInChannels adp2 vr2 dTau).world = (vrStepInChannels adp1 vr1 dTau).world ∧
    (vrStepInChannels adp2 vr2 dTau).run = scaleRunState lam (vrStepInChannels adp1 vr1 dTau).run := by
  rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
  rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
  dsimp only [AdapterScalePair] at hdim
  unfold vrStepInChannels
  have hids : (vr2.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none)) =
              (vr1.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none)) := by
    rw [hr]; dsimp only [scaleRunState]
    induction vr1.run.inChannels with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]
      rfl
  rw [hids]; clear hids
  generalize vr1.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none) = ids
  induction ids generalizing vr1 vr2 with
  | nil => exact ⟨hw, hr⟩
  | cons cid ids ih =>
    simp only [List.foldl_cons]
    have hfind : (vr2.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed)) =
                 (vr1.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed)).map (scaleInCh lam) := by
      rw [hr]; dsimp only [scaleRunState]
      induction vr1.run.inChannels with
      | nil => rfl
      | cons c cs ihc =>
        simp only [List.map_cons, List.find?_cons]
        have hd : decide ((scaleInCh lam c).channelId = cid ∧ (!(scaleInCh lam c).closed) = true) =
                  decide (c.channelId = cid ∧ (!c.closed) = true) := rfl
        rw [hd]
        cases decide (c.channelId = cid ∧ (!c.closed) = true) with
        | true => rfl
        | false => exact ihc
    have hstep_body : ∀ (wA1 : W) (rA1 : RunState nM nC nCV Locus) (ch : InChState nM nCV Locus),
          let chHandle := mkCh rA1.contextId rA1.runId ch.channelId
          let res1 := match ch.effB with
            | .infinite =>
              let (wRaw, rep) := s1 wA1 { channel := chHandle, direction := .inp, measureId := ch.measureId, conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite, locus := ch.locus, sourceTag := rA1.sourceTag }
              let w' := if rep.amount < 0 then d1 wRaw { code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := 0 } else wRaw
              (w', clampNonneg rep.amount, rep.newLocus.getD ch.locus, rep.shouldClose)
            | .finite b =>
              let cap := b * clampNonneg dTau
              if cap > 0 then
                let (wRaw, rep) := s1 wA1 { channel := chHandle, direction := .inp, measureId := ch.measureId, conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite cap, locus := ch.locus, sourceTag := rA1.sourceTag }
                let w' := if rep.amount < 0 ∨ rep.amount > cap then d1 wRaw { code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := fclamp rep.amount 0 cap } else wRaw
                (w', fclamp rep.amount 0 cap, rep.newLocus.getD ch.locus, rep.shouldClose)
              else (wA1, 0, ch.locus, false)
          let res2 := match (scaleInCh lam ch).effB with
            | .infinite =>
              let (wRaw, rep) := s2 wA1 { channel := chHandle, direction := .inp, measureId := ch.measureId, conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite, locus := ch.locus, sourceTag := rA1.sourceTag }
              let w' := if rep.amount < 0 then d2 wRaw { code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := 0 } else wRaw
              (w', clampNonneg rep.amount, rep.newLocus.getD ch.locus, rep.shouldClose)
            | .finite b =>
              let cap := b * clampNonneg dTau
              if cap > 0 then
                let (wRaw, rep) := s2 wA1 { channel := chHandle, direction := .inp, measureId := ch.measureId, conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite cap, locus := ch.locus, sourceTag := rA1.sourceTag }
                let w' := if rep.amount < 0 ∨ rep.amount > cap then d2 wRaw { code := .suppliedClamped, channel := some chHandle, reported := rep.amount, clamped := fclamp rep.amount 0 cap } else wRaw
                (w', fclamp rep.amount 0 cap, rep.newLocus.getD ch.locus, rep.shouldClose)
              else (wA1, 0, ch.locus, false)
          res2 = (res1.1, lam * res1.2.1, res1.2.2.1, res1.2.2.2) := by
      intro wA1 rA1 ch
      dsimp only [scaleInCh]
      cases hb : ch.effB with
      | infinite =>
        rw [bwScale_inf]; dsimp only
        have hst := hdim.2.2.1 wA1
          { channel := mkCh rA1.contextId rA1.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
          , locus := ch.locus, sourceTag := rA1.sourceTag }
        rw [bwScale_inf] at hst
        cases h1 : s1 wA1
          { channel := mkCh rA1.contextId rA1.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
          , locus := ch.locus, sourceTag := rA1.sourceTag } with
        | mk wRaw rep =>
          simp only [h1] at hst
          simp only [hst]
          rw [rat_clampNonneg_mul_left hlam]
          have hw' :
              (if lam * rep.amount < 0 then d2 wRaw { code := .suppliedClamped, channel := some (mkCh rA1.contextId rA1.runId ch.channelId), reported := lam * rep.amount, clamped := 0 } else wRaw) =
              (if rep.amount < 0 then d1 wRaw { code := .suppliedClamped, channel := some (mkCh rA1.contextId rA1.runId ch.channelId), reported := rep.amount, clamped := 0 } else wRaw) := by
            by_cases hn : rep.amount < 0
            · simp only [hn, (rat_mul_lt_zero_iff hlam).mpr hn, ↓reduceIte]
              have hd := (hdim.2.2.2.2 wRaw { code := .suppliedClamped, channel := some (mkCh rA1.contextId rA1.runId ch.channelId), reported := rep.amount, clamped := 0 }).1 (Or.inr (Or.inl rfl))
              simpa [Rat.mul_zero] using hd
            · have hn' : ¬ (lam * rep.amount < 0) := fun hp => hn ((rat_mul_lt_zero_iff hlam).mp hp)
              simp only [hn, hn', ↓reduceIte]
          rw [hw']
      | finite b =>
        rw [bwScale_finite]; dsimp only
        rw [Rat.mul_assoc]
        by_cases hcap : b * clampNonneg dTau > 0
        · simp only [hcap, (rat_mul_pos_iff hlam).mpr hcap, ↓reduceIte]
          have hst := hdim.2.2.1 wA1
            { channel := mkCh rA1.contextId rA1.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
            , locus := ch.locus, sourceTag := rA1.sourceTag }
          rw [bwScale_finite] at hst
          cases h1 : s1 wA1
            { channel := mkCh rA1.contextId rA1.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
            , locus := ch.locus, sourceTag := rA1.sourceTag } with
          | mk wRaw rep =>
            simp only [h1] at hst
            simp only [hst]
            rw [rat_fclamp_zero_mul_left hlam]
            have hcond : (lam * rep.amount < 0 ∨ lam * rep.amount > lam * (b * clampNonneg dTau)) ↔
                         (rep.amount < 0 ∨ rep.amount > b * clampNonneg dTau) := by
              rw [rat_mul_lt_zero_iff hlam]
              exact ⟨fun h => h.imp id (rat_mul_lt_mul_iff_left hlam).mp, fun h => h.imp id (rat_mul_lt_mul_iff_left hlam).mpr⟩
            by_cases hcl : rep.amount < 0 ∨ rep.amount > b * clampNonneg dTau
            · simp only [hcl, hcond.mpr hcl, ↓reduceIte]
              rw [(hdim.2.2.2.2 wRaw { code := .suppliedClamped, channel := some (mkCh rA1.contextId rA1.runId ch.channelId)
                                     , reported := rep.amount, clamped := fclamp rep.amount 0 (b * clampNonneg dTau) }).1 (Or.inr (Or.inl rfl))]
            · have hcl' : ¬ (lam * rep.amount < 0 ∨ lam * rep.amount > lam * (b * clampNonneg dTau)) :=
                fun hh => hcl (hcond.mp hh)
              simp only [hcl, hcl', ↓reduceIte]
        · have hcap' : ¬ (lam * (b * clampNonneg dTau) > 0) := fun hp => hcap ((rat_mul_pos_iff hlam).mp hp)
          simp [hcap, hcap', Rat.mul_zero]
    have hctx : vr2.run.contextId = vr1.run.contextId := by rw [hr]; rfl
    have hrid : vr2.run.runId = vr1.run.runId := by rw [hr]; rfl
    have hstag : vr2.run.sourceTag = vr1.run.sourceTag := by rw [hr]; rfl
    rw [hfind]
    cases vr1.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
    | none => exact ih vr1 vr2 hw hr
    | some ch =>
      simp only [Option.map_some, hw]
      have hcur_r : ∀ (loc1 : Locus) (isCl : Bool),
          ({ vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) } : RunState nM nC nCV Locus) =
          scaleRunState lam { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) } := by
        intro loc1 isCl; rw [hr]; simp only [scaleRunState]
        congr 1; rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
        dsimp only [Function.comp]
        by_cases hc : c.channelId = cid
        · simp only [hc, ↓reduceIte, scaleInCh]
        · simp only [hc, ↓reduceIte, scaleInCh]
      have hclose_eq : ∀ (w1 : W) (loc1 : Locus) (isCl : Bool),
          (if isCl = true then
            c2 w1 { channel := mkCh vr2.run.contextId vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag }
           else w1) =
          (if isCl = true then
            c1 w1 { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag }
           else w1) := by
        intro w1 loc1 isCl; rw [hctx, hrid, hstag, hdim.2.2.2.1]
      dsimp only [scaleInCh]
      have hcasesB : ch.effB = .infinite ∨ ∃ b, ch.effB = .finite b := by
        cases ch.effB with
        | infinite => exact Or.inl rfl
        | finite b => exact Or.inr ⟨b, rfl⟩
      rcases hcasesB with hB | ⟨b, hB⟩
      · simp only [hB, bwScale_inf]
        have hs := hdim.2.2.1 vr1.world
          { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
          , locus := ch.locus, sourceTag := vr1.run.sourceTag }
        simp only [bwScale_inf] at hs
        have hs2 : s2 vr1.world
            { channel := mkCh vr2.run.contextId vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
            , locus := ch.locus, sourceTag := vr2.run.sourceTag } =
            let r := s1 vr1.world
              { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
              , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
              , locus := ch.locus, sourceTag := vr1.run.sourceTag }
            (r.1, { r.2 with amount := lam * r.2.amount }) := by rw [hctx, hrid, hstag]; exact hs
        let s1v := s1 vr1.world
          { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
          , locus := ch.locus, sourceTag := vr1.run.sourceTag }
        simp only [hs2]
        have hw' :
            (if lam * s1v.2.amount < 0 then
              d2 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr2.run.contextId vr2.run.runId ch.channelId), reported := lam * s1v.2.amount, clamped := 0 }
             else s1v.1) =
            (if s1v.2.amount < 0 then
              d1 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId ch.channelId), reported := s1v.2.amount, clamped := 0 }
             else s1v.1) := by
          rw [hctx, hrid]
          by_cases hneg : s1v.2.amount < 0
          · simp only [hneg, (rat_mul_lt_zero_iff hlam).mpr hneg, ↓reduceIte]
            have hd := (hdim.2.2.2.2 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId ch.channelId), reported := s1v.2.amount, clamped := 0 }).1 (Or.inr (Or.inl rfl))
            simpa [Rat.mul_zero] using hd
          · have hneg' : ¬ (lam * s1v.2.amount < 0) := fun hp => hneg ((rat_mul_lt_zero_iff hlam).mp hp)
            simp only [hneg, hneg', ↓reduceIte]
        have hcl : clampNonneg (lam * s1v.2.amount) = lam * clampNonneg s1v.2.amount := rat_clampNonneg_mul_left hlam
        have hstep_res : ∀ (w1' : W) (sup1 : Rat) (loc1 : Locus) (isCl : Bool)
            (inv2 : RunInv (scaleCoreGraph lam cg) { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) })
            (inv1 : RunInv cg { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }),
            let vr2' : VerifiedRun (scaleCoreGraph lam cg) W Locus :=
              if hsup : lam * sup1 > 0 then
                vrInflow { world := if isCl = true then c2 w1' { channel := mkCh vr2.run.contextId vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag } else w1', run := { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv2 } ch.targetNode ch.measureId (lam * sup1) loc1 (!isCl) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
              else { world := if isCl = true then c2 w1' { channel := mkCh vr2.run.contextId vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag } else w1', run := { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv2 }
            let vr1' : VerifiedRun cg W Locus :=
              if hsup : sup1 > 0 then
                vrInflow { world := if isCl = true then c1 w1' { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1', run := { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv1 } ch.targetNode ch.measureId sup1 loc1 (!isCl) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
              else { world := if isCl = true then c1 w1' { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1', run := { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv1 }
            vr2'.world = vr1'.world ∧ vr2'.run = scaleRunState lam vr1'.run := by
          intro w1' sup1 loc1 isCl inv2 inv1
          by_cases hsup : sup1 > 0
          · rw [dite_eq_left hsup, dite_eq_left ((rat_mul_gt_zero_iff hlam).mpr hsup)]
            exact vrInflow_scale lam _ _ (hclose_eq w1' loc1 isCl) (hcur_r loc1 isCl) ch.targetNode ch.measureId sup1 loc1 (!isCl) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup) (Rat.le_of_lt ((rat_mul_gt_zero_iff hlam).mpr hsup))
          · have hsup' : ¬ (lam * sup1 > 0) := fun hp => hsup ((rat_mul_gt_zero_iff hlam).mp hp)
            rw [dite_eq_right hsup, dite_eq_right hsup']
            exact ⟨hclose_eq w1' loc1 isCl, hcur_r loc1 isCl⟩
        dsimp only [s1v] at hw' hcl
        simp only [hw', hcl]
        apply ih
        · exact (hstep_res _ _ _ _ _ _).1
        · exact (hstep_res _ _ _ _ _ _).2
      · simp only [hB, bwScale_finite]
        have hcap_mul : lam * b * clampNonneg dTau = lam * (b * clampNonneg dTau) := Rat.mul_assoc lam b _
        have hbpos : decide (lam * b > 0) = decide (b > 0) := by
          by_cases h : b > 0
          · simp [h, (rat_mul_pos_iff hlam).mpr h]
          · have h' : ¬ (lam * b > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
            simp [h, h']
        by_cases hcap : b * clampNonneg dTau > 0
        · have hcap' : lam * b * clampNonneg dTau > 0 := by rw [hcap_mul]; exact (rat_mul_pos_iff hlam).mpr hcap
          simp only [hcap, hcap', ↓reduceIte]
          have hs := hdim.2.2.1 vr1.world
            { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
            , locus := ch.locus, sourceTag := vr1.run.sourceTag }
          simp only [bwScale_finite] at hs
          rw [← hcap_mul] at hs
          have hs2 : s2 vr1.world
              { channel := mkCh vr2.run.contextId vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
              , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (lam * b * clampNonneg dTau)
              , locus := ch.locus, sourceTag := vr2.run.sourceTag } =
              let r := s1 vr1.world
                { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
                , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
                , locus := ch.locus, sourceTag := vr1.run.sourceTag }
              (r.1, { r.2 with amount := lam * r.2.amount }) := by rw [hctx, hrid, hstag]; exact hs
          let s1v := s1 vr1.world
            { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
            , locus := ch.locus, sourceTag := vr1.run.sourceTag }
          simp only [hs2]
          have hcl : fclamp (lam * s1v.2.amount) 0 (lam * b * clampNonneg dTau) = lam * fclamp s1v.2.amount 0 (b * clampNonneg dTau) := by
            rw [hcap_mul, rat_fclamp_zero_mul_left hlam]
          have hw' :
              (if lam * s1v.2.amount < 0 ∨ lam * s1v.2.amount > lam * b * clampNonneg dTau then
                d2 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr2.run.contextId vr2.run.runId ch.channelId), reported := lam * s1v.2.amount, clamped := lam * fclamp s1v.2.amount 0 (b * clampNonneg dTau) }
               else s1v.1) =
              (if s1v.2.amount < 0 ∨ s1v.2.amount > b * clampNonneg dTau then
                d1 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId ch.channelId), reported := s1v.2.amount, clamped := fclamp s1v.2.amount 0 (b * clampNonneg dTau) }
               else s1v.1) := by
            rw [hctx, hrid, hcap_mul]
            have hcond : (lam * s1v.2.amount < 0 ∨ lam * s1v.2.amount > lam * (b * clampNonneg dTau)) ↔
                         (s1v.2.amount < 0 ∨ s1v.2.amount > b * clampNonneg dTau) := by
              rw [rat_mul_lt_zero_iff hlam]
              exact ⟨fun h => h.imp id (rat_mul_lt_mul_iff_left hlam).mp, fun h => h.imp id (rat_mul_lt_mul_iff_left hlam).mpr⟩
            by_cases hc : s1v.2.amount < 0 ∨ s1v.2.amount > b * clampNonneg dTau
            · simp only [hc, hcond.mpr hc, ↓reduceIte]
              exact (hdim.2.2.2.2 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr1.run.contextId vr1.run.runId ch.channelId), reported := s1v.2.amount, clamped := fclamp s1v.2.amount 0 (b * clampNonneg dTau) }).1 (Or.inr (Or.inl rfl))
            · have hc' : ¬ (lam * s1v.2.amount < 0 ∨ lam * s1v.2.amount > lam * (b * clampNonneg dTau)) := fun hh => hc (hcond.mp hh)
              simp only [hc, hc', ↓reduceIte]
          have hstep_res : ∀ (w1' : W) (sup1 : Rat) (loc1 : Locus) (isCl : Bool)
              (inv2 : RunInv (scaleCoreGraph lam cg) { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) })
              (inv1 : RunInv cg { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }),
              let vr2' : VerifiedRun (scaleCoreGraph lam cg) W Locus :=
                if hsup : lam * sup1 > 0 then
                  vrInflow { world := if isCl = true then c2 w1' { channel := mkCh vr2.run.contextId vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag } else w1', run := { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv2 } ch.targetNode ch.measureId (lam * sup1) loc1 (decide (lam * b > 0)) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
                else { world := if isCl = true then c2 w1' { channel := mkCh vr2.run.contextId vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag } else w1', run := { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv2 }
              let vr1' : VerifiedRun cg W Locus :=
                if hsup : sup1 > 0 then
                  vrInflow { world := if isCl = true then c1 w1' { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1', run := { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv1 } ch.targetNode ch.measureId sup1 loc1 (decide (b > 0)) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
                else { world := if isCl = true then c1 w1' { channel := mkCh vr1.run.contextId vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1', run := { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv1 }
              vr2'.world = vr1'.world ∧ vr2'.run = scaleRunState lam vr1'.run := by
            intro w1' sup1 loc1 isCl inv2 inv1
            by_cases hsup : sup1 > 0
            · rw [dite_eq_left hsup, dite_eq_left ((rat_mul_gt_zero_iff hlam).mpr hsup), hbpos]
              exact vrInflow_scale lam _ _ (hclose_eq w1' loc1 isCl) (hcur_r loc1 isCl) ch.targetNode ch.measureId sup1 loc1 (decide (b > 0)) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup) (Rat.le_of_lt ((rat_mul_gt_zero_iff hlam).mpr hsup))
            · have hsup' : ¬ (lam * sup1 > 0) := fun hp => hsup ((rat_mul_gt_zero_iff hlam).mp hp)
              rw [dite_eq_right hsup, dite_eq_right hsup']
              exact ⟨hclose_eq w1' loc1 isCl, hcur_r loc1 isCl⟩
          dsimp only [s1v] at hw' hcl
          simp only [hcl, hw']
          apply ih
          · exact (hstep_res _ _ _ _ _ _).1
          · exact (hstep_res _ _ _ _ _ _).2
        · have hcap' : ¬ (lam * b * clampNonneg dTau > 0) := by rw [hcap_mul]; exact fun hp => hcap ((rat_mul_pos_iff hlam).mp hp)
          simp only [hcap, hcap', ↓reduceIte, Bool.false_eq_true]
          have h0 : ¬ ((0 : Rat) > 0) := by decide
          rw [dite_eq_right h0, dite_eq_right h0]
          apply ih
          · rfl
          · exact hcur_r ch.locus false

private theorem upstreamLiveFor_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (v : Fin nCV) :
    upstreamLiveFor (scaleCoreGraph lam cg) (scaleRunState lam r) v = upstreamLiveFor cg r v := by
  unfold upstreamLiveFor
  have h1 : (r.inChannels.map (scaleInCh lam)).any (fun c => !c.closed && coreReach (scaleCoreGraph lam cg) c.targetNode v) =
            r.inChannels.any (fun c => !c.closed && coreReach cg c.targetNode v) := by
    induction r.inChannels with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.any_cons, ih]; rw [coreReach_scaleCoreGraph]; rfl
  have h2 : (r.intBufs.map (scaleIntBuf lam)).any (fun b => decide (b.q > 0) && coreReach (scaleCoreGraph lam cg) b.targetNode v) =
            r.intBufs.any (fun b => decide (b.q > 0) && coreReach cg b.targetNode v) := by
    induction r.intBufs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.any_cons, ih]; rw [coreReach_scaleCoreGraph]
      dsimp only [scaleIntBuf]
      by_cases h : b.q > 0
      · simp [h, (rat_mul_gt_zero_iff hlam).mpr h]
      · have h' : ¬ (lam * b.q > 0) := fun hp => h ((rat_mul_gt_zero_iff hlam).mp hp)
        simp [h, h']
  have h3 : (r.pendingTokens.map (scaleToken lam)).any (fun t => coreReach (scaleCoreGraph lam cg) t.targetNode v) =
            r.pendingTokens.any (fun t => coreReach cg t.targetNode v) := by
    induction r.pendingTokens with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, List.any_cons, ih]; rw [coreReach_scaleCoreGraph]; rfl
  have hedges : ∀ (u : Fin nCV),
      ((scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = u ∧ 0 < ce.weight) && coreReach (scaleCoreGraph lam cg) ce.toNode v)) =
      (cg.edges.any (fun ce => decide (ce.fromNode = u ∧ 0 < ce.weight) && coreReach cg ce.toNode v)) := by
    intro u
    have haux : ∀ (es : List (CoreEdge nCV)),
        (es.map (scaleCoreEdge lam)).any (fun ce => decide (ce.fromNode = u ∧ 0 < ce.weight) && coreReach (scaleCoreGraph lam cg) ce.toNode v) =
        es.any (fun ce => decide (ce.fromNode = u ∧ 0 < ce.weight) && coreReach cg ce.toNode v) := by
      intro es; induction es with
      | nil => rfl
      | cons e es ih => simp only [List.map_cons, List.any_cons, ih]; rw [coreReach_scaleCoreGraph]; rfl
    exact haux cg.edges
  have h4 : (r.outChannels.map (scaleOutCh lam)).any (fun c => !c.closed && decide (c.q > 0) &&
              ((scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = c.nodeId ∧ 0 < ce.weight) && coreReach (scaleCoreGraph lam cg) ce.toNode v))) =
            r.outChannels.any (fun c => !c.closed && decide (c.q > 0) &&
              (cg.edges.any (fun ce => decide (ce.fromNode = c.nodeId ∧ 0 < ce.weight) && coreReach cg ce.toNode v))) := by
    induction r.outChannels with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.any_cons, ih]
      have hq : decide ((scaleOutCh lam c).q > 0) = decide (c.q > 0) := by
        dsimp only [scaleOutCh]
        by_cases h : c.q > 0
        · simp [h, (rat_mul_pos_iff hlam).mpr h]
        · have h' : ¬ (lam * c.q > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
          simp [h, h']
      have he : ((scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = (scaleOutCh lam c).nodeId ∧ 0 < ce.weight) && coreReach (scaleCoreGraph lam cg) ce.toNode v)) =
                (cg.edges.any (fun ce => decide (ce.fromNode = c.nodeId ∧ 0 < ce.weight) && coreReach cg ce.toNode v)) := hedges c.nodeId
      rw [hq, he]; rfl
  congr 1
  · dsimp only [scaleRunState]
    rw [h1, h2, h3, h4]
  · apply list_any_congr; intro u _
    rw [coreReach_scaleCoreGraph]
    dsimp only [scaleCoreGraph, scaleRunState]
    cases cg.nodes u with
    | router _ => rfl
    | worldOut _ _ _ _ => rfl
    | lif _ th _ =>
      simp only [scaleCoreNode]
      by_cases h : th > 0 ∧ r.nodeAcc u ≥ th
      · have h2 : lam * th > 0 ∧ lam * r.nodeAcc u ≥ lam * th :=
          ⟨(rat_mul_gt_zero_iff hlam).mpr h.1, (rat_mul_ge_mul_iff_left hlam).mpr h.2⟩
        simp [h, h2]
      · have h' : ¬ (lam * th > 0 ∧ lam * r.nodeAcc u ≥ lam * th) :=
          fun hh => h ⟨(rat_mul_gt_zero_iff hlam).mp hh.1, (rat_mul_ge_mul_iff_left hlam).mp hh.2⟩
        simp [h, h']

set_option maxHeartbeats 800000 in
private theorem vrDecayAllNodes_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dTau : Rat) (ou : Bool)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrDecayAllNodes adp2 cfg vr2 dTau ou).world = (vrDecayAllNodes adp1 cfg vr1 dTau ou).world ∧
    (vrDecayAllNodes adp2 cfg vr2 dTau ou).run = scaleRunState lam (vrDecayAllNodes adp1 cfg vr1 dTau ou).run := by
  unfold vrDecayAllNodes decayVisit
  by_cases hdt : dTau ≤ 0
  · simp only [hdt, ↓reduceIte]; exact ⟨hw, hr⟩
  · simp only [hdt, ↓reduceIte]
    generalize List.finRange nCV = vs
    induction vs generalizing vr1 vr2 with
    | nil => exact ⟨hw, hr⟩
    | cons v vs ih =>
      simp only [List.foldl_cons]
      have hdec : vr2.run.nodeDecayedDt v = vr1.run.nodeDecayedDt v := by rw [hr]; rfl
      rw [hdec]
      by_cases hrem : (if ou = true then clampNonneg (dTau - vr1.run.nodeDecayedDt v) else dTau) ≤ 0
      · simp only [hrem, ↓reduceIte]
        rw [show (scaleCoreGraph lam cg).nodes v = scaleCoreNode lam (cg.nodes v) from rfl]
        cases cg.nodes v with
        | router _ | worldOut _ _ _ _ => exact ih vr1 vr2 hw hr
        | lif _ th gm =>
          have hacc : vr2.run.nodeAcc v = lam * vr1.run.nodeAcc v := by rw [hr]; rfl
          have hup : upstreamLiveFor (scaleCoreGraph lam cg) vr2.run v = upstreamLiveFor cg vr1.run v := by
            rw [hr]; exact upstreamLiveFor_scale lam hlam cg vr1.run v
          have hq : clampNonneg cfg.quantumEpsilon * (lam * th) = lam * (clampNonneg cfg.quantumEpsilon * th) := by
            rw [← Rat.mul_assoc, Rat.mul_comm _ lam, Rat.mul_assoc]
          simp only [scaleCoreNode, hacc, hup, hq, rat_mul_gt_zero_iff hlam, rat_mul_lt_mul_iff_left hlam]
          by_cases hc : gm > 0 ∧ vr1.run.nodeAcc v > 0 ∧ vr1.run.nodeAcc v < th ∧
              (!upstreamLiveFor cg vr1.run v) = true ∧ clampNonneg cfg.quantumEpsilon > 0 ∧
              vr1.run.nodeAcc v < clampNonneg cfg.quantumEpsilon * th
          · rw [ite_eq_left hc, ite_eq_left hc]
            have hl := vrLeakNode_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr v (vr1.run.nodeAcc v) 0 true
            exact ih _ _ hl.1 hl.2
          · rw [ite_eq_right hc, ite_eq_right hc]
            exact ih vr1 vr2 hw hr
      · simp only [hrem, ↓reduceIte]
        have hnd_eq : (scaleCoreGraph lam cg).nodes v = scaleCoreNode lam (cg.nodes v) := rfl
        rw [hnd_eq]
        cases hnd : cg.nodes v with
        | router _ => simp only [scaleCoreNode]; exact ih vr1 vr2 hw hr
        | worldOut _ _ _ _ => simp only [scaleCoreNode]; exact ih vr1 vr2 hw hr
        | lif _ th gm =>
          simp only [scaleCoreNode]
          have hacc : vr2.run.nodeAcc v = lam * vr1.run.nodeAcc v := by rw [hr]; rfl
          rw [hacc]
          have hcond : (gm > 0 ∧ lam * vr1.run.nodeAcc v > 0 ∧ lam * vr1.run.nodeAcc v < lam * th) ↔
                       (gm > 0 ∧ vr1.run.nodeAcc v > 0 ∧ vr1.run.nodeAcc v < th) := by
            rw [rat_mul_gt_zero_iff hlam, rat_mul_lt_mul_iff_left hlam]
          by_cases hc : gm > 0 ∧ vr1.run.nodeAcc v > 0 ∧ vr1.run.nodeAcc v < th
          · simp only [hc, hcond.mpr hc]
            have hup : upstreamLiveFor (scaleCoreGraph lam cg) vr2.run v = upstreamLiveFor cg vr1.run v := by
              rw [hr]; exact upstreamLiveFor_scale lam hlam cg vr1.run v
            rw [hup]
            let remDt0 := if ou = true then clampNonneg (dTau - vr1.run.nodeDecayedDt v) else dTau
            have hraw : (1 - fclamp (cfg.decayModel.eval gm remDt0).1 0 1) * (lam * vr1.run.nodeAcc v) =
                        lam * ((1 - fclamp (cfg.decayModel.eval gm remDt0).1 0 1) * vr1.run.nodeAcc v) := by
              rw [← Rat.mul_assoc, Rat.mul_comm (1 - _) lam, Rat.mul_assoc]
            rw [hraw, ← rat_mul_sub]
            have hq_comm : clampNonneg cfg.quantumEpsilon * (lam * th) = lam * (clampNonneg cfg.quantumEpsilon * th) := by
              rw [← Rat.mul_assoc, Rat.mul_comm _ lam, Rat.mul_assoc]
            have hdelta :
                (if ((!upstreamLiveFor cg vr1.run v) = true ∧ clampNonneg cfg.quantumEpsilon > 0 ∧
                    lam * (vr1.run.nodeAcc v - (1 - fclamp (cfg.decayModel.eval gm remDt0).1 0 1) * vr1.run.nodeAcc v) <
                    clampNonneg cfg.quantumEpsilon * (lam * th)) then lam * vr1.run.nodeAcc v
                 else lam * ((1 - fclamp (cfg.decayModel.eval gm remDt0).1 0 1) * vr1.run.nodeAcc v)) =
                lam * (if ((!upstreamLiveFor cg vr1.run v) = true ∧ clampNonneg cfg.quantumEpsilon > 0 ∧
                    vr1.run.nodeAcc v - (1 - fclamp (cfg.decayModel.eval gm remDt0).1 0 1) * vr1.run.nodeAcc v <
                    clampNonneg cfg.quantumEpsilon * th) then vr1.run.nodeAcc v
                 else (1 - fclamp (cfg.decayModel.eval gm remDt0).1 0 1) * vr1.run.nodeAcc v) := by
              simp only [hq_comm, rat_mul_lt_mul_iff_left hlam]
              split <;> rfl
            rw [hdelta]
            let delta0 : Rat :=
              if ((!upstreamLiveFor cg vr1.run v) = true ∧ clampNonneg cfg.quantumEpsilon > 0 ∧
                  vr1.run.nodeAcc v - (1 - fclamp (cfg.decayModel.eval gm remDt0).1 0 1) * vr1.run.nodeAcc v <
                  clampNonneg cfg.quantumEpsilon * th) then vr1.run.nodeAcc v
              else (1 - fclamp (cfg.decayModel.eval gm remDt0).1 0 1) * vr1.run.nodeAcc v
            have hlk := vrLeakNode_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr v delta0 remDt0 true
            let nd2 : Fin nCV → Rat := fun u => if u = v then dTau else (vrLeakNode adp2 vr2 v (lam * delta0) remDt0 true).run.nodeDecayedDt u
            let nd1 : Fin nCV → Rat := fun u => if u = v then dTau else (vrLeakNode adp1 vr1 v delta0 remDt0 true).run.nodeDecayedDt u
            have hnd_eq : nd2 = nd1 := by
              funext u; dsimp only [nd2, nd1]; rw [hlk.2]; rfl
            have hset_w : (vrSetNodeDecayedDt (vrLeakNode adp2 vr2 v (lam * delta0) remDt0 true) nd2).world =
                          (vrSetNodeDecayedDt (vrLeakNode adp1 vr1 v delta0 remDt0 true) nd1).world := hlk.1
            have hset_r : (vrSetNodeDecayedDt (vrLeakNode adp2 vr2 v (lam * delta0) remDt0 true) nd2).run =
                          scaleRunState lam (vrSetNodeDecayedDt (vrLeakNode adp1 vr1 v delta0 remDt0 true) nd1).run := by
              unfold vrSetNodeDecayedDt; dsimp only; rw [hlk.2, hnd_eq]; rfl
            exact ih _ _ hset_w hset_r
          · have hc' : ¬ (gm > 0 ∧ lam * vr1.run.nodeAcc v > 0 ∧ lam * vr1.run.nodeAcc v < lam * th) :=
              fun hh => hc (hcond.mp hh)
            simp only [hc, hc', ↓reduceIte]
            exact ih vr1 vr2 hw hr

private theorem pickNextStage2Item_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (se : List Nat) :
    pickNextStage2Item (scaleCoreGraph lam cg) (scaleRunState lam r) se =
    pickNextStage2Item cg r se := by
  unfold pickNextStage2Item
  have hib :
      ((scaleRunState lam r).intBufs.filterMap (fun b =>
        if !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) then
          let rk := match (scaleCoreGraph lam cg).edges.find? (fun ce => decide (ce.edgeId = b.edgeId)) with
            | some ce => coreEdgeStage2Rank (scaleCoreGraph lam cg) ce | none => 0
          some ((rk, 1), Stage2Choice.intBuf b.edgeId)
        else none)) =
      (r.intBufs.filterMap (fun b =>
        if !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) then
          let rk := match cg.edges.find? (fun ce => decide (ce.edgeId = b.edgeId)) with
            | some ce => coreEdgeStage2Rank cg ce | none => 0
          some ((rk, 1), Stage2Choice.intBuf b.edgeId)
        else none)) := by
    have hfind : ∀ eid : Nat,
        ((scaleCoreGraph lam cg).edges.find? (fun ce => decide (ce.edgeId = eid))) =
        (cg.edges.find? (fun ce => decide (ce.edgeId = eid))).map (scaleCoreEdge lam) := by
      intro eid; dsimp only [scaleCoreGraph]
      induction cg.edges with
      | nil => rfl
      | cons e es ih =>
        simp only [List.map_cons, List.find?_cons]
        have hd : decide ((scaleCoreEdge lam e).edgeId = eid) = decide (e.edgeId = eid) := rfl
        rw [hd]
        cases decide (e.edgeId = eid) with
        | true => rfl
        | false => exact ih
    dsimp only [scaleRunState]
    induction r.intBufs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]
      have hq : decide ((scaleIntBuf lam b).q > 0) = decide (b.q > 0) := by
        dsimp only [scaleIntBuf]
        by_cases h : b.q > 0
        · simp [h, (rat_mul_gt_zero_iff hlam).mpr h]
        · have h' : ¬ (lam * b.q > 0) := fun hp => h ((rat_mul_gt_zero_iff hlam).mp hp)
          simp [h, h']
      have heid : (scaleIntBuf lam b).edgeId = b.edgeId := rfl
      have hdt : (scaleIntBuf lam b).availDt = b.availDt := rfl
      rw [hq, heid, hdt]
      by_cases hcond : (!se.contains b.edgeId && decide (b.q > 0) && decide (b.availDt > 0)) = true
      · simp only [hcond, ↓reduceIte, hfind]
        cases cg.edges.find? (fun ce => decide (ce.edgeId = b.edgeId)) with
        | none => rfl
        | some ce => simp only [Option.map_some, coreEdgeStage2Rank_scale]
      · rw [ite_eq_right hcond, ite_eq_right hcond]
  have hout :
      ((scaleRunState lam r).outChannels.filterMap (fun c =>
        if !c.closed && !c.steppedThisTick && decide (c.q > 0) then
          if decide (c.effB = .infinite) then
            some ((coreNodeStage2Rank (scaleCoreGraph lam cg) c.nodeId, 0), Stage2Choice.outCh c.channelId)
          else if decide (c.availDt > 0) && decide (c.effB ≠ .finite 0) then
            some ((coreNodeStage2Rank (scaleCoreGraph lam cg) c.nodeId, 2), Stage2Choice.outCh c.channelId)
          else none
        else none)) =
      (r.outChannels.filterMap (fun c =>
        if !c.closed && !c.steppedThisTick && decide (c.q > 0) then
          if decide (c.effB = .infinite) then
            some ((coreNodeStage2Rank cg c.nodeId, 0), Stage2Choice.outCh c.channelId)
          else if decide (c.availDt > 0) && decide (c.effB ≠ .finite 0) then
            some ((coreNodeStage2Rank cg c.nodeId, 2), Stage2Choice.outCh c.channelId)
          else none
        else none)) := by
    dsimp only [scaleRunState]
    induction r.outChannels with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]
      have hq : decide ((scaleOutCh lam c).q > 0) = decide (c.q > 0) := by
        dsimp only [scaleOutCh]
        by_cases h : c.q > 0
        · simp [h, (rat_mul_gt_zero_iff hlam).mpr h]
        · have h' : ¬ (lam * c.q > 0) := fun hp => h ((rat_mul_gt_zero_iff hlam).mp hp)
          simp [h, h']
      have hinf_gen : ∀ b : Bandwidth Rat, decide (b.scale lam = .infinite) = decide (b = .infinite) := by
        intro b; cases b <;> simp [bwScale_inf, bwScale_finite]
      have hnz_gen : ∀ b : Bandwidth Rat, decide (b.scale lam ≠ .finite 0) = decide (b ≠ .finite 0) := by
        intro b; cases b with
        | infinite => simp [bwScale_inf]
        | finite v => simp [bwScale_finite, rat_mul_eq_zero_iff hlam]
      have hinf : decide ((scaleOutCh lam c).effB = .infinite) = decide (c.effB = .infinite) := hinf_gen c.effB
      have hnz : decide ((scaleOutCh lam c).effB ≠ .finite 0) = decide (c.effB ≠ .finite 0) := hnz_gen c.effB
      have hcl : (scaleOutCh lam c).closed = c.closed := rfl
      have hst : (scaleOutCh lam c).steppedThisTick = c.steppedThisTick := rfl
      have hnid : (scaleOutCh lam c).nodeId = c.nodeId := rfl
      have hcid : (scaleOutCh lam c).channelId = c.channelId := rfl
      have hdt : (scaleOutCh lam c).availDt = c.availDt := rfl
      rw [hcl, hst, hq, hinf, hnz, hnid, hcid, hdt, coreNodeStage2Rank_scale]
  have hcat : (scaleRunState lam r).intBufs.filterMap (fun b =>
        if !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) then
          let rk := match (scaleCoreGraph lam cg).edges.find? (fun ce => decide (ce.edgeId = b.edgeId)) with
            | some ce => coreEdgeStage2Rank (scaleCoreGraph lam cg) ce | none => 0
          some ((rk, 1), Stage2Choice.intBuf b.edgeId)
        else none) ++
      (scaleRunState lam r).outChannels.filterMap (fun c =>
        if !c.closed && !c.steppedThisTick && decide (c.q > 0) then
          if decide (c.effB = .infinite) then
            some ((coreNodeStage2Rank (scaleCoreGraph lam cg) c.nodeId, 0), Stage2Choice.outCh c.channelId)
          else if decide (c.availDt > 0) && decide (c.effB ≠ .finite 0) then
            some ((coreNodeStage2Rank (scaleCoreGraph lam cg) c.nodeId, 2), Stage2Choice.outCh c.channelId)
          else none
        else none) =
      r.intBufs.filterMap (fun b =>
        if !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) then
          let rk := match cg.edges.find? (fun ce => decide (ce.edgeId = b.edgeId)) with
            | some ce => coreEdgeStage2Rank cg ce | none => 0
          some ((rk, 1), Stage2Choice.intBuf b.edgeId)
        else none) ++
      r.outChannels.filterMap (fun c =>
        if !c.closed && !c.steppedThisTick && decide (c.q > 0) then
          if decide (c.effB = .infinite) then
            some ((coreNodeStage2Rank cg c.nodeId, 0), Stage2Choice.outCh c.channelId)
          else if decide (c.availDt > 0) && decide (c.effB ≠ .finite 0) then
            some ((coreNodeStage2Rank cg c.nodeId, 2), Stage2Choice.outCh c.channelId)
          else none
        else none) := by rw [hib, hout]
  exact congrArg (fun (xs : List ((Nat × Nat) × Stage2Choice)) => match xs with
    | [] => none
    | first :: rest => some (rest.foldl (fun (best cur : (Nat × Nat) × Stage2Choice) => if stage2KeyLt cur.1 best.1 then cur else best) first).2) hcat

private theorem vrRunStage2Wave_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam) (tickDt : Rat)
    (wf : Nat) :
    ∀ (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
      (se : List Nat) (fl : Nat),
      vr2.world = vr1.world → vr2.run = scaleRunState lam vr1.run →
      let r1 := vrRunStage2Wave clex adp1 cfg vr1 tickDt se fl wf
      let r2 := vrRunStage2Wave clex adp2 cfg vr2 tickDt se fl wf
      r2.1.world = r1.1.world ∧ r2.1.run = scaleRunState lam r1.1.run ∧ r2.2.1 = r1.2.1 ∧ r2.2.2 = r1.2.2 := by
  induction wf with
  | zero => intro vr1 vr2 se fl hw hr; exact ⟨hw, hr, rfl, rfl⟩
  | succ wf ih =>
    intro vr1 vr2 se fl hw hr
    dsimp only
    unfold vrRunStage2Wave
    by_cases hfl : fl = 0
    · rw [ite_eq_left hfl, ite_eq_left hfl]; exact ⟨hw, hr, rfl, rfl⟩
    · rw [ite_eq_right hfl, ite_eq_right hfl]
      have hpick : pickNextStage2Item (scaleCoreGraph lam cg) vr2.run se = pickNextStage2Item cg vr1.run se := by
        rw [hr]; exact pickNextStage2Item_scale lam hlam cg vr1.run se
      rw [hpick]
      cases pickNextStage2Item cg vr1.run se with
      | none => exact ⟨hw, hr, rfl, rfl⟩
      | some choice =>
        cases choice with
        | intBuf eid =>
          dsimp only
          by_cases hzero : tickDt ≤ 0
          · rw [ite_eq_left hzero, ite_eq_left hzero]; exact ⟨hw, hr, rfl, rfl⟩
          · rw [ite_eq_right hzero, ite_eq_right hzero]
            have hst := vrStepOneIntBuf_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr eid
            have hcas := vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim tickDt (some (eid :: se)) fl _ _ hst.1 hst.2
            dsimp only at hcas
            rw [hcas.2.2]
            exact ih _ _ (eid :: se) _ hcas.1 hcas.2.1
        | outCh cid =>
          dsimp only
          have hfind : (vr2.run.outChannels.find? (fun c => decide (c.channelId = cid) && !c.closed)) =
                       (vr1.run.outChannels.find? (fun c => decide (c.channelId = cid) && !c.closed)).map (scaleOutCh lam) := by
            rw [hr]; dsimp only [scaleRunState]
            induction vr1.run.outChannels with
            | nil => rfl
            | cons c cs ihc =>
              simp only [List.map_cons, List.find?_cons]
              have hd : (decide ((scaleOutCh lam c).channelId = cid) && !(scaleOutCh lam c).closed) =
                        (decide (c.channelId = cid) && !c.closed) := rfl
              rw [hd]
              cases (decide (c.channelId = cid) && !c.closed) with
              | true => rfl
              | false => exact ihc
          rw [hfind]
          cases vr1.run.outChannels.find? (fun c => decide (c.channelId = cid) && !c.closed) with
          | none =>
            simp only [Option.map_none]
            have hset := vrSettleOutChAt_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr cid 0 false false 0
            have hcas := vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim tickDt (some se) (fl - 1) _ _ hset.1 hset.2
            dsimp only at hcas
            rw [hcas.2.2]
            exact ih _ _ se _ hcas.1 hcas.2.1
          | some ch =>
            simp only [Option.map_some, scaleOutCh]
            have hset := vrSettleOutChAt_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr cid ch.availDt false false ch.availDt
            have hcas := vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim tickDt (some se) (fl - 1) _ _ hset.1 hset.2
            dsimp only at hcas
            rw [hcas.2.2]
            exact ih _ _ se _ hcas.1 hcas.2.1

private theorem vrFlushPersistentUnhandled_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrFlushPersistentUnhandled adp2 vr2).world = (vrFlushPersistentUnhandled adp1 vr1).world ∧
    (vrFlushPersistentUnhandled adp2 vr2).run = scaleRunState lam (vrFlushPersistentUnhandled adp1 vr1).run := by
  unfold vrFlushPersistentUnhandled; dsimp only; rw [hw, hr]; dsimp only [scaleRunState]
  have hf := foldl_worldList_scale (scaleUnhandledCh lam)
    (flushUnhandledStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
    (flushUnhandledStep adp2 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
    (fun wA accA u => by
      dsimp only [flushUnhandledStep, scaleUnhandledCh]
      rw [decide_rat_mul_gt_zero hlam]
      cases (!u.closed && decide (u.pendingAmt > (0 : Rat))) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_singleton, scaleUnhandledCh]
      | true =>
        simp only [↓reduceIte]
        have hst := hdim.2.2.1 wA
          { channel := mkCh vr1.run.contextId vr1.run.runId u.channelId, direction := .out, measureId := u.measureId
          , conceptId := none, params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
          , locus := u.locus, sourceTag := vr1.run.sourceTag }
        rw [bwScale_finite] at hst
        cases h1 : adp1.stepChannel wA
          { channel := mkCh vr1.run.contextId vr1.run.runId u.channelId, direction := .out, measureId := u.measureId
          , conceptId := none, params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
          , locus := u.locus, sourceTag := vr1.run.sourceTag } with
        | mk w1 rep =>
          simp only [h1] at hst
          exact Prod.ext (by change (adp2.stepChannel wA _).1 = (adp1.stepChannel wA _).1; rw [hst, h1])
            (by simp [List.map_append, scaleUnhandledCh, Rat.mul_zero]))
    vr1.run.unhandledChs vr1.world []
  simp only [List.map_nil] at hf
  rw [hf]; exact ⟨rfl, rfl⟩

private theorem vrEmitMaxActDiag_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (se : List Nat) (ff : Nat)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrEmitMaxActDiag adp2 cfg se ff vr2).1.world = (vrEmitMaxActDiag adp1 cfg se ff vr1).1.world ∧
    (vrEmitMaxActDiag adp2 cfg se ff vr2).1.run = scaleRunState lam (vrEmitMaxActDiag adp1 cfg se ff vr1).1.run ∧
    (vrEmitMaxActDiag adp2 cfg se ff vr2).2 = (vrEmitMaxActDiag adp1 cfg se ff vr1).2 := by
  have h1 : vr2.run.pendingTokens.isEmpty = vr1.run.pendingTokens.isEmpty := by
    rw [hr]; dsimp only [scaleRunState]; cases vr1.run.pendingTokens <;> rfl
  have h2 : hasReadyLifNode (scaleCoreGraph lam cg) vr2.run = hasReadyLifNode cg vr1.run := by
    rw [hr]; exact hasReadyLifNode_scale lam hlam cg vr1.run
  have h3 : vr2.run.intBufs.any (fun b => !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0)) =
            vr1.run.intBufs.any (fun b => !(se.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0)) := by
    rw [hr]; dsimp only [scaleRunState]
    induction vr1.run.intBufs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.any_cons, scaleIntBuf, ih]
      by_cases h : b.q > 0
      · simp [h, (rat_mul_pos_iff hlam).mpr h]
      · have h' : ¬ (lam * b.q > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
        simp [h, h']
  have h4 : vr2.run.outChannels.any (fun c => !c.closed && !c.steppedThisTick && decide (c.q > 0) &&
              (decide (c.effB = .infinite) || (decide (c.availDt > 0) && decide (c.effB ≠ .finite 0)))) =
            vr1.run.outChannels.any (fun c => !c.closed && !c.steppedThisTick && decide (c.q > 0) &&
              (decide (c.effB = .infinite) || (decide (c.availDt > 0) && decide (c.effB ≠ .finite 0)))) := by
    rw [hr]; dsimp only [scaleRunState]
    induction vr1.run.outChannels with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.any_cons, scaleOutCh, ih]
      have hq : decide (lam * c.q > 0) = decide (c.q > 0) := by
        by_cases h : c.q > 0
        · simp [h, (rat_mul_pos_iff hlam).mpr h]
        · have h' : ¬ (lam * c.q > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
          simp [h, h']
      have hinf : decide (c.effB.scale lam = .infinite) = decide (c.effB = .infinite) := by
        cases c.effB <;> simp [bwScale_inf, bwScale_finite]
      have hnz : decide (c.effB.scale lam ≠ .finite 0) = decide (c.effB ≠ .finite 0) := by
        cases c.effB with
        | infinite => simp [bwScale_inf]
        | finite b => simp [bwScale_finite, rat_mul_eq_zero_iff hlam]
      rw [hq, hinf, hnz]
  unfold vrEmitMaxActDiag hasUnfinishedWork
  dsimp only
  rw [h1, h2, h3, h4]
  split
  · dsimp only; rw [hw, hr]
    exact ⟨(hdim.2.2.2.2 vr1.world { code := .activationLimitHit, channel := none, reported := cfg.maxActivationsPerStep, clamped := cfg.maxActivationsPerStep }).2 (Or.inl rfl), rfl, rfl⟩
  · exact ⟨hw, hr, rfl⟩

private theorem vrCloseDrainedChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dt : Rat) (hl : Bool)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrCloseDrainedChannels adp2 vr2 dt hl).world = (vrCloseDrainedChannels adp1 vr1 dt hl).world ∧
    (vrCloseDrainedChannels adp2 vr2 dt hl).run = scaleRunState lam (vrCloseDrainedChannels adp1 vr1 dt hl).run := by
  unfold vrCloseDrainedChannels
  have hAnyIn : ∀ r : RunState nM nC nCV Locus, (r.inChannels.map (scaleInCh lam)).any (fun c => !c.closed) = r.inChannels.any (fun c => !c.closed) := by
    intro r; induction r.inChannels with | nil => rfl | cons c cs ih => simp only [List.map_cons, List.any_cons, scaleInCh, ih]
  have hAnyOut : ∀ r : RunState nM nC nCV Locus, (r.outChannels.map (scaleOutCh lam)).any (fun c => !c.closed) = r.outChannels.any (fun c => !c.closed) := by
    intro r; induction r.outChannels with | nil => rfl | cons c cs ih => simp only [List.map_cons, List.any_cons, scaleOutCh, ih]
  have hAnyBuf : ∀ r : RunState nM nC nCV Locus, (r.intBufs.map (scaleIntBuf lam)).any (fun b => decide (b.q > 0)) = r.intBufs.any (fun b => decide (b.q > 0)) := by
    intro r; induction r.intBufs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.any_cons, scaleIntBuf, ih]
      by_cases h : b.q > 0
      · simp [h, (rat_mul_pos_iff hlam).mpr h]
      · have h' : ¬ (lam * b.q > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
        simp [h, h']
  have hAnyOutQ : ∀ r : RunState nM nC nCV Locus, (r.outChannels.map (scaleOutCh lam)).any (fun c => !c.closed && decide (c.q > 0)) = r.outChannels.any (fun c => !c.closed && decide (c.q > 0)) := by
    intro r; induction r.outChannels with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.any_cons, scaleOutCh, ih]
      by_cases h : c.q > 0
      · simp [h, (rat_mul_pos_iff hlam).mpr h]
      · have h' : ¬ (lam * c.q > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
        simp [h, h']
  have hAnyLeak : ∀ r : RunState nM nC nCV Locus,
      (List.finRange nCV).any (fun v => match (scaleCoreGraph lam cg).nodes v with | .lif _ _ gamma => decide (gamma > 0 ∧ (scaleRunState lam r).nodeAcc v > 0) | _ => false) =
      (List.finRange nCV).any (fun v => match cg.nodes v with | .lif _ _ gamma => decide (gamma > 0 ∧ r.nodeAcc v > 0) | _ => false) := by
    intro r; apply list_any_congr; intro v _
    dsimp only [scaleCoreGraph, scaleRunState]
    cases cg.nodes v with
    | router _ => rfl
    | worldOut _ _ _ _ => rfl
    | lif _ _ gm =>
      simp only [scaleCoreNode]
      by_cases h : gm > 0 ∧ r.nodeAcc v > 0
      · simp [h.1, h.2, (rat_mul_pos_iff hlam).mpr h.2]
      · have h' : ¬ (gm > 0 ∧ lam * r.nodeAcc v > 0) := fun hh => h ⟨hh.1, (rat_mul_pos_iff hlam).mp hh.2⟩
        simp [h, h']
  have hPend : ∀ r : RunState nM nC nCV Locus, (r.pendingTokens.map (scaleToken lam)).isEmpty = r.pendingTokens.isEmpty := by
    intro r; cases r.pendingTokens <;> rfl
  have htoClose : ∀ (cs : List (OutChState nM nC nCV Locus)) (canFeed truncUp : Bool),
      ((cs.map (scaleOutCh lam)).filterMap (fun c =>
        if !c.closed ∧ c.q = 0 ∧ (!canFeed || (decide (dt > 0) && !c.fedThisTick && !truncUp))
        then some c.channelId else none)) =
      (cs.filterMap (fun c =>
        if !c.closed ∧ c.q = 0 ∧ (!canFeed || (decide (dt > 0) && !c.fedThisTick && !truncUp))
        then some c.channelId else none)) := by
    intro cs canFeed truncUp
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]
      dsimp only [scaleOutCh]
      simp only [rat_mul_eq_zero_iff hlam]
  have hfoldSettle : ∀ (ids : List Nat) (a1 : VerifiedRun cg W Locus) (a2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
      a2.world = a1.world → a2.run = scaleRunState lam a1.run →
      (ids.foldl (fun cur cid => vrSettleOutChAt adp2 cur cid 0 true) a2).world =
        (ids.foldl (fun cur cid => vrSettleOutChAt adp1 cur cid 0 true) a1).world ∧
      (ids.foldl (fun cur cid => vrSettleOutChAt adp2 cur cid 0 true) a2).run =
        scaleRunState lam (ids.foldl (fun cur cid => vrSettleOutChAt adp1 cur cid 0 true) a1).run := by
    intro ids; induction ids with
    | nil => intro a1 a2 hw0 hr0; exact ⟨hw0, hr0⟩
    | cons cid ids ih =>
      intro a1 a2 hw0 hr0; simp only [List.foldl_cons]
      have hs := vrSettleOutChAt_scale adp1 adp2 lam hlam hdim a1 a2 hw0 hr0 cid 0 true false 0
      exact ih _ _ hs.1 hs.2
  have hids_eq :
      (vr2.run.outChannels.filterMap (fun c =>
        if !c.closed ∧ c.q = 0 ∧ (!(vr2.run.inChannels.any (fun c => !c.closed) || vr2.run.intBufs.any (fun b => decide (b.q > 0)) ||
            vr2.run.outChannels.any (fun c => !c.closed && decide (c.q > 0)) || (hl || !vr2.run.pendingTokens.isEmpty || hasReadyLifNode (scaleCoreGraph lam cg) vr2.run)) ||
            (decide (dt > 0) && !c.fedThisTick && !(hl || !vr2.run.pendingTokens.isEmpty || hasReadyLifNode (scaleCoreGraph lam cg) vr2.run)))
        then some c.channelId else none)) =
      (vr1.run.outChannels.filterMap (fun c =>
        if !c.closed ∧ c.q = 0 ∧ (!(vr1.run.inChannels.any (fun c => !c.closed) || vr1.run.intBufs.any (fun b => decide (b.q > 0)) ||
            vr1.run.outChannels.any (fun c => !c.closed && decide (c.q > 0)) || (hl || !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run)) ||
            (decide (dt > 0) && !c.fedThisTick && !(hl || !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run)))
        then some c.channelId else none)) := by
    rw [hr, hasReadyLifNode_scale lam hlam]
    simp only [scaleRunState, hAnyIn, hAnyBuf, hAnyOutQ, hPend]
    exact htoClose vr1.run.outChannels _ _
  let ids0 : List Nat := vr1.run.outChannels.filterMap (fun c =>
    if !c.closed ∧ c.q = 0 ∧ (!(vr1.run.inChannels.any (fun c => !c.closed) || vr1.run.intBufs.any (fun b => decide (b.q > 0)) ||
        vr1.run.outChannels.any (fun c => !c.closed && decide (c.q > 0)) || (hl || !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run)) ||
        (decide (dt > 0) && !c.fedThisTick && !(hl || !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run)))
    then some c.channelId else none)
  dsimp only
  rw [hids_eq]
  have hs1 := hfoldSettle ids0 vr1 vr2 hw hr
  let r1_1 := ids0.foldl (fun cur cid => vrSettleOutChAt adp1 cur cid 0 true) vr1
  rw [hs1.1, hs1.2, hasReadyLifNode_scale lam hlam]
  have hclose_pair : ∀ (anyS1 anyS2 tr1 tr2 : Bool), anyS2 = anyS1 → tr2 = tr1 →
      let f2 := (scaleRunState lam r1_1.run).unhandledChs.foldl
        (closeUnhandledStep adp2 r1_1.run.contextId (scaleRunState lam r1_1.run).runId (scaleRunState lam r1_1.run).sourceTag anyS2 (decide (dt > 0)) tr2) (r1_1.world, [])
      let f1 := r1_1.run.unhandledChs.foldl
        (closeUnhandledStep adp1 r1_1.run.contextId r1_1.run.runId r1_1.run.sourceTag anyS1 (decide (dt > 0)) tr1) (r1_1.world, [])
      f2.1 = f1.1 ∧
      { scaleRunState lam r1_1.run with unhandledChs := f2.2 } =
        scaleRunState lam { r1_1.run with unhandledChs := f1.2 } := by
    intro anyS1 anyS2 tr1 tr2 hS hT; subst anyS2; subst tr2
    have hfc := foldl_worldList_scale (scaleUnhandledCh lam)
      (closeUnhandledStep adp1 r1_1.run.contextId r1_1.run.runId r1_1.run.sourceTag anyS1 (decide (dt > 0)) tr1)
      (closeUnhandledStep adp2 r1_1.run.contextId r1_1.run.runId r1_1.run.sourceTag anyS1 (decide (dt > 0)) tr1)
      (fun wA accA u => by
        dsimp only [closeUnhandledStep, scaleUnhandledCh]
        split
        · simp only [hdim.2.2.2.1, List.map_append, List.map_singleton, scaleUnhandledCh]
        · simp only [List.map_append, List.map_singleton, scaleUnhandledCh])
      r1_1.run.unhandledChs r1_1.world []
    simp only [List.map_nil] at hfc
    dsimp only [scaleRunState]
    refine ⟨by rw [hfc], ?_⟩
    congr 1; rw [hfc]
  apply hclose_pair
  · rw [show (scaleRunState lam r1_1.run).inChannels.any (fun c => !c.closed) = r1_1.run.inChannels.any (fun c => !c.closed) from hAnyIn r1_1.run,
        show (scaleRunState lam r1_1.run).outChannels.any (fun c => !c.closed) = r1_1.run.outChannels.any (fun c => !c.closed) from hAnyOut r1_1.run,
        show (scaleRunState lam r1_1.run).intBufs.any (fun b => decide (b.q > 0)) = r1_1.run.intBufs.any (fun b => decide (b.q > 0)) from hAnyBuf r1_1.run,
        show (scaleRunState lam r1_1.run).pendingTokens.isEmpty = r1_1.run.pendingTokens.isEmpty from hPend r1_1.run]
    congr 1
    apply list_any_congr; intro v _
    dsimp only [scaleCoreGraph]
    cases cg.nodes v with
    | router _ => rfl
    | worldOut _ _ _ _ => rfl
    | lif _ _ gm =>
      simp only [scaleCoreNode]
      apply decide_eq_decide.mpr
      change (gm > 0 ∧ lam * r1_1.run.nodeAcc v > 0) ↔ (gm > 0 ∧ r1_1.run.nodeAcc v > 0)
      exact ⟨fun hh => ⟨hh.1, (rat_mul_pos_iff hlam).mp hh.2⟩, fun hh => ⟨hh.1, (rat_mul_pos_iff hlam).mpr hh.2⟩⟩
  · rw [show (scaleRunState lam r1_1.run).pendingTokens.isEmpty = r1_1.run.pendingTokens.isEmpty from hPend r1_1.run]

private theorem vrCheckTerminationAndFlush_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrCheckTerminationAndFlush adp2 vr2).world = (vrCheckTerminationAndFlush adp1 vr1).world ∧
    (vrCheckTerminationAndFlush adp2 vr2).run = scaleRunState lam (vrCheckTerminationAndFlush adp1 vr1).run := by
  have hkeep_eq :
      (decide (vr2.run.status = .cancelled) || vr2.run.inChannels.any (fun c => !c.closed) ||
       vr2.run.outChannels.any (fun c => !c.closed) || vr2.run.unhandledChs.any (fun c => !c.closed) ||
       vr2.run.intBufs.any (fun b => decide (b.q > 0)) || !vr2.run.pendingTokens.isEmpty ||
       hasReadyLifNode (scaleCoreGraph lam cg) vr2.run ||
       (List.finRange nCV).any (fun v => match (scaleCoreGraph lam cg).nodes v with | .lif _ _ gamma => decide (gamma > 0 ∧ vr2.run.nodeAcc v > 0) | _ => false)) =
      (decide (vr1.run.status = .cancelled) || vr1.run.inChannels.any (fun c => !c.closed) ||
       vr1.run.outChannels.any (fun c => !c.closed) || vr1.run.unhandledChs.any (fun c => !c.closed) ||
       vr1.run.intBufs.any (fun b => decide (b.q > 0)) || !vr1.run.pendingTokens.isEmpty ||
       hasReadyLifNode cg vr1.run ||
       (List.finRange nCV).any (fun v => match cg.nodes v with | .lif _ _ gamma => decide (gamma > 0 ∧ vr1.run.nodeAcc v > 0) | _ => false)) := by
    rw [hr, hasReadyLifNode_scale lam hlam]
    congr 1
    · dsimp only [scaleRunState]
      have h1 : (vr1.run.inChannels.map (scaleInCh lam)).any (fun c => !c.closed) = vr1.run.inChannels.any (fun c => !c.closed) := by
        induction vr1.run.inChannels with | nil => rfl | cons c cs ih => simp only [List.map_cons, List.any_cons, scaleInCh, ih]
      have h2 : (vr1.run.outChannels.map (scaleOutCh lam)).any (fun c => !c.closed) = vr1.run.outChannels.any (fun c => !c.closed) := by
        induction vr1.run.outChannels with | nil => rfl | cons c cs ih => simp only [List.map_cons, List.any_cons, scaleOutCh, ih]
      have h3 : (vr1.run.unhandledChs.map (scaleUnhandledCh lam)).any (fun c => !c.closed) = vr1.run.unhandledChs.any (fun c => !c.closed) := by
        induction vr1.run.unhandledChs with | nil => rfl | cons c cs ih => simp only [List.map_cons, List.any_cons, scaleUnhandledCh, ih]
      have h4 : (vr1.run.intBufs.map (scaleIntBuf lam)).any (fun b => decide (b.q > 0)) = vr1.run.intBufs.any (fun b => decide (b.q > 0)) := by
        induction vr1.run.intBufs with
        | nil => rfl
        | cons b bs ih =>
          simp only [List.map_cons, List.any_cons, scaleIntBuf, ih]
          by_cases h : b.q > 0
          · simp [h, (rat_mul_pos_iff hlam).mpr h]
          · have h' : ¬ (lam * b.q > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
            simp [h, h']
      have h5 : (vr1.run.pendingTokens.map (scaleToken lam)).isEmpty = vr1.run.pendingTokens.isEmpty := by
        cases vr1.run.pendingTokens <;> rfl
      rw [h1, h2, h3, h4, h5]
      rfl
    · apply list_any_congr; intro v _
      dsimp only [scaleCoreGraph, scaleRunState]; cases cg.nodes v with
      | router _ => rfl | worldOut _ _ _ _ => rfl
      | lif _ _ gm =>
        simp only [scaleCoreNode]
        by_cases h : gm > 0 ∧ vr1.run.nodeAcc v > 0
        · simp [h.1, h.2, (rat_mul_pos_iff hlam).mpr h.2]
        · have h' : ¬ (gm > 0 ∧ lam * vr1.run.nodeAcc v > 0) := fun hh => h ⟨hh.1, (rat_mul_pos_iff hlam).mp hh.2⟩
          simp [h, h']
  have hkeep_true : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus),
      (decide (vr0.run.status = .cancelled) || vr0.run.inChannels.any (fun c => !c.closed) ||
       vr0.run.outChannels.any (fun c => !c.closed) || vr0.run.unhandledChs.any (fun c => !c.closed) ||
       vr0.run.intBufs.any (fun b => decide (b.q > 0)) || !vr0.run.pendingTokens.isEmpty ||
       hasReadyLifNode cg0 vr0.run ||
       (List.finRange nCV).any (fun v => match cg0.nodes v with | .lif _ _ gamma => decide (gamma > 0 ∧ vr0.run.nodeAcc v > 0) | _ => false)) = true →
      vrCheckTerminationAndFlush adp0 vr0 = vr0 := by
    intro cg0 adp0 vr0 ht; unfold vrCheckTerminationAndFlush; dsimp only; split
    · rfl
    · rename_i hneg
      exfalso; apply hneg
      rw [← ht]
      congr 1
  have hkeep_false : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus),
      ¬ ((decide (vr0.run.status = .cancelled) || vr0.run.inChannels.any (fun c => !c.closed) ||
          vr0.run.outChannels.any (fun c => !c.closed) || vr0.run.unhandledChs.any (fun c => !c.closed) ||
          vr0.run.intBufs.any (fun b => decide (b.q > 0)) || !vr0.run.pendingTokens.isEmpty ||
          hasReadyLifNode cg0 vr0.run ||
          (List.finRange nCV).any (fun v => match cg0.nodes v with | .lif _ _ gamma => decide (gamma > 0 ∧ vr0.run.nodeAcc v > 0) | _ => false)) = true) →
      let vrF := (List.finRange nCV).foldl (fun cur v => if cur.run.nodeAcc v > 0 then vrLeakNode adp0 cur v (cur.run.nodeAcc v) 0 false else cur) vr0
      (vrCheckTerminationAndFlush adp0 vr0).world = vrF.world ∧
      (vrCheckTerminationAndFlush adp0 vr0).run = { vrF.run with status := .finished } := by
    intro cg0 adp0 vr0 hf; unfold vrCheckTerminationAndFlush; dsimp only; split
    · rename_i hpos
      exfalso; apply hf
      rw [← hpos]
      congr 1
    · exact ⟨rfl, rfl⟩
  by_cases hk : (decide (vr1.run.status = .cancelled) || vr1.run.inChannels.any (fun c => !c.closed) ||
       vr1.run.outChannels.any (fun c => !c.closed) || vr1.run.unhandledChs.any (fun c => !c.closed) ||
       vr1.run.intBufs.any (fun b => decide (b.q > 0)) || !vr1.run.pendingTokens.isEmpty ||
       hasReadyLifNode cg vr1.run ||
       (List.finRange nCV).any (fun v => match cg.nodes v with | .lif _ _ gamma => decide (gamma > 0 ∧ vr1.run.nodeAcc v > 0) | _ => false)) = true
  · rw [hkeep_true adp1 vr1 hk, hkeep_true adp2 vr2 (hkeep_eq.trans hk)]
    exact ⟨hw, hr⟩
  · have hk2 : ¬ (_ = true) := fun hh => hk (hkeep_eq.symm.trans hh)
    have hp1 := hkeep_false adp1 vr1 hk
    have hp2 := hkeep_false adp2 vr2 hk2
    rw [hp1.1, hp1.2, hp2.1, hp2.2]
    have hfold : ∀ (vs : List (Fin nCV)) (a1 : VerifiedRun cg W Locus) (a2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
        a2.world = a1.world → a2.run = scaleRunState lam a1.run →
        (vs.foldl (fun cur v => if cur.run.nodeAcc v > 0 then vrLeakNode adp2 cur v (cur.run.nodeAcc v) 0 false else cur) a2).world =
          (vs.foldl (fun cur v => if cur.run.nodeAcc v > 0 then vrLeakNode adp1 cur v (cur.run.nodeAcc v) 0 false else cur) a1).world ∧
        (vs.foldl (fun cur v => if cur.run.nodeAcc v > 0 then vrLeakNode adp2 cur v (cur.run.nodeAcc v) 0 false else cur) a2).run =
          scaleRunState lam (vs.foldl (fun cur v => if cur.run.nodeAcc v > 0 then vrLeakNode adp1 cur v (cur.run.nodeAcc v) 0 false else cur) a1).run := by
      intro vs; induction vs with
      | nil => intro a1 a2 hw0 hr0; exact ⟨hw0, hr0⟩
      | cons v vs ih =>
        intro a1 a2 hw0 hr0; simp only [List.foldl_cons]
        have hacc : a2.run.nodeAcc v = lam * a1.run.nodeAcc v := by rw [hr0]; rfl
        rw [hacc]
        by_cases hgt : a1.run.nodeAcc v > 0
        · simp only [hgt, (rat_mul_pos_iff hlam).mpr hgt, ↓reduceIte]
          have hlk := vrLeakNode_scale adp1 adp2 lam hlam hdim a1 a2 hw0 hr0 v (a1.run.nodeAcc v) 0 false
          exact ih _ _ hlk.1 hlk.2
        · have hgt' : ¬ (lam * a1.run.nodeAcc v > 0) := fun hp => hgt ((rat_mul_pos_iff hlam).mp hp)
          simp only [hgt, hgt', ↓reduceIte]
          exact ih a1 a2 hw0 hr0
    have hf := hfold (List.finRange nCV) vr1 vr2 hw hr
    refine ⟨hf.1, ?_⟩
    dsimp only; rw [hf.2]; rfl

private theorem vrResetTickFlags_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (dt : Rat)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrResetTickFlags vr2 dt).world = (vrResetTickFlags vr1 dt).world ∧
    (vrResetTickFlags vr2 dt).run = scaleRunState lam (vrResetTickFlags vr1 dt).run := by
  unfold vrResetTickFlags; dsimp only; rw [hw, hr]
  refine ⟨rfl, ?_⟩
  simp only [scaleRunState]
  have h1 : (vr1.run.intBufs.map (scaleIntBuf lam)).map (fun b => { b with arrivals := [], availDt := if decide (b.q > 0) then dt else 0 }) =
            (vr1.run.intBufs.map (fun b => { b with arrivals := [], availDt := if decide (b.q > 0) then dt else 0 })).map (scaleIntBuf lam) := by
    rw [List.map_map, List.map_map]; apply List.map_congr_left; intro b _
    dsimp only [Function.comp, scaleIntBuf]
    by_cases h : b.q > 0
    · simp [h, (rat_mul_pos_iff hlam).mpr h]
    · have h' : ¬ (lam * b.q > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
      simp [h, h']
  have h2 : (vr1.run.outChannels.map (scaleOutCh lam)).map (fun c => { c with fedThisTick := false, steppedThisTick := false, activeSpan := 0, arrivals := [], availDt := if !c.closed && decide (c.q > 0) then dt else 0 }) =
            (vr1.run.outChannels.map (fun c => { c with fedThisTick := false, steppedThisTick := false, activeSpan := 0, arrivals := [], availDt := if !c.closed && decide (c.q > 0) then dt else 0 })).map (scaleOutCh lam) := by
    rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
    dsimp only [Function.comp, scaleOutCh]
    by_cases h : c.q > 0
    · simp [h, (rat_mul_pos_iff hlam).mpr h]
    · have h' : ¬ (lam * c.q > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
      simp [h, h']
  have h3 : (vr1.run.unhandledChs.map (scaleUnhandledCh lam)).map (fun c => { c with fedThisTick := false, pendingAmt := 0, pendingDt := 0 }) =
            (vr1.run.unhandledChs.map (fun c => { c with fedThisTick := false, pendingAmt := 0, pendingDt := 0 })).map (scaleUnhandledCh lam) := by
    rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
    dsimp only [Function.comp, scaleUnhandledCh]; simp [Rat.mul_zero]
  have htok : (vr1.run.pendingTokens.map (scaleToken lam)).map (clampTokenToTick dt) =
      (vr1.run.pendingTokens.map (clampTokenToTick dt)).map (scaleToken lam) := by
    rw [List.map_map, List.map_map]
    rfl
  rw [h1, h2, h3, htok]

private theorem vrWakeOutChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dt : Rat)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrWakeOutChannels adp2 vr2 dt).world = (vrWakeOutChannels adp1 vr1 dt).world ∧
    (vrWakeOutChannels adp2 vr2 dt).run = scaleRunState lam (vrWakeOutChannels adp1 vr1 dt).run := by
  unfold vrWakeOutChannels
  have hids : (vr2.run.outChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)) =
              (vr1.run.outChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)) := by
    rw [hr]; dsimp only [scaleRunState]
    induction vr1.run.outChannels with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]
      rfl
  rw [hids]; clear hids
  generalize vr1.run.outChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none) = ids
  induction ids generalizing vr1 vr2 with
  | nil => exact ⟨hw, hr⟩
  | cons cid ids ih =>
    simp only [List.foldl_cons]
    have hs := vrSettleOutChAt_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr cid 0 false true dt
    exact ih _ _ hs.1 hs.2

/-! ## 7. Main Full-Engine M3 Unit-Rescaling Homogeneity Theorems -/

theorem engine_createRunCore_scale_homogeneous {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (lam : Rat) (w0 : W) (initLocus : Locus) (tag runId : Nat) :
    (createRunCore (scaleCoreGraph lam cg) w0 initLocus tag runId).world =
      (createRunCore cg w0 initLocus tag runId).world ∧
    (createRunCore (scaleCoreGraph lam cg) w0 initLocus tag runId).run =
      scaleRunState lam (createRunCore cg w0 initLocus tag runId).run := by
  unfold createRunCore scaleRunState
  refine ⟨rfl, ?_⟩
  dsimp only [List.map_nil]
  congr 1
  · funext _; exact (Rat.mul_zero lam).symm
  · funext _; exact (Rat.mul_zero lam).symm
  · funext _; unfold scaleLedger zeroLedger; simp [rat_fzero_eq, Rat.mul_zero]

theorem engine_wakeChannelCore_scale_homogeneous {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (lam : Rat)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) (ch : ChannelHandle) :
    (wakeChannelCore vr2 ch).world = (wakeChannelCore vr1 ch).world ∧
    (wakeChannelCore vr2 ch).run = scaleRunState lam (wakeChannelCore vr1 ch).run := by
  have hcond : (decide (vr2.run.status ≠ .active) || decide (ch.contextId ≠ vr2.run.contextId) || decide (ch.runId ≠ vr2.run.runId)) =
               (decide (vr1.run.status ≠ .active) || decide (ch.contextId ≠ vr1.run.contextId) || decide (ch.runId ≠ vr1.run.runId)) := by
    rw [hr]; rfl
  have hskip : ∀ {cg0 : CoreGraph nM nC nCV} (vr0 : VerifiedRun cg0 W Locus),
      (decide (vr0.run.status ≠ .active) || decide (ch.contextId ≠ vr0.run.contextId) || decide (ch.runId ≠ vr0.run.runId)) = true →
      wakeChannelCore vr0 ch = vr0 := by
    intro cg0 vr0 ht; unfold wakeChannelCore; rw [ite_eq_left ht]
  have hdo : ∀ {cg0 : CoreGraph nM nC nCV} (vr0 : VerifiedRun cg0 W Locus),
      ¬ ((decide (vr0.run.status ≠ .active) || decide (ch.contextId ≠ vr0.run.contextId) || decide (ch.runId ≠ vr0.run.runId)) = true) →
      (wakeChannelCore vr0 ch).world = vr0.world ∧
      (wakeChannelCore vr0 ch).run =
        { vr0.run with
            inChannels := vr0.run.inChannels.map (fun c => if c.channelId = ch.slotId ∧ !c.closed then { c with woken := true } else c)
          , outChannels := vr0.run.outChannels.map (fun c => if c.channelId = ch.slotId ∧ !c.closed then { c with woken := true } else c) } := by
    intro cg0 vr0 hf; unfold wakeChannelCore; rw [ite_eq_right hf]; exact ⟨rfl, rfl⟩
  by_cases hc : (decide (vr1.run.status ≠ .active) || decide (ch.contextId ≠ vr1.run.contextId) || decide (ch.runId ≠ vr1.run.runId)) = true
  · rw [hskip vr1 hc, hskip vr2 (hcond.trans hc)]; exact ⟨hw, hr⟩
  · have hc' : ¬ ((decide (vr2.run.status ≠ .active) || decide (ch.contextId ≠ vr2.run.contextId) || decide (ch.runId ≠ vr2.run.runId)) = true) :=
      fun hh => hc (hcond.symm.trans hh)
    have hp1 := hdo vr1 hc
    have hp2 := hdo vr2 hc'
    rw [hp1.1, hp1.2, hp2.1, hp2.2, hw, hr]
    refine ⟨rfl, ?_⟩
    simp only [scaleRunState]
    have h1 : (vr1.run.inChannels.map (scaleInCh lam)).map (fun c => if c.channelId = ch.slotId ∧ !c.closed then { c with woken := true } else c) =
              (vr1.run.inChannels.map (fun c => if c.channelId = ch.slotId ∧ !c.closed then { c with woken := true } else c)).map (scaleInCh lam) := by
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]
      cases hcl : c.closed <;> by_cases hid : c.channelId = ch.slotId <;> simp [hcl, hid, scaleInCh]
    have h2 : (vr1.run.outChannels.map (scaleOutCh lam)).map (fun c => if c.channelId = ch.slotId ∧ !c.closed then { c with woken := true } else c) =
              (vr1.run.outChannels.map (fun c => if c.channelId = ch.slotId ∧ !c.closed then { c with woken := true } else c)).map (scaleOutCh lam) := by
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]
      cases hcl : c.closed <;> by_cases hid : c.channelId = ch.slotId <;> simp [hcl, hid, scaleOutCh]
    rw [h1, h2]

theorem engine_cancelRunCore_scale_homogeneous {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (cancelRunCore (scaleCoreGraph lam cg) adp2 vr2).world =
      (cancelRunCore cg adp1 vr1).world ∧
    (cancelRunCore (scaleCoreGraph lam cg) adp2 vr2).run =
      scaleRunState lam (cancelRunCore cg adp1 vr1).run := by
  have hst_eq : vr2.run.status = vr1.run.status := by rw [hr]; rfl
  unfold cancelRunCore
  rw [hst_eq]
  by_cases hna : vr1.run.status ≠ .active
  · rw [ite_eq_left hna, ite_eq_left hna]; exact ⟨hw, hr⟩
  · rw [ite_eq_right hna, ite_eq_right hna]
    dsimp only; rw [hw, hr]; dsimp only [scaleRunState]
    have h1 := foldl_worldList_scale (scaleInCh lam)
      (cancelInStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (cancelInStep adp2 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (fun wA accA c => by
        dsimp only [cancelInStep, scaleInCh]
        cases hcl : c.closed <;> simp [hcl, hdim.2.2.2.1, List.map_append, scaleInCh])
      vr1.run.inChannels vr1.world []
    simp only [List.map_nil] at h1
    have h2 := foldl_worldList_scale (scaleOutCh lam)
      (cancelOutStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (cancelOutStep adp2 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (fun wA accA c => by
        dsimp only [cancelOutStep, scaleOutCh]
        cases hcl : c.closed <;> simp [hcl, hdim.2.2.2.1, List.map_append, scaleOutCh])
      vr1.run.outChannels (vr1.run.inChannels.foldl (cancelInStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag) (vr1.world, [])).1 []
    simp only [List.map_nil] at h2
    have h3 := foldl_worldList_scale (scaleUnhandledCh lam)
      (cancelUnhandledStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (cancelUnhandledStep adp2 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (fun wA accA u => by
        dsimp only [cancelUnhandledStep, scaleUnhandledCh]
        cases hcl : u.closed <;> simp [hcl, hdim.2.2.2.1, List.map_append, scaleUnhandledCh])
      vr1.run.unhandledChs (vr1.run.outChannels.foldl (cancelOutStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag) ((vr1.run.inChannels.foldl (cancelInStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag) (vr1.world, [])).1, [])).1 []
    simp only [List.map_nil] at h3
    rw [h1, h2, h3]; exact ⟨rfl, rfl⟩

/-- **Full-Engine Single-Step M3 Unit-Rescaling Homogeneity (`engine_stepRunCore_scale_homogeneous`)**:
    For ANY `clex`, ANY `cg`, ANY `AdapterScalePair adp1 adp2 lam` (`lam > 0`) — including BOTH
    the universal canonical rescaled adapter `scaleAdapter lam adp` AND same-adapter unbound
    `DimensionallySoundUnbound` + `ScaleInvariantMergeLoci` adapters — ANY `cfg` (both `FIXED` and
    `EXACT_SUBSTEP` modes), and ANY step duration `dTau`, executing `stepRunCore` on
    `scaleCoreGraph lam cg` from a `λ`-scaled state yields the **identically equal World** and the
    **identically equal `λ`-rescaled `RunState`**! -/
theorem engine_stepRunCore_scale_homogeneous {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) (dTau : Rat) :
    (stepRunCore clex (scaleCoreGraph lam cg) adp2 cfg vr2 dTau).world =
      (stepRunCore clex cg adp1 cfg vr1 dTau).world ∧
    (stepRunCore clex (scaleCoreGraph lam cg) adp2 cfg vr2 dTau).run =
      scaleRunState lam (stepRunCore clex cg adp1 cfg vr1 dTau).run := by
  unfold stepRunCore
  have hst : vr2.run.status = vr1.run.status := by rw [hr]; rfl
  rw [hst]
  by_cases hact : vr1.run.status ≠ .active
  · rw [ite_eq_left hact, ite_eq_left hact]; exact ⟨hw, hr⟩
  · rw [ite_eq_right hact, ite_eq_right hact]
    dsimp only [letIn]
    -- Stage 0
    have hs0 : (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)).1.world = (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)).1.world ∧
               (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)).1.run = scaleRunState lam (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)).1.run ∧
               (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)).2 = (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)).2 := by
      unfold stepRunStage0
      have ha := vrEnsureInEntriesOpened_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr
      have hb := vrResetTickFlags_scale lam hlam (clampNonneg dTau) _ _ ha.1 ha.2
      have hc := vrWakeInChannels_scale adp1 adp2 lam hlam hdim _ _ hb.1 hb.2
      have hd := vrWakeOutChannels_scale adp1 adp2 lam hlam hdim (clampNonneg dTau) _ _ hc.1 hc.2
      exact vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim (clampNonneg dTau)
        (if cfg.stepMode == .exactSubstep then some [] else none) cfg.maxActivationsPerStep _ _ hd.1 hd.2
    -- Stage 1
    have hs1 : (stepRunStage1 clex adp2 cfg (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)) (clampNonneg dTau)).1.world =
               (stepRunStage1 clex adp1 cfg (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)) (clampNonneg dTau)).1.world ∧
               (stepRunStage1 clex adp2 cfg (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)) (clampNonneg dTau)).1.run =
               scaleRunState lam (stepRunStage1 clex adp1 cfg (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)) (clampNonneg dTau)).1.run ∧
               (stepRunStage1 clex adp2 cfg (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)) (clampNonneg dTau)).2 =
               (stepRunStage1 clex adp1 cfg (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)) (clampNonneg dTau)).2 := by
      unfold stepRunStage1
      rw [hs0.2.2]
      have hin := vrStepInChannels_scale adp1 adp2 lam hlam hdim (clampNonneg dTau) _ _ hs0.1 hs0.2.1
      cases cfg.stepMode with
      | fixed =>
        have hdec := vrDecayAllNodes_scale adp1 adp2 cfg lam hlam hdim (clampNonneg dTau) false _ _ hin.1 hin.2
        exact vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim (clampNonneg dTau) none _ _ _ hdec.1 hdec.2
      | exactSubstep =>
        exact vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim (clampNonneg dTau) (some []) _ _ _ hin.1 hin.2
    -- Stage 2
    have hs2 : (stepRunStage2 clex adp2 cfg (stepRunStage1 clex adp2 cfg (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau)).1.world =
               (stepRunStage2 clex adp1 cfg (stepRunStage1 clex adp1 cfg (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau)).1.world ∧
               (stepRunStage2 clex adp2 cfg (stepRunStage1 clex adp2 cfg (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau)).1.run =
               scaleRunState lam (stepRunStage2 clex adp1 cfg (stepRunStage1 clex adp1 cfg (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau)).1.run ∧
               (stepRunStage2 clex adp2 cfg (stepRunStage1 clex adp2 cfg (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau)).2 =
               (stepRunStage2 clex adp1 cfg (stepRunStage1 clex adp1 cfg (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau)).2 := by
      unfold stepRunStage2; dsimp only
      let p1_1 := stepRunStage1 clex adp1 cfg (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)) (clampNonneg dTau)
      let p1_2 := stepRunStage1 clex adp2 cfg (stepRunStage0 clex adp2 cfg vr2 (clampNonneg dTau)) (clampNonneg dTau)
      have hwb : p1_2.1.run.intBufs.length + (scaleCoreGraph lam cg).edges.length + p1_2.2 + 16 =
                 p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16 := by
        dsimp only [p1_2, p1_1]; rw [hs1.2.1, hs1.2.2]
        simp only [scaleRunState, scaleCoreGraph, List.length_map]
      rw [hwb, hs1.2.2]
      have hwv := vrRunStage2Wave_scale clex adp1 adp2 cfg lam hlam hdim (clampNonneg dTau)
        (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16) p1_1.1 p1_2.1 [] p1_1.2 hs1.1 hs1.2.1
      dsimp only at hwv
      rw [hwv.2.2.1, hwv.2.2.2]
      have hc := vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim (clampNonneg dTau) none
        (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).2.1
        _ _ hwv.1 hwv.2.1
      dsimp only at hc
      have hdec : (match cfg.stepMode with
                   | .fixed => (vrResolveCascade clex adp2 cfg (vrRunStage2Wave clex adp2 cfg p1_2.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).1 (clampNonneg dTau) (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).2.1).1
                   | .exactSubstep => vrDecayAllNodes adp2 cfg (vrResolveCascade clex adp2 cfg (vrRunStage2Wave clex adp2 cfg p1_2.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).1 (clampNonneg dTau) (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).2.1).1 (clampNonneg dTau) true).world =
                  (match cfg.stepMode with
                   | .fixed => (vrResolveCascade clex adp1 cfg (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).1 (clampNonneg dTau) (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).2.1).1
                   | .exactSubstep => vrDecayAllNodes adp1 cfg (vrResolveCascade clex adp1 cfg (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).1 (clampNonneg dTau) (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).2.1).1 (clampNonneg dTau) true).world ∧
                  (match cfg.stepMode with
                   | .fixed => (vrResolveCascade clex adp2 cfg (vrRunStage2Wave clex adp2 cfg p1_2.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).1 (clampNonneg dTau) (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).2.1).1
                   | .exactSubstep => vrDecayAllNodes adp2 cfg (vrResolveCascade clex adp2 cfg (vrRunStage2Wave clex adp2 cfg p1_2.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).1 (clampNonneg dTau) (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).2.1).1 (clampNonneg dTau) true).run =
                  scaleRunState lam (match cfg.stepMode with
                   | .fixed => (vrResolveCascade clex adp1 cfg (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).1 (clampNonneg dTau) (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).2.1).1
                   | .exactSubstep => vrDecayAllNodes adp1 cfg (vrResolveCascade clex adp1 cfg (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).1 (clampNonneg dTau) (vrRunStage2Wave clex adp1 cfg p1_1.1 (clampNonneg dTau) [] p1_1.2 (p1_1.1.run.intBufs.length + cg.edges.length + p1_1.2 + 16)).2.1).1 (clampNonneg dTau) true).run := by
        cases cfg.stepMode with
        | fixed => exact ⟨hc.1, hc.2.1⟩
        | exactSubstep => exact vrDecayAllNodes_scale adp1 adp2 cfg lam hlam hdim (clampNonneg dTau) true _ _ hc.1 hc.2.1
      have hfl := vrFlushPersistentUnhandled_scale adp1 adp2 lam hlam hdim _ _ hdec.1 hdec.2
      rw [hc.2.2]
      exact vrEmitMaxActDiag_scale adp1 adp2 cfg lam hlam hdim _ _ _ _ hfl.1 hfl.2
    -- Stage 3
    rw [hs2.2.2]
    have hcl := vrCloseDrainedChannels_scale adp1 adp2 lam hlam hdim (clampNonneg dTau)
      (stepRunStage2 clex adp1 cfg (stepRunStage1 clex adp1 cfg (stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)) (clampNonneg dTau)) (clampNonneg dTau)).2
      _ _ hs2.1 hs2.2.1
    exact vrCheckTerminationAndFlush_scale adp1 adp2 lam hlam hdim _ _ hcl.1 hcl.2

/-- **Full-Engine Multi-Step M3 Unit-Rescaling Homogeneity (`engine_runStepsCore_scale_homogeneous`)**:
    Across ANY arbitrary multi-step execution schedule `(worldUpdate, wakeList, dTau)`, running
    `runStepsCore` on `scaleCoreGraph lam cg` with `adp2` vs `cg` with `adp1` (for ANY
    `AdapterScalePair adp1 adp2 lam`, including `adp2 = scaleAdapter lam adp1` and unbound
    `adp2 = adp1`) produces the **identically equal final World** and the **identically equal
    `λ`-rescaled `RunState`**! -/
theorem engine_runStepsCore_scale_homogeneous {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (schedule : List ((W → W) × List ChannelHandle × Rat))
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (runStepsCore clex (scaleCoreGraph lam cg) adp2 cfg vr2 schedule).world =
      (runStepsCore clex cg adp1 cfg vr1 schedule).world ∧
    (runStepsCore clex (scaleCoreGraph lam cg) adp2 cfg vr2 schedule).run =
      scaleRunState lam (runStepsCore clex cg adp1 cfg vr1 schedule).run := by
  induction schedule generalizing vr1 vr2 with
  | nil => exact ⟨hw, hr⟩
  | cons item rest ih =>
    rcases item with ⟨worldFn, wakes, dt⟩
    unfold runStepsCore
    dsimp only [List.foldl_cons]
    have hfold_wake : ∀ (ws : List ChannelHandle) (a1 : VerifiedRun cg W Locus) (a2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
        a2.world = a1.world → a2.run = scaleRunState lam a1.run →
        (ws.foldl wakeChannelCore a2).world = (ws.foldl wakeChannelCore a1).world ∧
        (ws.foldl wakeChannelCore a2).run = scaleRunState lam (ws.foldl wakeChannelCore a1).run := by
      intro ws; induction ws with
      | nil => intro a1 a2 hw0 hr0; exact ⟨hw0, hr0⟩
      | cons ch ws ihw =>
        intro a1 a2 hw0 hr0; simp only [List.foldl_cons]
        have hwk := engine_wakeChannelCore_scale_homogeneous lam a1 a2 hw0 hr0 ch
        exact ihw _ _ hwk.1 hwk.2
    have hpre_w : ({ vr2 with world := worldFn vr2.world } : VerifiedRun (scaleCoreGraph lam cg) W Locus).world =
                  ({ vr1 with world := worldFn vr1.world } : VerifiedRun cg W Locus).world := by
      dsimp only; rw [hw]
    have hwk := hfold_wake wakes { vr1 with world := worldFn vr1.world } { vr2 with world := worldFn vr2.world } hpre_w hr
    have hst := engine_stepRunCore_scale_homogeneous clex cg adp1 adp2 cfg lam hlam hdim _ _ hwk.1 hwk.2 dt
    exact ih _ _ hst.1 hst.2

end OGMR
