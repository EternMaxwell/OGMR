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
private theorem rat_fdiv_eq (a b : Rat) : a ⊘ b = a / b := rfl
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

private theorem rat_lt_of_fpos' {a b : Rat} (h : a ≺ b) : a < b :=
  Rat.lt_iff_le_and_ne.mpr ⟨h.1, h.2⟩

private theorem rat_fpos_of_lt' {a b : Rat} (h : a < b) : a ≺ b :=
  ⟨Rat.le_of_lt h, Rat.ne_of_lt h⟩

theorem rat_mul_lt_mul_iff_left {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a < lam * b) ↔ (a < b) := by
  have hfl : (𝟘 : Rat) ≺ lam := rat_fpos_of_lt' hlam
  have hinv : (𝟘 : Rat) ≺ lam⁻¹ := OGMR.inv_pos (α := Rat) hfl
  have hne : lam ≠ 0 := (Rat.ne_of_lt hlam).symm
  constructor
  · intro h
    have hm := OGMR.mul_lt_mul_of_pos_left (α := Rat) (rat_fpos_of_lt' h) hinv
    change lam⁻¹ * (lam * a) ≺ lam⁻¹ * (lam * b) at hm
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel lam hne, Rat.one_mul, Rat.one_mul] at hm
    exact rat_lt_of_fpos' hm
  · intro h
    exact rat_lt_of_fpos' (OGMR.mul_lt_mul_of_pos_left (α := Rat) (rat_fpos_of_lt' h) hfl)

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
  unfold clampNonneg
  by_cases h : a < 0
  · have hm : lam * a < 0 := (rat_mul_lt_zero_iff hlam).mpr h
    simp [h, hm, Rat.mul_zero]
  · have hm : ¬ (lam * a < 0) := fun hh => h ((rat_mul_lt_zero_iff hlam).mp hh)
    simp [h, hm]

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
    outS.q_next = lam * out.q_next := by
  dsimp only [channelStep]
  have hsq : sliceQty (lam * Q) dt (B.scale lam) = lam * sliceQty Q dt B := sliceQty_scale hlam B
  rw [hsq]
  have hqa : lam * Q - lam * sliceQty Q dt B = lam * (Q - sliceQty Q dt B) := rat_mul_sub.symm
  have hfl : w_flow * (lam * sliceQty Q dt B) = lam * (w_flow * sliceQty Q dt B) := by
    rw [← Rat.mul_assoc, Rat.mul_comm w_flow lam, Rat.mul_assoc]
  have hbud : (1 - w_flow) * (lam * sliceQty Q dt B) = lam * ((1 - w_flow) * sliceQty Q dt B) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (1 - w_flow) lam, Rat.mul_assoc]
  have hr : (1 - w_flow) * (lam * sliceQty Q dt B) - lam * consumed =
            lam * ((1 - w_flow) * sliceQty Q dt B - consumed) := by
    rw [hbud, ← rat_mul_sub]
  have hP : (if closing then ((1 - w_flow) * (lam * sliceQty Q dt B) - lam * consumed) + (lam * Q - lam * sliceQty Q dt B)
             else (1 - w_flow) * (lam * sliceQty Q dt B) - lam * consumed) =
            lam * (if closing then ((1 - w_flow) * sliceQty Q dt B - consumed) + (Q - sliceQty Q dt B)
                   else (1 - w_flow) * sliceQty Q dt B - consumed) := by
    cases closing
    · simp only [Bool.false_eq_true, ↓reduceIte, hr]
    · simp only [↓reduceIte, hr, hqa, ← Rat.mul_add]
  have hms : ∀ P0 : Rat, gains.map (fun g => g * (lam * P0)) = (gains.map (fun g => g * P0)).map (fun x => lam * x) := by
    intro P0; rw [List.map_map]; apply List.map_congr_left; intro g _
    dsimp only [Function.comp]; rw [← Rat.mul_assoc, Rat.mul_comm g lam, Rat.mul_assoc]
  have hrest : ∀ P0 : Rat, (1 - sumList gains) * (lam * P0) = lam * ((1 - sumList gains) * P0) := by
    intro P0; rw [← Rat.mul_assoc, Rat.mul_comm (1 - sumList gains) lam, Rat.mul_assoc]
  have hqn : (if closing then (0 : Rat) else lam * Q - lam * sliceQty Q dt B) =
             lam * (if closing then 0 else Q - sliceQty Q dt B) := by
    cases closing
    · simp only [Bool.false_eq_true, ↓reduceIte, hqa]
    · simp only [↓reduceIte, Rat.mul_zero]
  refine ⟨rfl, hqa, hfl, hbud, hr, ?_, ?_, hqn⟩
  · simp only [rat_fadd_eq, rat_fsub_eq, rat_fmul_eq, rat_fone_eq]
    rw [hP]; exact hms _
  · simp only [rat_fadd_eq, rat_fsub_eq, rat_fmul_eq, rat_fone_eq]
    rw [hP]; exact hrest _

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

private theorem rat_mul_neg (a b : Rat) : a * (-b) = -(a * b) := by
  have h1 : a * (b + -b) = 0 := by rw [Rat.add_neg_cancel, Rat.mul_zero]
  rw [Rat.mul_add] at h1
  have h2 := congrArg (fun x => -(a * b) + x) h1
  rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h2
  exact h2

private theorem coalesceHeadTokens_meta {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) :
    (coalesceHeadTokens cg t ts).1.targetNode = t.targetNode ∧
    (coalesceHeadTokens cg t ts).1.measureId = t.measureId := by
  unfold coalesceHeadTokens
  dsimp only
  cases (splitCoalesce (canCoalesceToken cg t) ts).1 <;> exact ⟨rfl, rfl⟩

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

def scaleIntBuf {nM nCV : Nat} {Locus : Type} (lam : Rat) (b : IntBuf nM nCV Locus) : IntBuf nM nCV Locus :=
  { b with bandwidth := b.bandwidth.scale lam, q := lam * b.q }

def scaleInCh {nM nCV : Nat} {Locus : Type} (lam : Rat) (c : InChState nM nCV Locus) : InChState nM nCV Locus :=
  { c with effB := c.effB.scale lam }

def scaleOutCh {nM nC nCV : Nat} {Locus : Type} (lam : Rat) (c : OutChState nM nC nCV Locus) :
    OutChState nM nC nCV Locus :=
  { c with effB := c.effB.scale lam, q := lam * c.q, refScale := lam * c.refScale }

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
  · refine ⟨fun v => Rat.mul_nonneg hlam0 (hinv.2.1.1 v), ?_, ?_, ?_, ?_⟩
    · intro b hb; dsimp only [scaleRunState] at hb; rw [List.mem_map] at hb; rcases hb with ⟨b0, hb0, rfl⟩
      exact Rat.mul_nonneg hlam0 (hinv.2.1.2.1 b0 hb0)
    · intro c hc; dsimp only [scaleRunState] at hc; rw [List.mem_map] at hc; rcases hc with ⟨c0, hc0, rfl⟩
      exact Rat.mul_nonneg hlam0 (hinv.2.1.2.2.1 c0 hc0)
    · intro t ht; dsimp only [scaleRunState] at ht; rw [List.mem_map] at ht; rcases ht with ⟨t0, ht0, rfl⟩
      exact Rat.mul_nonneg hlam0 (hinv.2.1.2.2.2.1 t0 ht0)
    · intro m; have hl := hinv.2.1.2.2.2.2 m
      exact ⟨Rat.mul_nonneg hlam0 hl.1, Rat.mul_nonneg hlam0 hl.2.1, Rat.mul_nonneg hlam0 hl.2.2.1,
             Rat.mul_nonneg hlam0 hl.2.2.2.1, Rat.mul_nonneg hlam0 hl.2.2.2.2⟩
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
  unfold resolvePoolLocus
  cases existing with
  | none =>
    simp only [Option.map_none, List.nil_append]
    exact hmatch incoming
  | some p =>
    rcases p with ⟨eloc, ew⟩
    simp only [Option.map_some]
    by_cases h : ew > 0
    · simp only [h, (rat_mul_pos_iff hlam).mpr h, decide_true, ↓reduceIte, List.cons_append, List.nil_append]
      exact hmatch ((eloc, ew) :: incoming)
    · have h' : ¬ (lam * ew > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
      simp only [h, h', decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact hmatch incoming

private theorem addToIntBuf_scale {nM nC nCV : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (edgeId : Nat) (m0 : Fin nM) (share : Rat) (loc : Locus) (remDt : Rat)
    (bufs : List (IntBuf nM nCV Locus)) :
    addToIntBuf adp2 w edgeId m0 (lam * share) loc remDt (bufs.map (scaleIntBuf lam)) =
    (addToIntBuf adp1 w edgeId m0 share loc remDt bufs).map (fun p => (p.1, p.2.map (scaleIntBuf lam))) := by
  induction bufs with
  | nil => rfl
  | cons ib ibs ih =>
    simp only [List.map_cons, addToIntBuf]
    by_cases hc : ib.edgeId = edgeId ∧ ib.measureId = m0
    · simp only [scaleIntBuf, hc, and_self, ↓reduceIte, Option.map_some, List.map_cons]
      have hq : (lam * ib.q > 0) ↔ (ib.q > 0) := rat_mul_pos_iff hlam
      have hml : (if lam * ib.q > 0 then adp2.mergeLoci w [(ib.locus, lam * ib.q), (loc, lam * share)] else (w, loc)) =
                 (if ib.q > 0 then adp1.mergeLoci w [(ib.locus, ib.q), (loc, share)] else (w, loc)) := by
        by_cases hpos : ib.q > 0
        · simp only [hpos, hq.mpr hpos, ↓reduceIte]
          have hm := hmerge w [(ib.locus, ib.q), (loc, share)]
          simpa using hm
        · have hnot : ¬ (lam * ib.q > 0) := fun hp => hpos (hq.mp hp)
          simp only [hpos, hnot, ↓reduceIte]
      rw [hml]
      cases (if ib.q > 0 then adp1.mergeLoci w [(ib.locus, ib.q), (loc, share)] else (w, loc)) with
      | mk w' loc' => simp [Rat.mul_add]
    · simp only [scaleIntBuf]
      have hnc : ¬ (ib.edgeId = edgeId ∧ ib.measureId = m0) := hc
      simp only [hnc, ↓reduceIte, ih]
      cases addToIntBuf adp1 w edgeId m0 share loc remDt ibs <;> rfl

private theorem stepOneIntBufList_scale {nM nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (eid : Nat) (bs : List (IntBuf nM nCV Locus)) :
    stepOneIntBufList eid (bs.map (scaleIntBuf lam)) =
    let p := stepOneIntBufList eid bs
    (p.1.map (scaleIntBuf lam), p.2.map (scaleToken lam)) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, stepOneIntBufList]
    by_cases he : b.edgeId = eid
    · simp only [scaleIntBuf, he, ↓reduceIte, clampBandwidth_scale hlam, sliceQty_scale hlam,
                 ← rat_mul_sub, rat_mul_eq_zero_iff hlam]
      by_cases hz : sliceQty b.q (clampNonneg b.availDt) (clampBandwidth b.bandwidth) = 0
      · simp [hz, scaleIntBuf]
      · simp [hz, scaleIntBuf, scaleToken]
    · simp only [scaleIntBuf, he, ↓reduceIte, ih, List.map_cons]

private theorem refillOutCh_scale {nM nC nCV : Nat} {W Locus : Type}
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
      rw [rat_fmax_mul_left hlam, ← Rat.mul_add]
      rfl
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
    (pk : Option UnhandledKey) (srcTag runId : Nat) :
    emitUnhandled adp2 w nextId (chs.map (scaleUnhandledCh lam)) m dTau (lam * amt) loc pk srcTag runId =
    let eu := emitUnhandled adp1 w nextId chs m dTau amt loc pk srcTag runId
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
        { channel := mkCh runId nextId, direction := .out, measureId := m, conceptId := none
        , params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := srcTag }
      rw [bwScale_inf] at hop
      cases h1o : o1 w
        { channel := mkCh runId nextId, direction := .out, measureId := m, conceptId := none
        , params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := srcTag } with
      | mk w1 r1 =>
        simp only [h1o] at hop
        have hst := hdim.2.2.1 w1
          { channel := mkCh runId nextId, direction := .out, measureId := m, conceptId := none
          , params := [], dTau := dTau, budget := .finite amt, locus := loc, sourceTag := srcTag }
        rw [bwScale_finite] at hst
        cases hstep : s1 w1
          { channel := mkCh runId nextId, direction := .out, measureId := m, conceptId := none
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
          { channel := mkCh runId nextId, direction := .out, measureId := m, conceptId := none
          , params := [], topologyBandwidth := .infinite, locus := loc, sourceTag := srcTag }
        rw [bwScale_inf] at hop
        cases h1o : o1 w
          { channel := mkCh runId nextId, direction := .out, measureId := m, conceptId := none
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
    (nzh : Nat) (refS : Rat) :
    routeAllocated adp2 w m0 loc isCont sk remDt
      (allocs.map (fun p => (scaleCoreEdge lam p.1, lam * p.2)))
      (bufs.map (scaleIntBuf lam)) (toks.map (scaleToken lam)) nzh (lam * refS) =
    let rt := routeAllocated adp1 w m0 loc isCont sk remDt allocs bufs toks nzh refS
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
             , locus := loc, isContinuous := isCont, streamKey := sk, remDt := remDt
             , zeroHops := nzh } : Token nM nCV Locus) :: toks.map (scaleToken lam) =
            ({ targetNode := e.toNode, measureId := m0, amount := share, refScale := refS
             , locus := loc, isContinuous := isCont, streamKey := sk, remDt := remDt
             , zeroHops := nzh } :: toks).map (scaleToken lam) := rfl
        rw [htok_eq]
        exact ih w bufs _
      | finite b =>
        simp only [scaleCoreEdge, hb, bwScale_finite]
        rw [addToIntBuf_scale adp1 adp2 lam hlam hmerge w e.edgeId m0 share loc remDt bufs]
        cases hadd : addToIntBuf adp1 w e.edgeId m0 share loc remDt bufs with
        | some p1 =>
          simp only [Option.map_some]
          exact ih p1.1 p1.2 toks
        | none =>
          simp only [Option.map_none]
          have hbuf_eq :
              bufs.map (scaleIntBuf lam) ++
              [({ edgeId := e.edgeId, targetNode := e.toNode, measureId := m0
                , bandwidth := .finite (clampNonneg (lam * b)), q := lam * share
                , locus := loc, availDt := clampNonneg remDt } : IntBuf nM nCV Locus)] =
              (bufs ++ [({ edgeId := e.edgeId, targetNode := e.toNode, measureId := m0
                         , bandwidth := .finite (clampNonneg b), q := share
                         , locus := loc, availDt := clampNonneg remDt } : IntBuf nM nCV Locus)]).map (scaleIntBuf lam) := by
            rw [List.map_append, List.map_singleton]
            simp [scaleIntBuf, bwScale_finite, rat_clampNonneg_mul_left hlam]
          rw [hbuf_eq]
          exact ih w _ toks

private theorem routeMatchList_scale {nM nC nCV : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (origCid : Nat) (m0 : Fin nM)
    (isCont : Bool) (sk : StreamKey) (remDt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (slotIdx nzh : Nat) (refS : Rat) :
    routeMatchList adp2 w origCid m0 isCont sk remDt (matchEdges.map (scaleCoreEdge lam))
      (items.map (fun p => (p.1, lam * p.2)))
      (bufs.map (scaleIntBuf lam)) (toks.map (scaleToken lam)) slotIdx nzh (lam * refS) =
    let rm := routeMatchList adp1 w origCid m0 isCont sk remDt matchEdges items bufs toks slotIdx nzh refS
    (rm.1, rm.2.1.map (scaleIntBuf lam), rm.2.2.1.map (scaleToken lam),
     rm.2.2.2.1.map (fun p => (p.1, lam * p.2)), lam * rm.2.2.2.2) := by
  induction items generalizing w bufs toks slotIdx with
  | nil => simp [routeMatchList, Rat.mul_zero]
  | cons item rest ih =>
    rcases item with ⟨rep, mu⟩
    simp only [List.map_cons, routeMatchList, allocateEdges_scale]
    have hrt := routeAllocated_scale adp1 adp2 lam hlam hmerge w m0 rep.hitLocus isCont (.matchSlot origCid sk slotIdx) remDt
                  (allocateEdges matchEdges mu).1 bufs [] nzh refS
    simp only [List.map_nil] at hrt
    rw [hrt]
    have hih := ih
      (routeAllocated adp1 w m0 rep.hitLocus isCont (.matchSlot origCid sk slotIdx) remDt (allocateEdges matchEdges mu).1 bufs [] nzh refS).1
      (routeAllocated adp1 w m0 rep.hitLocus isCont (.matchSlot origCid sk slotIdx) remDt (allocateEdges matchEdges mu).1 bufs [] nzh refS).2.1
      toks (slotIdx + 1)
    rw [hih]
    simp [List.map_append, Rat.mul_add]

private theorem vrCallOutStep_scale {nM nC : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (w : W) (isWake : Bool)
    (runId cid : Nat) (m0 : Fin nM) (cId : Fin nC) (params : List Rat)
    (dtActual dq budget : Rat) (loc : Locus) (srcTag : Nat) :
    vrCallOutStep adp2 w isWake runId cid m0 cId params dtActual (lam * dq) (lam * budget) loc srcTag =
    let res := vrCallOutStep adp1 w isWake runId cid m0 cId params dtActual dq budget loc srcTag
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
      { channel := mkCh runId cid, direction := .out, measureId := m0, conceptId := some cId
      , params := params, dTau := dtActual, budget := .finite budget, locus := loc, sourceTag := srcTag }
    rw [bwScale_finite] at hst
    cases h1 : adp1.stepChannel w
      { channel := mkCh runId cid, direction := .out, measureId := m0, conceptId := some cId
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
            adp2.onDiagnostic w1 { code := .consumedClamped, channel := some (mkCh runId cid)
                                 , reported := lam * r1.amount, clamped := lam * fclamp r1.amount 0 budget }
          else w1) =
          (if (decide (r1.amount < 0) || decide (r1.amount > budget)) = true then
            adp1.onDiagnostic w1 { code := .consumedClamped, channel := some (mkCh runId cid)
                                 , reported := r1.amount, clamped := fclamp r1.amount 0 budget }
          else w1) := by
        split
        · exact (hdim.2.2.2.2 w1 { code := .consumedClamped, channel := some (mkCh runId cid)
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

private theorem vrSettleOutChAt_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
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
      rw [coreExitEdges_scale, coreExitEdges_scale, coreExitEdges_scale, cleanWeightSum_scale]
      have heffB : (if wz = true then Bandwidth.finite 0 else clampBandwidth (ch.effB.scale lam)) =
                   (if wz = true then Bandwidth.finite 0 else clampBandwidth ch.effB).scale lam := by
        cases wz with
        | true => simp [bwScale_finite, Rat.mul_zero]
        | false => exact clampBandwidth_scale hlam ch.effB
      have hdtAct :
          (if wz = true then (0 : Rat)
           else match ch.effB.scale lam with
             | .infinite => clampNonneg dTau
             | .finite b => if decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (lam * ch.q < b * clampNonneg dTau)
                            then (lam * ch.q) / b else clampNonneg dTau) =
          (if wz = true then (0 : Rat)
           else match ch.effB with
             | .infinite => clampNonneg dTau
             | .finite b => if decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (ch.q < b * clampNonneg dTau)
                            then ch.q / b else clampNonneg dTau) := by
        cases wz with
        | true => rfl
        | false =>
          cases ch.effB with
          | infinite => rfl
          | finite b =>
            simp only [bwScale_finite, Bool.false_eq_true, ↓reduceIte]
            have hbpos : decide (lam * b > 0) = decide (b > 0) := by
              by_cases h : b > 0
              · simp [h, (rat_mul_pos_iff hlam).mpr h]
              · have h' : ¬ (lam * b > 0) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
                simp [h, h']
            have hqlt : decide (lam * ch.q < lam * b * clampNonneg dTau) = decide (ch.q < b * clampNonneg dTau) := by
              rw [Rat.mul_assoc]
              by_cases h : ch.q < b * clampNonneg dTau
              · simp [h, (rat_mul_lt_mul_iff_left hlam).mpr h]
              · have h' : ¬ (lam * ch.q < lam * (b * clampNonneg dTau)) := fun hp => h ((rat_mul_lt_mul_iff_left hlam).mp hp)
                simp [h, h']
            rw [hbpos, hqlt, rat_mul_div_mul_left hlam]
      have hdtClose :
          (if wz = true then clampNonneg crd
           else match ch.effB.scale lam with
             | .infinite => clampNonneg dTau
             | .finite _ => clampNonneg (clampNonneg dTau -
                 (if wz = true then 0 else match ch.effB with
                   | .infinite => clampNonneg dTau
                   | .finite b => if decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (ch.q < b * clampNonneg dTau)
                                  then ch.q / b else clampNonneg dTau))) =
          (if wz = true then clampNonneg crd
           else match ch.effB with
             | .infinite => clampNonneg dTau
             | .finite _ => clampNonneg (clampNonneg dTau -
                 (if wz = true then 0 else match ch.effB with
                   | .infinite => clampNonneg dTau
                   | .finite b => if decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (ch.q < b * clampNonneg dTau)
                                  then ch.q / b else clampNonneg dTau))) := by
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
      have hbody_core : ∀ (effB1 effB2 : Bandwidth Rat) (dtA1 dtA2 dtC1 dtC2 : Rat)
          (fCont1 fCont2 isFin1 isFin2 step1 step2 : Bool),
          effB2 = effB1.scale lam → dtA2 = dtA1 → dtC2 = dtC1 →
          fCont2 = fCont1 → isFin2 = isFin1 → step2 = step1 →
          let W_flow := fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1
          let dq1 := sliceQty ch.q dtA1 effB1
          let dq2 := sliceQty (lam * ch.q) dtA2 effB2
          let bud1 := (1 - W_flow) * dq1
          let bud2 := (1 - W_flow) * dq2
          (letIn (vrCallOutStep adp2 vr1.world wz vr1.run.runId ch.channelId ch.measureId ch.conceptId ch.params dtA2 dq2 bud2 ch.locus vr1.run.sourceTag) fun outCall =>
            let loc1 := outCall.2.newLocus.getD ch.locus
            let consumed := fclamp outCall.2.amount 0 bud2
            let normMatches := normalizeMatches outCall.2.matchList
            let gains := normMatches.map (·.gain)
            let q_after := lam * ch.q - dq2
            let hasUp := !(vr1.run.pendingTokens.map (scaleToken lam)).isEmpty || hasReadyLifNode (scaleCoreGraph lam cg) (scaleRunState lam vr1.run)
            let closing := outCall.2.shouldClose || ((!wz) && decide (q_after = 0) && (fc || ch.streamKey.isNone || (!ch.fedThisTick && decide (clampNonneg dTau > 0) && !hasUp)))
            let out := channelStep (lam * ch.q) dtA2 W_flow consumed gains effB2 closing
            let exitRemDt := if closing then dtC2 else dtA2
            let exitZeroHops := if isFin2 then 0 else ch.zeroHops + 1
            let outRef := if isFin2 then dq2 else fmax (lam * ch.refScale) (lam * ch.q)
            letIn (routeAllocated adp2 outCall.1 ch.measureId loc1 fCont2 ch.flowStreamKey dtA2 (allocateFlow ((coreExitEdges cg ch.nodeId .flow).map (scaleCoreEdge lam)) dq2) (vr1.run.intBufs.map (scaleIntBuf lam)) (vr1.run.pendingTokens.map (scaleToken lam)) (ch.zeroHops + 1) outRef) fun rt1 =>
            let mCont := (!closing) || (decide (q_after = 0) && ch.streamKey.isSome)
            letIn (routeMatchList adp2 rt1.1 ch.channelId ch.measureId mCont ch.flowStreamKey exitRemDt ((coreExitEdges cg ch.nodeId .match_).map (scaleCoreEdge lam)) (normMatches.zip out.mu_matches) rt1.2.1 rt1.2.2 0 exitZeroHops outRef) fun rm2 =>
            let restAl := allocateEdges ((coreExitEdges cg ch.nodeId .rest).map (scaleCoreEdge lam)) out.mu_rest
            letIn (routeAllocated adp2 rm2.1 ch.measureId loc1 mCont ch.flowStreamKey exitRemDt restAl.1 rm2.2.1 rm2.2.2.1 exitZeroHops outRef) fun rt3 =>
            letIn ((indexFrom 0 rm2.2.2.2.1).foldl (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
              let mpk := if mCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
              emitUnhandled adp2 acc.1 acc.2.1 acc.2.2 ch.measureId exitRemDt ip.2.2 ip.2.1 mpk vr1.run.sourceTag vr1.run.runId) (rt3.1, vr1.run.nextChannelId, vr1.run.unhandledChs.map (scaleUnhandledCh lam))) fun eu2 =>
            let rpk := if mCont then some (.restSpill ch.nodeId.val ch.flowStreamKey) else none
            letIn (emitUnhandled adp2 eu2.1 eu2.2.1 eu2.2.2 ch.measureId exitRemDt restAl.2 loc1 rpk vr1.run.sourceTag vr1.run.runId) fun eu3 =>
            let wFin := if closing then adp2.closeChannel eu3.1 { channel := mkCh vr1.run.runId ch.channelId, direction := .out, measureId := ch.measureId, conceptId := ch.conceptId, reason := if outCall.2.shouldClose then .byWorld else .depleted, params := ch.params, locus := loc1, sourceTag := vr1.run.sourceTag } else eu3.1
            let ch' : OutChState nM nC nCV Locus := { ch with effB := ch.effB.scale lam, q := out.q_next, refScale := lam * ch.refScale, locus := loc1, steppedThisTick := ch.steppedThisTick || step2, closed := closing, woken := false }
            (wFin, { vr1.run with nextChannelId := eu3.2.1, unhandledChs := eu3.2.2, nodeAcc := fun v => lam * vr1.run.nodeAcc v, intBufs := rt3.2.1, inChannels := vr1.run.inChannels.map (scaleInCh lam), outChannels := pre.map (scaleOutCh lam) ++ (ch' :: suf.map (scaleOutCh lam)), pendingTokens := rt3.2.2, ledger := ledgerWorldSettle (fun m => scaleLedger lam (vr1.run.ledger m)) ch.measureId consumed (rm2.2.2.2.2 + restAl.2) })) =
          (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
          (letIn (vrCallOutStep adp1 vr1.world wz vr1.run.runId ch.channelId ch.measureId ch.conceptId ch.params dtA1 dq1 bud1 ch.locus vr1.run.sourceTag) fun outCall =>
            let loc1 := outCall.2.newLocus.getD ch.locus
            let consumed := fclamp outCall.2.amount 0 bud1
            let normMatches := normalizeMatches outCall.2.matchList
            let gains := normMatches.map (·.gain)
            let q_after := ch.q - dq1
            let hasUp := !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run
            let closing := outCall.2.shouldClose || ((!wz) && decide (q_after = 0) && (fc || ch.streamKey.isNone || (!ch.fedThisTick && decide (clampNonneg dTau > 0) && !hasUp)))
            let out := channelStep ch.q dtA1 W_flow consumed gains effB1 closing
            let exitRemDt := if closing then dtC1 else dtA1
            let exitZeroHops := if isFin1 then 0 else ch.zeroHops + 1
            let outRef := if isFin1 then dq1 else fmax ch.refScale ch.q
            letIn (routeAllocated adp1 outCall.1 ch.measureId loc1 fCont1 ch.flowStreamKey dtA1 (allocateFlow (coreExitEdges cg ch.nodeId .flow) dq1) vr1.run.intBufs vr1.run.pendingTokens (ch.zeroHops + 1) outRef) fun rt1 =>
            let mCont := (!closing) || (decide (q_after = 0) && ch.streamKey.isSome)
            letIn (routeMatchList adp1 rt1.1 ch.channelId ch.measureId mCont ch.flowStreamKey exitRemDt (coreExitEdges cg ch.nodeId .match_) (normMatches.zip out.mu_matches) rt1.2.1 rt1.2.2 0 exitZeroHops outRef) fun rm2 =>
            let restAl := allocateEdges (coreExitEdges cg ch.nodeId .rest) out.mu_rest
            letIn (routeAllocated adp1 rm2.1 ch.measureId loc1 mCont ch.flowStreamKey exitRemDt restAl.1 rm2.2.1 rm2.2.2.1 exitZeroHops outRef) fun rt3 =>
            letIn ((indexFrom 0 rm2.2.2.2.1).foldl (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
              let mpk := if mCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
              emitUnhandled adp1 acc.1 acc.2.1 acc.2.2 ch.measureId exitRemDt ip.2.2 ip.2.1 mpk vr1.run.sourceTag vr1.run.runId) (rt3.1, vr1.run.nextChannelId, vr1.run.unhandledChs)) fun eu2 =>
            let rpk := if mCont then some (.restSpill ch.nodeId.val ch.flowStreamKey) else none
            letIn (emitUnhandled adp1 eu2.1 eu2.2.1 eu2.2.2 ch.measureId exitRemDt restAl.2 loc1 rpk vr1.run.sourceTag vr1.run.runId) fun eu3 =>
            let wFin := if closing then adp1.closeChannel eu3.1 { channel := mkCh vr1.run.runId ch.channelId, direction := .out, measureId := ch.measureId, conceptId := ch.conceptId, reason := if outCall.2.shouldClose then .byWorld else .depleted, params := ch.params, locus := loc1, sourceTag := vr1.run.sourceTag } else eu3.1
            let ch' : OutChState nM nC nCV Locus := { ch with q := out.q_next, locus := loc1, steppedThisTick := ch.steppedThisTick || step1, closed := closing, woken := false }
            (wFin, { vr1.run with nextChannelId := eu3.2.1, unhandledChs := eu3.2.2, intBufs := rt3.2.1, outChannels := pre ++ (ch' :: suf), pendingTokens := rt3.2.2, ledger := ledgerWorldSettle vr1.run.ledger ch.measureId consumed (rm2.2.2.2.2 + restAl.2) })) := by
        intro effB1 effB2 dtA1 dtA2 dtC1 dtC2 fCont1 fCont2 isFin1 isFin2 step1 step2 hE hA hC hF hI hS
        subst effB2 dtA2 dtC2 fCont2 isFin2 step2
        dsimp only
        let W_flow0 := fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1
        let dq0 := sliceQty ch.q dtA1 effB1
        let bud0 := (1 - W_flow0) * dq0
        have hslice_eq : sliceQty (lam * ch.q) dtA1 (effB1.scale lam) = lam * dq0 := sliceQty_scale hlam effB1
        have hbud_eq : (1 - fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1) * (lam * dq0) = lam * bud0 := by
          dsimp only [bud0, W_flow0]; rw [← Rat.mul_assoc, Rat.mul_comm (1 - _) lam, Rat.mul_assoc]
        apply letIn_map_post (fun p : W × StepReply Locus => (p.1, { p.2 with amount := lam * p.2.amount }))
          (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
        · rw [hslice_eq, hbud_eq]
          exact vrCallOutStep_scale adp1 adp2 lam hlam hdim vr1.world wz vr1.run.runId ch.channelId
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
          have hcs := channelStep_scale (lam := lam) (Q := ch.q) (dt := dtA1) (w_flow := W_flow0)
                        (consumed := fclamp outCall.2.amount 0 bud0)
                        (gains := (normalizeMatches outCall.2.matchList).map (·.gain))
                        (B := effB1) (closing := closing0) hlam
          dsimp only [W_flow0, dq0, bud0, closing0] at hcs ⊢
          have houtRef : (if isFin1 = true then lam * dq0 else fmax (lam * ch.refScale) (lam * ch.q)) =
                         lam * (if isFin1 = true then dq0 else fmax ch.refScale ch.q) := by
            rw [rat_fmax_mul_left hlam]; split <;> rfl
          rw [houtRef]
          apply letIn_map_post (fun p : W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) =>
            (p.1, p.2.1.map (scaleIntBuf lam), p.2.2.map (scaleToken lam)))
            (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
          · rw [allocateFlow_scale]
            exact routeAllocated_scale adp1 adp2 lam hlam hdim.1 _ _ _ _ _ _ _ _ _ _ _
          · intro rt1
            dsimp only
            apply letIn_map_post (fun p : W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) × List (Locus × Rat) × Rat =>
              (p.1, p.2.1.map (scaleIntBuf lam), p.2.2.1.map (scaleToken lam),
               p.2.2.2.1.map (fun q => (q.1, lam * q.2)), lam * p.2.2.2.2))
              (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
            · have hzip : (normalizeMatches outCall.2.matchList).zip
                            (channelStep (lam * ch.q) dtA1 W_flow0 (lam * fclamp outCall.2.amount 0 bud0)
                              ((normalizeMatches outCall.2.matchList).map (·.gain)) (effB1.scale lam) closing0).mu_matches =
                          ((normalizeMatches outCall.2.matchList).zip
                            (channelStep ch.q dtA1 W_flow0 (fclamp outCall.2.amount 0 bud0)
                              ((normalizeMatches outCall.2.matchList).map (·.gain)) effB1 closing0).mu_matches).map (fun p => (p.1, lam * p.2)) := by
                rw [hcs.2.2.2.2.2.1]
                generalize normalizeMatches outCall.2.matchList = ms
                generalize (channelStep ch.q dtA1 W_flow0 (fclamp outCall.2.amount 0 bud0)
                              (ms.map (·.gain)) effB1 closing0).mu_matches = mus
                induction ms generalizing mus with
                | nil => rfl
                | cons m ms' ih => cases mus with | nil => rfl | cons u us => simp [ih]
              rw [hzip]
              exact routeMatchList_scale adp1 adp2 lam hlam hdim.1 _ _ _ _ _ _ _ _ _ _ _ _ _
            · intro rm2
              dsimp only
              apply letIn_map_post (fun p : W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) =>
                (p.1, p.2.1.map (scaleIntBuf lam), p.2.2.map (scaleToken lam)))
                (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
              · rw [hcs.2.2.2.2.2.2.1, allocateEdges_scale]
                exact routeAllocated_scale adp1 adp2 lam hlam hdim.1 _ _ _ _ _ _ _ _ _ _ _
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
                          emitUnhandled adp2 acc.1 acc.2.1 acc.2.2 ch.measureId remDt0 ip.2.2 ip.2.1 mpk vr1.run.sourceTag vr1.run.runId)
                        (wA, nidA, uchsA.map (scaleUnhandledCh lam)) =
                      let res := (indexFrom idx0 xs).foldl
                        (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
                          let mpk := if mCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
                          emitUnhandled adp1 acc.1 acc.2.1 acc.2.2 ch.measureId remDt0 ip.2.2 ip.2.1 mpk vr1.run.sourceTag vr1.run.runId)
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
                    exact emitUnhandled_scale adp1 adp2 lam hlam hdim _ _ _ _ _ _ _ _ _ _
                  · intro eu3
                    dsimp only
                    rw [hdim.2.2.2.1, hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2, allocateEdges_scale,
                        ← Rat.mul_add, ledgerWorldSettle_scale]
                    simp only [scaleRunState, List.map_append, List.map_cons, scaleOutCh]
      let effB1_v := if wz = true then Bandwidth.finite 0 else clampBandwidth ch.effB
      let effB2_v := if wz = true then Bandwidth.finite 0 else clampBandwidth (ch.effB.scale lam)
      let dtA1_v := if wz = true then 0 else match ch.effB with
        | .infinite => clampNonneg dTau
        | .finite b => if decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (ch.q < b * clampNonneg dTau) then ch.q / b else clampNonneg dTau
      let dtA2_v := if wz = true then 0 else match ch.effB.scale lam with
        | .infinite => clampNonneg dTau
        | .finite b => if decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (lam * ch.q < b * clampNonneg dTau) then lam * ch.q / b else clampNonneg dTau
      let dtC1_v := if wz = true then clampNonneg crd else match ch.effB with | .infinite => clampNonneg dTau | .finite _ => clampNonneg (clampNonneg dTau - dtA1_v)
      let dtC2_v := if wz = true then clampNonneg crd else match ch.effB.scale lam with | .infinite => clampNonneg dTau | .finite _ => clampNonneg (clampNonneg dTau - dtA2_v)
      let fCont1_v := ch.streamKey.isSome || match ch.effB with | .finite b => decide (b > 0) | .infinite => false
      let fCont2_v := ch.streamKey.isSome || match ch.effB.scale lam with | .finite b => decide (b > 0) | .infinite => false
      let isFin1_v := match effB1_v with | .finite b => decide (b > 0 && dtA1_v > 0) | .infinite => false
      let isFin2_v := match effB2_v with | .finite b => decide (b > 0 && dtA2_v > 0) | .infinite => false
      let step1_v := !wz && decide (ch.effB ≠ .infinite)
      let step2_v := !wz && decide (ch.effB.scale lam ≠ .infinite)
      have hne_fin_step : isFin2_v = isFin1_v := by
        simp only [isFin2_v, isFin1_v, effB2_v, effB1_v, dtA2_v, dtA1_v, heffB, hdtAct]
        exact hne_fin _ _
      exact hbody_core effB1_v effB2_v dtA1_v dtA2_v dtC1_v dtC2_v fCont1_v fCont2_v isFin1_v isFin2_v step1_v step2_v
        heffB hdtAct (by dsimp only [dtC2_v, dtC1_v, dtA2_v, dtA1_v]; rw [hdtAct]; exact hdtClose) hflowCont hne_fin_step hstepped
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
      let eu := emitUnhandled adp0 vr0.world vr0.run.nextChannelId vr0.run.unhandledChs e.u dTau (l * t.amount) t.locus pKey vr0.run.sourceTag vr0.run.runId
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
      let eu := emitUnhandled adp0 vr0.world vr0.run.nextChannelId vr0.run.unhandledChs m dTau leak loc pKey vr0.run.sourceTag vr0.run.runId
      (vrLeakNode adp0 vr0 v d0 dTau isCont).world = eu.1 ∧
      (vrLeakNode adp0 vr0 v d0 dTau isCont).run =
        { vr0.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2
                     , nodeAcc := fun u => if u = v then vr0.run.nodeAcc u + (-leak) else vr0.run.nodeAcc u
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
    rw [scaleCoreNode_measure, rat_fclamp_zero_mul_left hlam, emitUnhandled_scale adp1 adp2 lam hlam hdim]
    refine ⟨rfl, ?_⟩
    simp only [ledgerUnhandled_scale]
    congr 1
    funext u; split
    · rw [Rat.mul_add, rat_mul_neg]
    · rfl

private theorem vrAccumulateHeadToNode_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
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
      let beta := if t.isContinuous && decide (gamma > 0) && decide (t.remDt > 0) then fclamp (decay.eval gamma t.remDt).2 0 1 else 1
      let kept := beta * t.amount
      let leaked := t.amount - kept
      let acc0 := vr0.run.nodeAcc v
      let p0 := if decide (leaked > 0) || !(decide (acc0 > 0) && decide (kept > 0)) then resolvePoolLocus adp0 vr0.world t.locus none (tokenWeightedLoci t 1) else (vr0.world, t.locus)
      let eu := emitUnhandled adp0 p0.1 vr0.run.nextChannelId vr0.run.unhandledChs m t.remDt leaked p0.2 (some (.nodeLeak v.val)) vr0.run.sourceTag vr0.run.runId
      let m2 := if acc0 > 0 ∧ kept > 0 then
                  let existingOpt := match vr0.run.nodeLocus v with | some oldL => some (oldL, acc0) | none => none
                  let (w1, ml) := resolvePoolLocus adp0 eu.1 p0.2 existingOpt (tokenWeightedLoci t beta)
                  (w1, some ml)
                else if acc0 > 0 then (eu.1, vr0.run.nodeLocus v) else (eu.1, some p0.2)
      (vrAccumulateHeadToNode adp0 decay vr0 gamma htok).world = m2.1 ∧
      (vrAccumulateHeadToNode adp0 decay vr0 gamma htok).run =
        { vr0.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2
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
  dsimp only [scaleRunState, scaleCoreGraph, scaleToken]
  rw [scaleCoreNode_measure]
  let beta0 : Rat := if t.isContinuous && decide (gamma > 0) && decide (t.remDt > 0) then fclamp (decay.eval gamma t.remDt).2 0 1 else 1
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
                 (cg.nodes t.targetNode).measure t.remDt (lam * t.amount - beta0 * (lam * t.amount)) p0.2
                 (some (.nodeLeak t.targetNode.val)) vr1.run.sourceTag vr1.run.runId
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
                 (cg.nodes t.targetNode).measure t.remDt (lam * t.amount - beta0 * (lam * t.amount)) p0.2
                 (some (.nodeLeak t.targetNode.val)) vr1.run.sourceTag vr1.run.runId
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
  let eu0 := emitUnhandled adp1 p0.1 vr1.run.nextChannelId vr1.run.unhandledChs (cg.nodes t.targetNode).measure t.remDt
               (t.amount - beta0 * t.amount) p0.2 (some (.nodeLeak t.targetNode.val)) vr1.run.sourceTag vr1.run.runId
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
  simp only [ledgerUnhandled_scale]
  congr 1
  funext u; split
  · rw [← Rat.mul_add]
  · rfl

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
  rw [scaleCoreNode_measure, allocateEdges_scale, routeAllocated_scale adp1 adp2 lam hlam hdim.1, emitUnhandled_scale adp1 adp2 lam hlam hdim]
  refine ⟨rfl, ?_⟩
  simp only [ledgerUnhandled_scale]
  congr 1
  funext u; split
  · rw [Rat.mul_add, rat_mul_neg]
  · rfl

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
        let eu := emitUnhandled adp0 vr0.world vr0.run.nextChannelId vr0.run.unhandledChs t.measureId dTau t.amount t.locus pKey vr0.run.sourceTag vr0.run.runId
        (vrRouteHeadInternal adp0 vr0 dTau qEps htok).world = eu.1 ∧
        (vrRouteHeadInternal adp0 vr0 dTau qEps htok).run =
          { vr0.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, pendingTokens := ts
                       , ledger := ledgerUnhandled vr0.run.ledger t.measureId t.amount }
      else
        let al := allocateEdges (coreOutEdges cg0 t.targetNode) t.amount
        let rt := routeAllocated adp0 vr0.world t.measureId t.locus t.isContinuous t.streamKey t.remDt al.1 vr0.run.intBufs ts (t.zeroHops + 1) t.refScale
        let eu := emitUnhandled adp0 rt.1 vr0.run.nextChannelId vr0.run.unhandledChs t.measureId dTau al.2 t.locus pKey vr0.run.sourceTag vr0.run.runId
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
    rw [coreOutEdges_scale, allocateEdges_scale, routeAllocated_scale adp1 adp2 lam hlam hdim.1,
        emitUnhandled_scale adp1 adp2 lam hlam hdim]
    exact ⟨rfl, by simp only [ledgerUnhandled_scale]; rfl⟩

private theorem vrStepOneIntBuf_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) (eid : Nat) :
    (vrStepOneIntBuf vr2 eid).world = (vrStepOneIntBuf vr1 eid).world ∧
    (vrStepOneIntBuf vr2 eid).run = scaleRunState lam (vrStepOneIntBuf vr1 eid).run := by
  unfold vrStepOneIntBuf; dsimp only; rw [hw, hr]; dsimp only [scaleRunState]
  rw [stepOneIntBufList_scale lam hlam]
  exact ⟨rfl, by simp [List.map_append]⟩

private theorem vrFeedHeadToOutCh_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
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
      (vrFeedHeadToOutCh adp0 vr0 htok cId params tB tickDt).world = (vrFeedHeadToOutChWorldRun adp0 vr0 t ts cId params tB tickDt).1 ∧
      (vrFeedHeadToOutCh adp0 vr0 htok cId params tB tickDt).run = (vrFeedHeadToOutChWorldRun adp0 vr0 t ts cId params tB tickDt).2 := by
    intro cg0 adp0 vr0 htok tB t ts heq
    unfold vrFeedHeadToOutCh; split
    · rename_i hnil; rw [heq] at hnil; cases hnil
    · rename_i t' ts' hcons; rw [heq] at hcons; cases hcons; exact ⟨rfl, rfl⟩
  rcases htok1 with ⟨t, ts, h1⟩
  have h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
    rw [hr]; simp [scaleRunState, h1]
  have hp1 := hproj adp1 vr1 ⟨t, ts, h1⟩ topoB t ts h1
  have hp2 := hproj adp2 vr2 htok2 (topoB.scale lam) (scaleToken lam t) (ts.map (scaleToken lam)) h2
  rw [hp1.1, hp1.2, hp2.1, hp2.2]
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
        { channel := mkCh vr1.run.runId vr1.run.nextChannelId, direction := .out
        , measureId := t.measureId, conceptId := some cId
        , params := params, topologyBandwidth := topoB, locus := p0.2, sourceTag := vr1.run.sourceTag }
      cases h1o : o1 p0.1
        { channel := mkCh vr1.run.runId vr1.run.nextChannelId, direction := .out
        , measureId := t.measureId, conceptId := some cId
        , params := params, topologyBandwidth := topoB, locus := p0.2, sourceTag := vr1.run.sourceTag } with
      | mk w1raw rep =>
        simp only [h1o] at hop
        dsimp only [p0] at hop
        simp only [hop]
        have hclose_rest :
            ∀ (w1' : W) (eb : Bandwidth Rat),
            (let fsk := if t.isContinuous = true then t.streamKey else StreamKey.outFlow vr1.run.nextChannelId
             let restAl := allocateEdges (coreExitEdges (scaleCoreGraph lam cg) t.targetNode .rest) (lam * t.amount)
             let rt := routeAllocated ⟨o2, s2, c2, m2, d2⟩ w1' t.measureId (rep.newLocus.getD p0.2) false fsk (clampNonneg (fmin t.remDt tickDt)) restAl.1 (vr1.run.intBufs.map (scaleIntBuf lam)) (ts.map (scaleToken lam)) (t.zeroHops + 1) (lam * t.refScale)
             let eu := emitUnhandled ⟨o2, s2, c2, m2, d2⟩ rt.1 (vr1.run.nextChannelId + 1) (vr1.run.unhandledChs.map (scaleUnhandledCh lam)) t.measureId (clampNonneg (fmin t.remDt tickDt)) restAl.2 (rep.newLocus.getD p0.2) none vr1.run.sourceTag vr1.run.runId
             let w2 := c2 eu.1 { channel := mkCh vr1.run.runId vr1.run.nextChannelId, direction := .out, measureId := t.measureId, conceptId := some cId, reason := .byWorld, params := params, locus := rep.newLocus.getD p0.2, sourceTag := vr1.run.sourceTag }
             let ch : OutChState nM nC nCV Locus := { channelId := vr1.run.nextChannelId, nodeId := t.targetNode, measureId := t.measureId, conceptId := cId, params := params, effB := clampBandwidth (eb.scale lam), q := 0, refScale := lam * t.refScale, locus := rep.newLocus.getD p0.2, streamKey := none, flowStreamKey := fsk, fedThisTick := true, steppedThisTick := true, closed := true, availDt := 0, zeroHops := t.zeroHops }
             (w2, { vr1.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, nodeAcc := fun v => lam * vr1.run.nodeAcc v, intBufs := rt.2.1, inChannels := vr1.run.inChannels.map (scaleInCh lam), outChannels := vr1.run.outChannels.map (scaleOutCh lam) ++ [ch], pendingTokens := rt.2.2, ledger := ledgerUnhandled (fun m => scaleLedger lam (vr1.run.ledger m)) t.measureId restAl.2 })) =
            (let fsk := if t.isContinuous = true then t.streamKey else StreamKey.outFlow vr1.run.nextChannelId
             let restAl := allocateEdges (coreExitEdges cg t.targetNode .rest) t.amount
             let rt := routeAllocated ⟨o1, s1, c1, m1, d1⟩ w1' t.measureId (rep.newLocus.getD p0.2) false fsk (clampNonneg (fmin t.remDt tickDt)) restAl.1 vr1.run.intBufs ts (t.zeroHops + 1) t.refScale
             let eu := emitUnhandled ⟨o1, s1, c1, m1, d1⟩ rt.1 (vr1.run.nextChannelId + 1) vr1.run.unhandledChs t.measureId (clampNonneg (fmin t.remDt tickDt)) restAl.2 (rep.newLocus.getD p0.2) none vr1.run.sourceTag vr1.run.runId
             let w2 := c1 eu.1 { channel := mkCh vr1.run.runId vr1.run.nextChannelId, direction := .out, measureId := t.measureId, conceptId := some cId, reason := .byWorld, params := params, locus := rep.newLocus.getD p0.2, sourceTag := vr1.run.sourceTag }
             let ch : OutChState nM nC nCV Locus := { channelId := vr1.run.nextChannelId, nodeId := t.targetNode, measureId := t.measureId, conceptId := cId, params := params, effB := clampBandwidth eb, q := 0, refScale := t.refScale, locus := rep.newLocus.getD p0.2, streamKey := none, flowStreamKey := fsk, fedThisTick := true, steppedThisTick := true, closed := true, availDt := 0, zeroHops := t.zeroHops }
             (w2, scaleRunState lam { vr1.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, intBufs := rt.2.1, outChannels := vr1.run.outChannels ++ [ch], pendingTokens := rt.2.2, ledger := ledgerUnhandled vr1.run.ledger t.measureId restAl.2 })) := by
          intro w1' eb
          simp only [coreExitEdges_scale, allocateEdges_scale]
          rw [routeAllocated_scale ⟨o1, s1, c1, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hdim.1,
              emitUnhandled_scale ⟨o1, s1, c1, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hdim,
              hdim.2.2.2.1, clampBandwidth_scale hlam]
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
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, scaleOutCh, clampBandwidth, bwScale_inf]
            rfl
        | finite b0 =>
          simp only [bwScale_finite]
          have hcb : clampBandwidth (.finite (lam * b0)) = (clampBandwidth (.finite b0)).scale lam := by
            simpa only [bwScale_finite] using clampBandwidth_scale hlam (.finite b0)
          by_cases hneg : b0 < 0
          · have hneg' : lam * b0 < 0 := (rat_mul_lt_zero_iff hlam).mpr hneg
            have hd := (hdim.2.2.2.2 w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.runId vr1.run.nextChannelId), reported := b0, clamped := 0 }).1 (Or.inl rfl)
            simp only [Rat.mul_zero] at hd
            simp only [hneg, hneg', ↓reduceIte, hd]
            cases rep.shouldClose with
            | true =>
              simp only [↓reduceIte]
              have h := hclose_rest (d1 w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.runId vr1.run.nextChannelId), reported := b0, clamped := 0 }) (.finite b0)
              simp only [bwScale_finite] at h
              exact h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, scaleOutCh, hcb]
              rfl
          · have hneg' : ¬ (lam * b0 < 0) := fun hp => hneg ((rat_mul_lt_zero_iff hlam).mp hp)
            simp only [hneg, hneg', ↓reduceIte]
            cases rep.shouldClose with
            | true =>
              simp only [↓reduceIte]
              have h := hclose_rest w1raw (.finite b0)
              simp only [bwScale_finite] at h
              exact h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, scaleOutCh, hcb]
              rfl
  exact ⟨by rw [hbody], by rw [hbody]⟩

private theorem vrPromotePassThrough_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrPromotePassThrough (scaleCoreGraph lam cg) vr2).world = (vrPromotePassThrough cg vr1).world ∧
    (vrPromotePassThrough (scaleCoreGraph lam cg) vr2).run =
      scaleRunState lam (vrPromotePassThrough cg vr1).run := by
  have hisp : ∀ t : Token nM nCV Locus,
      isPassThroughToken (scaleCoreGraph lam cg) (scaleToken lam t) = isPassThroughToken cg t := by
    intro t; unfold isPassThroughToken scaleCoreGraph scaleToken
    dsimp only
    have hisp_nd : ∀ nd : CoreNode nM nC,
        (decide (t.measureId ≠ (scaleCoreNode lam nd).measure) ||
          match scaleCoreNode lam nd with | .router _ => true | _ => false) =
        (decide (t.measureId ≠ nd.measure) ||
          match nd with | .router _ => true | _ => false) := by
      intro nd; cases nd <;> rfl
    exact hisp_nd (cg.nodes t.targetNode)
  have hex : ∀ ts : List (Token nM nCV Locus),
      extractFirst (isPassThroughToken (scaleCoreGraph lam cg)) (ts.map (scaleToken lam)) =
      (extractFirst (isPassThroughToken cg) ts).map (fun q => (scaleToken lam q.1, q.2.map (scaleToken lam))) := by
    intro ts; induction ts with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, extractFirst, hisp]
      cases isPassThroughToken cg x with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
        cases extractFirst (isPassThroughToken cg) xs <;> rfl
  have hex_eq : extractFirst (isPassThroughToken (scaleCoreGraph lam cg)) vr2.run.pendingTokens =
      (extractFirst (isPassThroughToken cg) vr1.run.pendingTokens).map
        (fun q => (scaleToken lam q.1, q.2.map (scaleToken lam))) := by
    rw [hr]; exact hex vr1.run.pendingTokens
  have hnone : ∀ {cg0 : CoreGraph nM nC nCV} (vr0 : VerifiedRun cg0 W Locus),
      extractFirst (isPassThroughToken cg0) vr0.run.pendingTokens = none →
      vrPromotePassThrough cg0 vr0 = vr0 := by
    intro cg0 vr0 hn; unfold vrPromotePassThrough; split
    · rfl
    · rename_i pt rest hs; rw [hn] at hs; cases hs
  have hsome : ∀ {cg0 : CoreGraph nM nC nCV} (vr0 : VerifiedRun cg0 W Locus)
      (pt : Token nM nCV Locus) (rest : List (Token nM nCV Locus)),
      extractFirst (isPassThroughToken cg0) vr0.run.pendingTokens = some (pt, rest) →
      (vrPromotePassThrough cg0 vr0).world = vr0.world ∧
      (vrPromotePassThrough cg0 vr0).run = { vr0.run with pendingTokens := pt :: rest } := by
    intro cg0 vr0 pt rest hs; unfold vrPromotePassThrough; split
    · rename_i hn; rw [hs] at hn; cases hn
    · rename_i pt' rest' hs'; rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl⟩
  cases h1 : extractFirst (isPassThroughToken cg) vr1.run.pendingTokens with
  | none =>
    have h2 : extractFirst (isPassThroughToken (scaleCoreGraph lam cg)) vr2.run.pendingTokens = none := by
      rw [hex_eq, h1]; rfl
    rw [hnone vr1 h1, hnone vr2 h2]; exact ⟨hw, hr⟩
  | some q =>
    rcases q with ⟨pt, rest⟩
    have h2 : extractFirst (isPassThroughToken (scaleCoreGraph lam cg)) vr2.run.pendingTokens =
        some (scaleToken lam pt, rest.map (scaleToken lam)) := by
      rw [hex_eq, h1]; rfl
    rw [(hsome vr1 pt rest h1).1, (hsome vr1 pt rest h1).2,
        (hsome vr2 _ _ h2).1, (hsome vr2 _ _ h2).2]
    rw [hw, hr]; simp [scaleRunState, List.map_cons]

private theorem vrCoalesceWithHead_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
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
      (xs.map (scaleToken lam)).foldl (fun a x => a + x.refScale) (lam * init) =
      lam * xs.foldl (fun a x => a + x.refScale) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, scaleToken, ← Rat.mul_add]; exact ih _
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
      have hr0 := hfold_ref (m :: ms) 0; rw [Rat.mul_zero] at hr0
      have hzh := hfold_zh (m :: ms) t.zeroHops
      have hdt := hfold_dt (m :: ms) t.remDt
      have hfl := hflat (t :: m :: ms)
      simp only [List.map_cons] at hfl ha0 hr0 hzh hdt
      have hzh' : List.foldl (fun a x => max a x.zeroHops) (scaleToken lam t).zeroHops (scaleToken lam m :: ms.map (scaleToken lam)) =
                  List.foldl (fun a x => max a x.zeroHops) t.zeroHops (m :: ms) := hzh
      have hdt' : List.foldl (fun a x => fmax a x.remDt) (scaleToken lam t).remDt (scaleToken lam m :: ms.map (scaleToken lam)) =
                  List.foldl (fun a x => fmax a x.remDt) t.remDt (m :: ms) := hdt
      rw [ha0, hr0, hzh', hdt', hfl]
      dsimp only [scaleToken]
      rw [maxWeightLocus_scale_invariant t.locus lam hlam]
      simp only [← Rat.mul_add]
  unfold vrCoalesceWithHead; dsimp only; rw [hw, hr, hcoal]
  exact ⟨rfl, by simp [scaleRunState, List.map_cons]⟩

private theorem vrDropHeadUnhandled_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h1 : vr1.run.pendingTokens = t :: ts)
    (h2 : vr2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam))
    (pk : Option UnhandledKey) :
    (vrDropHeadUnhandled adp2 vr2 (scaleToken lam t) (ts.map (scaleToken lam)) h2 pk).world =
      (vrDropHeadUnhandled adp1 vr1 t ts h1 pk).world ∧
    (vrDropHeadUnhandled adp2 vr2 (scaleToken lam t) (ts.map (scaleToken lam)) h2 pk).run =
      scaleRunState lam (vrDropHeadUnhandled adp1 vr1 t ts h1 pk).run := by
  unfold vrDropHeadUnhandled; dsimp only; rw [hw, hr]; dsimp only [scaleRunState, scaleToken]
  rw [emitUnhandled_scale adp1 adp2 lam hlam hdim]
  exact ⟨rfl, by simp [ledgerUnhandled_scale]⟩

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
      let t1 : Token nM nCV Locus := { t with amount := a1, refScale := frac1 * t.refScale, lociWeights := t.lociWeights.map (fun p => (p.1, frac1 * p.2)), remDt := tau0 }
      let t2 : Token nM nCV Locus := { t with amount := a2, refScale := frac2 * t.refScale, lociWeights := t.lociWeights.map (fun p => (p.1, frac2 * p.2)), remDt := remDt2 }
      (vrSplitHeadToken vr0 a1Raw tau0 remDt2 htok).world = vr0.world ∧
      (vrSplitHeadToken vr0 a1Raw tau0 remDt2 htok).run =
        { vr0.run with pendingTokens := if a2 = 0 then t1 :: ts else t1 :: t2 :: ts } := by
    intro cg0 vr0 a1Raw htok t ts heq
    rcases vr0 with ⟨w0, r0, inv0⟩
    cases r0; dsimp only at heq htok ⊢; subst heq
    exact ⟨rfl, rfl⟩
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
               (hsc_comm _).1, (hsc_comm _).2]
  · simp only [hz, ↓reduceIte, List.map_cons, scaleToken,
               (hsc_comm _).1, (hsc_comm _).2]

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

private theorem vrDropHeadUnhandled_congr {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    {t1 t2 : Token nM nCV Locus} {ts1 ts2 : List (Token nM nCV Locus)}
    (ht : t1 = t2) (hts : ts1 = ts2)
    (h1 : vr.run.pendingTokens = t1 :: ts1) (h2 : vr.run.pendingTokens = t2 :: ts2)
    (pk1 pk2 : Option UnhandledKey) (hpk : pk1 = pk2) :
    vrDropHeadUnhandled adp vr t1 ts1 h1 pk1 = vrDropHeadUnhandled adp vr t2 ts2 h2 pk2 := by
  subst ht; subst hts; subst hpk; rfl

private theorem vrResolveCascade_succ_nil {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (h : (vrPromotePassThrough cg vr).run.pendingTokens = []) :
    vrResolveCascade clex adp cfg vr tickDt (fuel' + 1) =
    let vrP := vrPromotePassThrough cg vr
    match (List.finRange nCV).find? (fun v =>
      match cg.nodes v with
      | .lif _ theta _ => decide (theta > 0 ∧ vrP.run.nodeAcc v ≥ theta)
      | _ => false) with
    | none => (vrP, fuel' + 1)
    | some v =>
      match cg.nodes v with
      | .lif _ theta _ =>
        if hfire : theta > 0 ∧ vrP.run.nodeAcc v ≥ theta then
          let fireLoc := (vrP.run.nodeLocus v).getD vrP.run.initLocus
          let vr1 := vrFireFromNode adp vrP v theta tickDt fireLoc (coreOutEdges cg v)
            ⟨Rat.le_of_lt hfire.1, hfire.2⟩
          vrResolveCascade clex adp cfg vr1 tickDt fuel'
        else (vrP, fuel' + 1)
      | _ => (vrP, fuel' + 1) := by
  conv => lhs; unfold vrResolveCascade
  dsimp only
  split
  · rfl
  · rename_i t ts hc; rw [h] at hc; cases hc

private theorem vrResolveCascade_succ_cons_ne {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : (vrPromotePassThrough cg vr).run.pendingTokens = t :: ts)
    (hne : t.measureId ≠ (cg.nodes t.targetNode).measure) :
    vrResolveCascade clex adp cfg vr tickDt (fuel' + 1) =
    let vrP := vrPromotePassThrough cg vr
    match clex.routes t.measureId (cg.nodes t.targetNode).measure with
    | some route => vrResolveCascade clex adp cfg (vrConvertHeadAlong adp vrP route.edges t.remDt) tickDt fuel'
    | none => vrResolveCascade clex adp cfg (vrDropHeadUnhandled adp vrP t ts h none) tickDt fuel' := by
  conv => lhs; unfold vrResolveCascade
  dsimp only
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i t' ts' hc
    have h' : t' = t ∧ ts' = ts := by rw [h] at hc; cases hc; exact ⟨rfl, rfl⟩
    rcases h' with ⟨ht, hts⟩; subst t'; subst ts'
    rw [dite_eq_left hne]
    cases clex.routes t.measureId (cg.nodes t.targetNode).measure <;> rfl

private theorem vrResolveCascade_succ_cons_router {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : (vrPromotePassThrough cg vr).run.pendingTokens = t :: ts)
    (heq : t.measureId = (cg.nodes t.targetNode).measure)
    (m : Fin nM) (hnd : cg.nodes t.targetNode = .router m) :
    vrResolveCascade clex adp cfg vr tickDt (fuel' + 1) =
    vrResolveCascade clex adp cfg (vrRouteHeadInternal adp (vrPromotePassThrough cg vr) t.remDt (clampNonneg cfg.quantumEpsilon) ⟨t, ts, h⟩) tickDt fuel' := by
  conv => lhs; unfold vrResolveCascade
  dsimp only
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i t' ts' hc
    have h' : t' = t ∧ ts' = ts := by rw [h] at hc; cases hc; exact ⟨rfl, rfl⟩
    rcases h' with ⟨ht, hts⟩; subst t'; subst ts'
    have hnn : ¬ (t.measureId ≠ (cg.nodes t.targetNode).measure) := fun hh => hh heq
    rw [dite_eq_right hnn]
    simp only [hnd]

private theorem vrResolveCascade_succ_cons_worldOut {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : (vrPromotePassThrough cg vr).run.pendingTokens = t :: ts)
    (heq : t.measureId = (cg.nodes t.targetNode).measure)
    (m : Fin nM) (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat)
    (hnd : cg.nodes t.targetNode = .worldOut m conceptId params topoB) :
    vrResolveCascade clex adp cfg vr tickDt (fuel' + 1) =
    let vrP := vrPromotePassThrough cg vr
    let vrC := vrCoalesceWithHead cg vrP t ts h
    let tC := (coalesceHeadTokens cg t ts).1
    let tsC := (coalesceHeadTokens cg t ts).2
    if (decide (tC.zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) &&
        decide (tC.amount < clampNonneg cfg.quantumEpsilon * tC.refScale)) = true then
      let pKey := if tC.isContinuous then some (.routerSpill t.targetNode.val tC.streamKey) else none
      vrResolveCascade clex adp cfg (vrDropHeadUnhandled adp vrC tC tsC rfl pKey) tickDt fuel'
    else
      vrResolveCascade clex adp cfg (vrFeedHeadToOutCh adp vrC ⟨tC, tsC, rfl⟩ conceptId params topoB tickDt) tickDt fuel' := by
  conv => lhs; unfold vrResolveCascade
  dsimp only
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i t' ts' hc
    have h' : t' = t ∧ ts' = ts := by rw [h] at hc; cases hc; exact ⟨rfl, rfl⟩
    rcases h' with ⟨ht, hts⟩; subst t'; subst ts'
    have hnn : ¬ (t.measureId ≠ (cg.nodes t.targetNode).measure) := fun hh => hh heq
    rw [dite_eq_right hnn]
    simp only [hnd]

private theorem vrResolveCascade_succ_cons_lif_fixed {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (hmode : cfg.stepMode = .fixed)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : (vrPromotePassThrough cg vr).run.pendingTokens = t :: ts)
    (heq : t.measureId = (cg.nodes t.targetNode).measure)
    (m : Fin nM) (theta gamma : Rat)
    (hnd : cg.nodes t.targetNode = .lif m theta gamma) :
    vrResolveCascade clex adp cfg vr tickDt (fuel' + 1) =
    let vrP := vrPromotePassThrough cg vr
    let vrC := vrCoalesceWithHead cg vrP t ts h
    let tC := (coalesceHeadTokens cg t ts).1
    let tsC := (coalesceHeadTokens cg t ts).2
    let hmC : tC.measureId = (cg.nodes tC.targetNode).measure := by
      have hm := coalesceHeadTokens_meta cg t ts; rw [hm.1, hm.2]; exact heq
    let vr1 := vrAccumulateHeadToNode adp cfg.decayModel vrC gamma ⟨tC, tsC, rfl, hmC⟩
    let fireRes := vrFireWhileReady adp t.targetNode theta tC.remDt vr1 fuel'
    vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel') := by
  conv => lhs; unfold vrResolveCascade
  dsimp only
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i t' ts' hc
    have h' : t' = t ∧ ts' = ts := by rw [h] at hc; cases hc; exact ⟨rfl, rfl⟩
    rcases h' with ⟨ht, hts⟩; subst t'; subst ts'
    have hnn : ¬ (t.measureId ≠ (cg.nodes t.targetNode).measure) := fun hh => hh heq
    rw [dite_eq_right hnn]
    simp only [hnd, hmode]

private theorem vrResolveCascade_succ_cons_lif_exact {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (hmode : cfg.stepMode = .exactSubstep)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : (vrPromotePassThrough cg vr).run.pendingTokens = t :: ts)
    (heq : t.measureId = (cg.nodes t.targetNode).measure)
    (m : Fin nM) (theta gamma : Rat)
    (hnd : cg.nodes t.targetNode = .lif m theta gamma) :
    vrResolveCascade clex adp cfg vr tickDt (fuel' + 1) =
    let vrP := vrPromotePassThrough cg vr
    let vrC := vrCoalesceWithHead cg vrP t ts h
    let tC := (coalesceHeadTokens cg t ts).1
    let a0 := vrC.run.nodeAcc t.targetNode
    if decide (theta > 0) && decide (a0 ≥ theta) then
      let fireRes := vrFireWhileReady adp t.targetNode theta tC.remDt vrC fuel'
      vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
    else
      let tStart := clampNonneg (tickDt - clampNonneg tC.remDt)
      let preDecay := clampNonneg (tStart - vrC.run.nodeDecayedDt t.targetNode)
      let vrPre := vrDecaySingleLifNode adp cfg vrC t.targetNode theta gamma preDecay tickDt
      match hpre : vrPre.run.pendingTokens with
      | [] => vrResolveCascade clex adp cfg vrPre tickDt fuel'
      | tP :: tsP =>
        if hmP : tP.measureId = (cg.nodes tP.targetNode).measure then
          let aPre := vrPre.run.nodeAcc t.targetNode
          let availDecay := clampNonneg (tickDt - vrPre.run.nodeDecayedDt t.targetNode)
          let effFullDecay := fmin (clampNonneg tP.remDt) availDecay
          if tP.isContinuous && decide (theta > 0) && decide (aPre < theta) && decide (tP.remDt > 0) && decide (tP.amount > 0) then
            let aFull := if decide (effFullDecay > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effFullDecay).1 0 1 else 1
            let bFull := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma tP.remDt).2 0 1 else 1
            let aEnd := aFull * aPre + bFull * tP.amount
            if aEnd ≥ theta then
              let tau0 := bisectLifCrossing cfg.decayModel availDecay theta gamma aPre tP.amount tP.remDt
              let remAfter := clampNonneg (tP.remDt - tau0)
              let amt1 := tP.amount * (tau0 / tP.remDt)
              let vrSp := vrSplitHeadToken vrPre amt1 tau0 remAfter ⟨tP, tsP, hpre⟩
              let vrDec := vrDecaySingleLifNode adp cfg vrSp t.targetNode theta gamma tau0 tickDt
              match hsp2 : vrDec.run.pendingTokens with
              | [] => vrResolveCascade clex adp cfg vrDec tickDt fuel'
              | t1 :: ts1 =>
                if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                  let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hsp2, hm1⟩
                  let fireRes := vrFireWhileReady adp t.targetNode theta remAfter vrAcc fuel'
                  vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
                else vrResolveCascade clex adp cfg vrDec tickDt fuel'
            else
              let vrDec := vrDecaySingleLifNode adp cfg vrPre t.targetNode theta gamma tP.remDt tickDt
              match hdec : vrDec.run.pendingTokens with
              | [] => vrResolveCascade clex adp cfg vrDec tickDt fuel'
              | t1 :: ts1 =>
                if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                  let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hdec, hm1⟩
                  let fireRes := vrFireWhileReady adp t.targetNode theta tP.remDt vrAcc fuel'
                  vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
                else vrResolveCascade clex adp cfg vrDec tickDt fuel'
          else
            let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrPre gamma ⟨tP, tsP, hpre, hmP⟩
            let fireRes := vrFireWhileReady adp t.targetNode theta tP.remDt vrAcc fuel'
            vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
        else vrResolveCascade clex adp cfg vrPre tickDt fuel' := by
  conv => lhs; unfold vrResolveCascade
  dsimp only
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i t' ts' hc
    have h' : t' = t ∧ ts' = ts := by rw [h] at hc; cases hc; exact ⟨rfl, rfl⟩
    rcases h' with ⟨ht, hts⟩; subst t'; subst ts'
    have hnn : ¬ (t.measureId ≠ (cg.nodes t.targetNode).measure) := fun hh => hh heq
    rw [dite_eq_right hnn]
    simp only [hnd, hmode]
    by_cases h0 : (decide (theta > 0) && decide ((vrCoalesceWithHead cg (vrPromotePassThrough cg vr) t ts h).run.nodeAcc t.targetNode ≥ theta)) = true
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
      let vrPre0 := vrDecaySingleLifNode adp cfg (vrCoalesceWithHead cg (vrPromotePassThrough cg vr) t ts h) t.targetNode theta gamma
        (clampNonneg (clampNonneg (tickDt - clampNonneg (coalesceHeadTokens cg t ts).1.remDt) - (vrCoalesceWithHead cg (vrPromotePassThrough cg vr) t ts h).run.nodeDecayedDt t.targetNode)) tickDt
      have hcasesPre : vrPre0.run.pendingTokens = [] ∨ ∃ tP tsP, vrPre0.run.pendingTokens = tP :: tsP := by
        cases vrPre0.run.pendingTokens with
        | nil => exact Or.inl rfl
        | cons a b => exact Or.inr ⟨a, b, rfl⟩
      rcases hcasesPre with hpre | ⟨tP, tsP, hpre⟩
      · apply Eq.trans (b := vrResolveCascade clex adp cfg vrPre0 tickDt fuel')
        · split
          · rfl
          · rename_i _ _ hc; rw [hpre] at hc; cases hc
        · symm; split
          · rfl
          · rename_i _ _ hc; rw [hpre] at hc; cases hc
      · have hstep_cons : ∀ (fL fR : VerifiedRun cg W Locus × Nat),
            (fL = if hmP : tP.measureId = (cg.nodes tP.targetNode).measure then
              let aPre := vrPre0.run.nodeAcc t.targetNode
              let availDecay := clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)
              let effFullDecay := fmin (clampNonneg tP.remDt) availDecay
              if tP.isContinuous && decide (theta > 0) && decide (aPre < theta) && decide (tP.remDt > 0) && decide (tP.amount > 0) then
                let aFull := if decide (effFullDecay > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effFullDecay).1 0 1 else 1
                let bFull := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma tP.remDt).2 0 1 else 1
                let aEnd := aFull * aPre + bFull * tP.amount
                if aEnd ≥ theta then
                  let tau0 := bisectLifCrossing cfg.decayModel availDecay theta gamma aPre tP.amount tP.remDt
                  let remAfter := clampNonneg (tP.remDt - tau0)
                  let amt1 := tP.amount * (tau0 / tP.remDt)
                  let vrSp := vrSplitHeadToken vrPre0 amt1 tau0 remAfter ⟨tP, tsP, hpre⟩
                  let vrDec := vrDecaySingleLifNode adp cfg vrSp t.targetNode theta gamma tau0 tickDt
                  match hsp2 : vrDec.run.pendingTokens with
                  | [] => vrResolveCascade clex adp cfg vrDec tickDt fuel'
                  | t1 :: ts1 =>
                    if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                      let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hsp2, hm1⟩
                      let fireRes := vrFireWhileReady adp t.targetNode theta remAfter vrAcc fuel'
                      vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
                    else vrResolveCascade clex adp cfg vrDec tickDt fuel'
                else
                  let vrDec := vrDecaySingleLifNode adp cfg vrPre0 t.targetNode theta gamma tP.remDt tickDt
                  match hdec : vrDec.run.pendingTokens with
                  | [] => vrResolveCascade clex adp cfg vrDec tickDt fuel'
                  | t1 :: ts1 =>
                    if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                      let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hdec, hm1⟩
                      let fireRes := vrFireWhileReady adp t.targetNode theta tP.remDt vrAcc fuel'
                      vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
                    else vrResolveCascade clex adp cfg vrDec tickDt fuel'
              else
                let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrPre0 gamma ⟨tP, tsP, hpre, hmP⟩
                let fireRes := vrFireWhileReady adp t.targetNode theta tP.remDt vrAcc fuel'
                vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
            else vrResolveCascade clex adp cfg vrPre0 tickDt fuel') →
            (fR = if hmP : tP.measureId = (cg.nodes tP.targetNode).measure then
              let aPre := vrPre0.run.nodeAcc t.targetNode
              let availDecay := clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)
              let effFullDecay := fmin (clampNonneg tP.remDt) availDecay
              if tP.isContinuous && decide (theta > 0) && decide (aPre < theta) && decide (tP.remDt > 0) && decide (tP.amount > 0) then
                let aFull := if decide (effFullDecay > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effFullDecay).1 0 1 else 1
                let bFull := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma tP.remDt).2 0 1 else 1
                let aEnd := aFull * aPre + bFull * tP.amount
                if aEnd ≥ theta then
                  let tau0 := bisectLifCrossing cfg.decayModel availDecay theta gamma aPre tP.amount tP.remDt
                  let remAfter := clampNonneg (tP.remDt - tau0)
                  let amt1 := tP.amount * (tau0 / tP.remDt)
                  let vrSp := vrSplitHeadToken vrPre0 amt1 tau0 remAfter ⟨tP, tsP, hpre⟩
                  let vrDec := vrDecaySingleLifNode adp cfg vrSp t.targetNode theta gamma tau0 tickDt
                  match hsp2 : vrDec.run.pendingTokens with
                  | [] => vrResolveCascade clex adp cfg vrDec tickDt fuel'
                  | t1 :: ts1 =>
                    if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                      let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hsp2, hm1⟩
                      let fireRes := vrFireWhileReady adp t.targetNode theta remAfter vrAcc fuel'
                      vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
                    else vrResolveCascade clex adp cfg vrDec tickDt fuel'
                else
                  let vrDec := vrDecaySingleLifNode adp cfg vrPre0 t.targetNode theta gamma tP.remDt tickDt
                  match hdec : vrDec.run.pendingTokens with
                  | [] => vrResolveCascade clex adp cfg vrDec tickDt fuel'
                  | t1 :: ts1 =>
                    if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                      let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hdec, hm1⟩
                      let fireRes := vrFireWhileReady adp t.targetNode theta tP.remDt vrAcc fuel'
                      vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
                    else vrResolveCascade clex adp cfg vrDec tickDt fuel'
              else
                let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrPre0 gamma ⟨tP, tsP, hpre, hmP⟩
                let fireRes := vrFireWhileReady adp t.targetNode theta tP.remDt vrAcc fuel'
                vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
            else vrResolveCascade clex adp cfg vrPre0 tickDt fuel') →
            fL = fR := fun _ _ hA hB => hA.trans hB.symm
        apply hstep_cons
        · split
          · rename_i hc; rw [hpre] at hc; cases hc
          · rename_i tP' tsP' hc
            have hp : tP' = tP ∧ tsP' = tsP := by rw [hpre] at hc; cases hc; exact ⟨rfl, rfl⟩
            rcases hp with ⟨_, _⟩; subst tP'; subst tsP'
            by_cases hmP : tP.measureId = (cg.nodes tP.targetNode).measure
            · rw [dite_eq_left hmP, dite_eq_left hmP]
              dsimp only
              by_cases hcont : (tP.isContinuous && decide (theta > 0) && decide (vrPre0.run.nodeAcc t.targetNode < theta) && decide (tP.remDt > 0) && decide (tP.amount > 0)) = true
              · rw [ite_eq_left hcont, ite_eq_left hcont]
                by_cases haE : (if (decide (fmin (clampNonneg tP.remDt) (clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)) > 0) && decide (gamma > 0)) = true then fclamp (cfg.decayModel.eval gamma (fmin (clampNonneg tP.remDt) (clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)))).1 0 1 else 1) * vrPre0.run.nodeAcc t.targetNode + (if decide (gamma > 0) = true then fclamp (cfg.decayModel.eval gamma tP.remDt).2 0 1 else 1) * tP.amount ≥ theta
                · rw [ite_eq_left haE, ite_eq_left haE]
                  let vrDec := vrDecaySingleLifNode adp cfg (vrSplitHeadToken vrPre0 (tP.amount * (bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)) theta gamma (vrPre0.run.nodeAcc t.targetNode) tP.amount tP.remDt / tP.remDt)) (bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)) theta gamma (vrPre0.run.nodeAcc t.targetNode) tP.amount tP.remDt) (clampNonneg (tP.remDt - bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)) theta gamma (vrPre0.run.nodeAcc t.targetNode) tP.amount tP.remDt)) ⟨tP, tsP, hpre⟩) t.targetNode theta gamma (bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)) theta gamma (vrPre0.run.nodeAcc t.targetNode) tP.amount tP.remDt) tickDt
                  have hcd : vrDec.run.pendingTokens = [] ∨ ∃ t1 ts1, vrDec.run.pendingTokens = t1 :: ts1 := by
                    cases vrDec.run.pendingTokens with | nil => exact Or.inl rfl | cons a b => exact Or.inr ⟨a, b, rfl⟩
                  rcases hcd with hd | ⟨t1, ts1, hd⟩
                  · apply Eq.trans (b := vrResolveCascade clex adp cfg vrDec tickDt fuel')
                    · split
                      · rfl
                      · rename_i _ _ hc2; rw [hd] at hc2; cases hc2
                    · symm; split
                      · rfl
                      · rename_i _ _ hc2; rw [hd] at hc2; cases hc2
                  · apply Eq.trans (b := if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then vrResolveCascade clex adp cfg (vrFireWhileReady adp t.targetNode theta (clampNonneg (tP.remDt - bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)) theta gamma (vrPre0.run.nodeAcc t.targetNode) tP.amount tP.remDt)) (vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hd, hm1⟩) fuel').1 tickDt (min (vrFireWhileReady adp t.targetNode theta (clampNonneg (tP.remDt - bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre0.run.nodeDecayedDt t.targetNode)) theta gamma (vrPre0.run.nodeAcc t.targetNode) tP.amount tP.remDt)) (vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hd, hm1⟩) fuel').2 fuel') else vrResolveCascade clex adp cfg vrDec tickDt fuel')
                    · split
                      · rename_i hc2; rw [hd] at hc2; cases hc2
                      · rename_i a b hc2
                        have ha : a = t1 ∧ b = ts1 := by rw [hd] at hc2; cases hc2; exact ⟨rfl, rfl⟩
                        rcases ha with ⟨_, _⟩; subst a; subst b; rfl
                    · symm; split
                      · rename_i hc2; rw [hd] at hc2; cases hc2
                      · rename_i a b hc2
                        have ha : a = t1 ∧ b = ts1 := by rw [hd] at hc2; cases hc2; exact ⟨rfl, rfl⟩
                        rcases ha with ⟨_, _⟩; subst a; subst b; rfl
                · rw [ite_eq_right haE, ite_eq_right haE]
                  let vrDec := vrDecaySingleLifNode adp cfg vrPre0 t.targetNode theta gamma tP.remDt tickDt
                  have hcd : vrDec.run.pendingTokens = [] ∨ ∃ t1 ts1, vrDec.run.pendingTokens = t1 :: ts1 := by
                    cases vrDec.run.pendingTokens with | nil => exact Or.inl rfl | cons a b => exact Or.inr ⟨a, b, rfl⟩
                  rcases hcd with hd | ⟨t1, ts1, hd⟩
                  · apply Eq.trans (b := vrResolveCascade clex adp cfg vrDec tickDt fuel')
                    · split
                      · rfl
                      · rename_i _ _ hc2; rw [hd] at hc2; cases hc2
                    · symm; split
                      · rfl
                      · rename_i _ _ hc2; rw [hd] at hc2; cases hc2
                  · apply Eq.trans (b := if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then vrResolveCascade clex adp cfg (vrFireWhileReady adp t.targetNode theta tP.remDt (vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hd, hm1⟩) fuel').1 tickDt (min (vrFireWhileReady adp t.targetNode theta tP.remDt (vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hd, hm1⟩) fuel').2 fuel') else vrResolveCascade clex adp cfg vrDec tickDt fuel')
                    · split
                      · rename_i hc2; rw [hd] at hc2; cases hc2
                      · rename_i a b hc2
                        have ha : a = t1 ∧ b = ts1 := by rw [hd] at hc2; cases hc2; exact ⟨rfl, rfl⟩
                        rcases ha with ⟨_, _⟩; subst a; subst b; rfl
                    · symm; split
                      · rename_i hc2; rw [hd] at hc2; cases hc2
                      · rename_i a b hc2
                        have ha : a = t1 ∧ b = ts1 := by rw [hd] at hc2; cases hc2; exact ⟨rfl, rfl⟩
                        rcases ha with ⟨_, _⟩; subst a; subst b; rfl
              · rw [ite_eq_right hcont, ite_eq_right hcont]
            · rw [dite_eq_right hmP, dite_eq_right hmP]
        · split
          · rename_i hc; rw [hpre] at hc; cases hc
          · rename_i tP' tsP' hc
            have hp : tP' = tP ∧ tsP' = tsP := by rw [hpre] at hc; cases hc; exact ⟨rfl, rfl⟩
            rcases hp with ⟨_, _⟩; subst tP'; subst tsP'; rfl

private theorem vrResolveCascade_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam) (tickDt : Rat) :
    ∀ (fuel : Nat) (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
      vr2.world = vr1.world → vr2.run = scaleRunState lam vr1.run →
      let r1 := vrResolveCascade clex adp1 cfg vr1 tickDt fuel
      let r2 := vrResolveCascade clex adp2 cfg vr2 tickDt fuel
      r2.1.world = r1.1.world ∧ r2.1.run = scaleRunState lam r1.1.run ∧ r2.2 = r1.2 := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro vr1 vr2 hw hr
    cases fuel with
    | zero => unfold vrResolveCascade; exact ⟨hw, hr, rfl⟩
    | succ fuel' =>
      dsimp only
      have hp := vrPromotePassThrough_scale lam vr1 vr2 hw hr
      let vrP1 := vrPromotePassThrough cg vr1
      let vrP2 := vrPromotePassThrough (scaleCoreGraph lam cg) vr2
      cases h1 : vrP1.run.pendingTokens with
      | nil =>
        have h2 : vrP2.run.pendingTokens = [] := by
          dsimp only [vrP2]; rw [hp.2]; simp [scaleRunState, vrP1, h1]
        rw [vrResolveCascade_succ_nil clex adp1 cfg vr1 tickDt fuel' h1,
            vrResolveCascade_succ_nil clex adp2 cfg vr2 tickDt fuel' h2]
        dsimp only
        have hfind :
            (List.finRange nCV).find? (fun v => match (scaleCoreGraph lam cg).nodes v with
              | .lif _ theta _ => decide (theta > 0 ∧ vrP2.run.nodeAcc v ≥ theta) | _ => false) =
            (List.finRange nCV).find? (fun v => match cg.nodes v with
              | .lif _ theta _ => decide (theta > 0 ∧ vrP1.run.nodeAcc v ≥ theta) | _ => false) := by
          have hpred : (fun v => match (scaleCoreGraph lam cg).nodes v with
              | .lif _ theta _ => decide (theta > 0 ∧ vrP2.run.nodeAcc v ≥ theta) | _ => false) =
            (fun v => match cg.nodes v with
              | .lif _ theta _ => decide (theta > 0 ∧ vrP1.run.nodeAcc v ≥ theta) | _ => false) := by
            funext v; dsimp only [vrP2]; rw [hp.2]; dsimp only [scaleCoreGraph, scaleRunState, vrP1]
            cases cg.nodes v with
            | router _ => rfl
            | worldOut _ _ _ _ => rfl
            | lif _ th _ =>
              simp only [scaleCoreNode]
              by_cases hc : th > 0 ∧ (vrPromotePassThrough cg vr1).run.nodeAcc v ≥ th
              · have hc2 : lam * th > 0 ∧ lam * (vrPromotePassThrough cg vr1).run.nodeAcc v ≥ lam * th :=
                  ⟨(rat_mul_gt_zero_iff hlam).mpr hc.1, (rat_mul_ge_mul_iff_left hlam).mpr hc.2⟩
                simp [hc, hc2]
              · have hc' : ¬ (lam * th > 0 ∧ lam * (vrPromotePassThrough cg vr1).run.nodeAcc v ≥ lam * th) :=
                  fun hh => hc ⟨(rat_mul_gt_zero_iff hlam).mp hh.1, (rat_mul_ge_mul_iff_left hlam).mp hh.2⟩
                simp [hc, hc']
          rw [hpred]
        rw [hfind]
        cases (List.finRange nCV).find? (fun v => match cg.nodes v with
          | .lif _ theta _ => decide (theta > 0 ∧ vrP1.run.nodeAcc v ≥ theta) | _ => false) with
        | none => exact ⟨hp.1, hp.2, rfl⟩
        | some v =>
          dsimp only
          have hnd_eq : (scaleCoreGraph lam cg).nodes v = scaleCoreNode lam (cg.nodes v) := rfl
          rw [hnd_eq]
          cases hnd : cg.nodes v with
          | router _ => simp only [scaleCoreNode]; exact ⟨hp.1, hp.2, trivial⟩
          | worldOut _ _ _ _ => simp only [scaleCoreNode]; exact ⟨hp.1, hp.2, trivial⟩
          | lif _ th gm =>
            simp only [scaleCoreNode]
            have hcond : (lam * th > 0 ∧ vrP2.run.nodeAcc v ≥ lam * th) ↔ (th > 0 ∧ vrP1.run.nodeAcc v ≥ th) := by
              dsimp only [vrP2]; rw [hp.2]; dsimp only [scaleRunState, vrP1]
              rw [rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]
            by_cases hc : th > 0 ∧ vrP1.run.nodeAcc v ≥ th
            · have hc2 : lam * th > 0 ∧ vrP2.run.nodeAcc v ≥ lam * th := hcond.mpr hc
              rw [dite_eq_left hc, dite_eq_left hc2]
              have hloc : vrP2.run.nodeLocus v = vrP1.run.nodeLocus v := by dsimp only [vrP2]; rw [hp.2]; rfl
              have hinit : vrP2.run.initLocus = vrP1.run.initLocus := by dsimp only [vrP2]; rw [hp.2]; rfl
              have hf := vrFireFromNode_scale adp1 adp2 lam hlam hdim vrP1 vrP2 hp.1 hp.2 v th tickDt
                           ((vrP1.run.nodeLocus v).getD vrP1.run.initLocus) (coreOutEdges cg v)
                           ⟨Rat.le_of_lt hc.1, hc.2⟩ ⟨Rat.le_of_lt hc2.1, hc2.2⟩
              have hfeq : vrFireFromNode adp2 vrP2 v (lam * th) tickDt ((vrP2.run.nodeLocus v).getD vrP2.run.initLocus)
                            (coreOutEdges (scaleCoreGraph lam cg) v) ⟨Rat.le_of_lt hc2.1, hc2.2⟩ =
                          vrFireFromNode adp2 vrP2 v (lam * th) tickDt ((vrP1.run.nodeLocus v).getD vrP1.run.initLocus)
                            ((coreOutEdges cg v).map (scaleCoreEdge lam)) ⟨Rat.le_of_lt hc2.1, hc2.2⟩ := by
                rw [hloc, hinit, coreOutEdges_scale]
              rw [hfeq]
              exact ih fuel' (Nat.lt_succ_self _) _ _ hf.1 hf.2
            · have hc2 : ¬ (lam * th > 0 ∧ vrP2.run.nodeAcc v ≥ lam * th) := fun hh => hc (hcond.mp hh)
              rw [dite_eq_right hc, dite_eq_right hc2]; exact ⟨hp.1, hp.2, rfl⟩
      | cons t ts =>
        have h2 : vrP2.run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam) := by
          dsimp only [vrP2]; rw [hp.2]; simp [scaleRunState, vrP1, h1]
        have hmeas_eq : ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure = (cg.nodes t.targetNode).measure :=
          scaleCoreNode_measure lam (cg.nodes t.targetNode)
        by_cases hne : t.measureId ≠ (cg.nodes t.targetNode).measure
        · have hne2 : (scaleToken lam t).measureId ≠ ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure := by
            rw [hmeas_eq]; exact hne
          rw [vrResolveCascade_succ_cons_ne clex adp1 cfg vr1 tickDt fuel' t ts h1 hne,
              vrResolveCascade_succ_cons_ne clex adp2 cfg vr2 tickDt fuel' (scaleToken lam t) (ts.map (scaleToken lam)) h2 hne2]
          dsimp only
          have htm : (scaleToken lam t).measureId = t.measureId := rfl
          have htdt : (scaleToken lam t).remDt = t.remDt := rfl
          rw [htm, hmeas_eq]
          cases clex.routes t.measureId (cg.nodes t.targetNode).measure with
          | some route =>
            rw [htdt]
            have hconv := vrConvertHeadAlong_scale adp1 adp2 lam hlam hdim route.edges t.remDt vrP1 vrP2 hp.1 hp.2
            exact ih fuel' (Nat.lt_succ_self _) _ _ hconv.1 hconv.2
          | none =>
            have hdrop := vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vrP1 vrP2 hp.1 hp.2 t ts h1 h2 none
            exact ih fuel' (Nat.lt_succ_self _) _ _ hdrop.1 hdrop.2
        · have heq : t.measureId = (cg.nodes t.targetNode).measure := Classical.byContradiction hne
          have heq2 : (scaleToken lam t).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure := by
            rw [hmeas_eq]; exact heq
          cases hnd : cg.nodes t.targetNode with
          | router m =>
            have hnd2 : (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode = .router m := by
              change scaleCoreNode lam (cg.nodes t.targetNode) = .router m; rw [hnd]; rfl
            rw [vrResolveCascade_succ_cons_router clex adp1 cfg vr1 tickDt fuel' t ts h1 heq m hnd,
                vrResolveCascade_succ_cons_router clex adp2 cfg vr2 tickDt fuel' (scaleToken lam t) (ts.map (scaleToken lam)) h2 heq2 m hnd2]
            have htdt : (scaleToken lam t).remDt = t.remDt := rfl
            rw [htdt]
            have hrt := vrRouteHeadInternal_scale adp1 adp2 lam hlam hdim vrP1 vrP2 hp.1 hp.2 t.remDt (clampNonneg cfg.quantumEpsilon) ⟨t, ts, h1⟩ ⟨_, _, h2⟩
            exact ih fuel' (Nat.lt_succ_self _) _ _ hrt.1 hrt.2
          | worldOut m conceptId params topoB =>
            have hnd2 : (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode = .worldOut m conceptId params (topoB.scale lam) := by
              change scaleCoreNode lam (cg.nodes t.targetNode) = _; rw [hnd]; rfl
            rw [vrResolveCascade_succ_cons_worldOut clex adp1 cfg vr1 tickDt fuel' t ts h1 heq m conceptId params topoB hnd,
                vrResolveCascade_succ_cons_worldOut clex adp2 cfg vr2 tickDt fuel' (scaleToken lam t) (ts.map (scaleToken lam)) h2 heq2 m conceptId params (topoB.scale lam) hnd2]
            dsimp only
            have hco := vrCoalesceWithHead_scale lam hlam vrP1 vrP2 hp.1 hp.2 t ts h1 h2
            let vrC1 := vrCoalesceWithHead cg vrP1 t ts h1
            let vrC2 := vrCoalesceWithHead (scaleCoreGraph lam cg) vrP2 (scaleToken lam t) (ts.map (scaleToken lam)) h2
            have htC_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1 =
                          scaleToken lam (coalesceHeadTokens cg t ts).1 := by
              have hrun := congrArg RunState.pendingTokens hco.2
              simp only [vrCoalesceWithHead, scaleRunState, List.map_cons, List.cons.injEq] at hrun
              exact hrun.1
            have htsC_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).2 =
                           (coalesceHeadTokens cg t ts).2.map (scaleToken lam) := by
              have hrun := congrArg RunState.pendingTokens hco.2
              simp only [vrCoalesceWithHead, scaleRunState, List.map_cons, List.cons.injEq] at hrun
              exact hrun.2
            let tC1 := (coalesceHeadTokens cg t ts).1
            let tsC1 := (coalesceHeadTokens cg t ts).2
            have hqcond_eq :
                (decide ((coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.zeroHops ≥ nCV) &&
                 decide (clampNonneg cfg.quantumEpsilon > 0) &&
                 decide ((coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.amount <
                   clampNonneg cfg.quantumEpsilon * (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.refScale)) =
                (decide (tC1.zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) &&
                 decide (tC1.amount < clampNonneg cfg.quantumEpsilon * tC1.refScale)) := by
              rw [htC_eq]; dsimp only [scaleToken, tC1]
              have hc : clampNonneg cfg.quantumEpsilon * (lam * (coalesceHeadTokens cg t ts).1.refScale) =
                        lam * (clampNonneg cfg.quantumEpsilon * (coalesceHeadTokens cg t ts).1.refScale) := by
                rw [← Rat.mul_assoc, Rat.mul_comm _ lam, Rat.mul_assoc]
              simp only [hc]
              by_cases h : (coalesceHeadTokens cg t ts).1.amount < clampNonneg cfg.quantumEpsilon * (coalesceHeadTokens cg t ts).1.refScale
              · simp [h, (rat_mul_lt_mul_iff_left hlam).mpr h]
              · have h' : ¬ (lam * (coalesceHeadTokens cg t ts).1.amount < lam * (clampNonneg cfg.quantumEpsilon * (coalesceHeadTokens cg t ts).1.refScale)) :=
                  fun hh => h ((rat_mul_lt_mul_iff_left hlam).mp hh)
                simp [h, h']
            rw [hqcond_eq]
            cases (decide (tC1.zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) &&
                   decide (tC1.amount < clampNonneg cfg.quantumEpsilon * tC1.refScale)) with
            | true =>
              simp only [↓reduceIte]
              have hdrop := vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vrC1 vrC2 hco.1 hco.2 tC1 tsC1 rfl (by rw [hco.2]; rfl)
                (if tC1.isContinuous then some (.routerSpill t.targetNode.val tC1.streamKey) else none)
              have hdrop' := vrDropHeadUnhandled_congr adp2 vrC2 htC_eq htsC_eq rfl (by rw [hco.2]; rfl)
                (if (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.isContinuous
                 then some (.routerSpill (scaleToken lam t).targetNode.val (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.streamKey) else none)
                (if tC1.isContinuous then some (.routerSpill t.targetNode.val tC1.streamKey) else none)
                (by rw [htC_eq]; rfl)
              rw [hdrop']
              exact ih fuel' (Nat.lt_succ_self _) _ _ hdrop.1 hdrop.2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hfeed := vrFeedHeadToOutCh_scale adp1 adp2 lam hlam hdim vrC1 vrC2 hco.1 hco.2
                ⟨tC1, tsC1, rfl⟩ ⟨_, _, rfl⟩ conceptId params topoB tickDt
              exact ih fuel' (Nat.lt_succ_self _) _ _ hfeed.1 hfeed.2
          | lif m theta gamma =>
            have hnd2 : (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode = .lif m (lam * theta) gamma := by
              change scaleCoreNode lam (cg.nodes t.targetNode) = _; rw [hnd]; rfl
            have hco := vrCoalesceWithHead_scale lam hlam vrP1 vrP2 hp.1 hp.2 t ts h1 h2
            let vrC1 := vrCoalesceWithHead cg vrP1 t ts h1
            let vrC2 := vrCoalesceWithHead (scaleCoreGraph lam cg) vrP2 (scaleToken lam t) (ts.map (scaleToken lam)) h2
            have htC_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1 =
                          scaleToken lam (coalesceHeadTokens cg t ts).1 := by
              have hrun := congrArg RunState.pendingTokens hco.2
              simp only [vrCoalesceWithHead, scaleRunState, List.map_cons, List.cons.injEq] at hrun
              exact hrun.1
            let tC1 := (coalesceHeadTokens cg t ts).1
            let tsC1 := (coalesceHeadTokens cg t ts).2
            have hrem_eq : (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1.remDt = tC1.remDt := by
              rw [htC_eq]; rfl
            have htn_eq : (scaleToken lam t).targetNode = t.targetNode := rfl
            cases hmode : cfg.stepMode with
            | fixed =>
              rw [vrResolveCascade_succ_cons_lif_fixed clex adp1 cfg hmode vr1 tickDt fuel' t ts h1 heq m theta gamma hnd,
                  vrResolveCascade_succ_cons_lif_fixed clex adp2 cfg hmode vr2 tickDt fuel' (scaleToken lam t) (ts.map (scaleToken lam)) h2 heq2 m (lam * theta) gamma hnd2]
              dsimp only
              rw [hrem_eq]
              let vrA1 := vrAccumulateHeadToNode adp1 cfg.decayModel vrC1 gamma
                ⟨tC1, tsC1, rfl, by have hm := coalesceHeadTokens_meta cg t ts; rw [hm.1, hm.2]; exact heq⟩
              let vrA2 := vrAccumulateHeadToNode adp2 cfg.decayModel vrC2 gamma
                ⟨_, _, rfl, by have hm := coalesceHeadTokens_meta (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))
                               rw [hm.1, hm.2]; exact heq2⟩
              have hacc := vrAccumulateHeadToNode_scale adp1 adp2 cfg.decayModel lam hlam hdim vrC1 vrC2 hco.1 hco.2 gamma
                ⟨tC1, tsC1, rfl, by have hm := coalesceHeadTokens_meta cg t ts; rw [hm.1, hm.2]; exact heq⟩
                ⟨_, _, rfl, by have hm := coalesceHeadTokens_meta (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))
                               rw [hm.1, hm.2]; exact heq2⟩
              have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim t.targetNode theta tC1.remDt fuel' vrA1 vrA2 hacc.1 hacc.2
              have hgoal := ih (min (vrFireWhileReady adp1 t.targetNode theta tC1.remDt vrA1 fuel').2 fuel') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _ _ hfw.1 hfw.2.1
              have hfw22 : (vrFireWhileReady adp2 (scaleToken lam t).targetNode (lam * theta) tC1.remDt vrA2 fuel').2 =
                           (vrFireWhileReady adp1 t.targetNode theta tC1.remDt vrA1 fuel').2 := hfw.2.2
              dsimp only [vrA1, vrA2, vrC1, vrC2, vrP1, vrP2, tC1, tsC1] at hfw22 hgoal ⊢
              rw [hfw22]; exact hgoal
            | exactSubstep =>
              have hEq1 := vrResolveCascade_succ_cons_lif_exact clex adp1 cfg hmode vr1 tickDt fuel' t ts h1 heq m theta gamma hnd
              have hEq2 := vrResolveCascade_succ_cons_lif_exact clex adp2 cfg hmode vr2 tickDt fuel' (scaleToken lam t) (ts.map (scaleToken lam)) h2 heq2 m (lam * theta) gamma hnd2
              dsimp only at hEq1 hEq2
              have ha0_eq : vrC2.run.nodeAcc t.targetNode = lam * vrC1.run.nodeAcc t.targetNode := by
                dsimp only [vrC2]; rw [hco.2]; rfl
              rw [hrem_eq] at hEq2
              have htn2 : (scaleToken lam t).targetNode = t.targetNode := rfl
              rw [htn2, ha0_eq] at hEq2
              have hfire0 : (decide (lam * theta > 0) && decide (lam * vrC1.run.nodeAcc t.targetNode ≥ lam * theta)) =
                            (decide (theta > 0) && decide (vrC1.run.nodeAcc t.targetNode ≥ theta)) := by
                by_cases h1t : theta > 0
                · by_cases h2t : vrC1.run.nodeAcc t.targetNode ≥ theta
                  · rw [decide_eq_true h1t, decide_eq_true h2t,
                        decide_eq_true ((rat_mul_gt_zero_iff hlam).mpr h1t),
                        decide_eq_true ((rat_mul_ge_mul_iff_left hlam).mpr h2t)]
                  · have h2f' : ¬ (lam * vrC1.run.nodeAcc t.targetNode ≥ lam * theta) :=
                      fun hh => h2t ((rat_mul_ge_mul_iff_left hlam).mp hh)
                    rw [decide_eq_true h1t, decide_eq_false h2t,
                        decide_eq_true ((rat_mul_gt_zero_iff hlam).mpr h1t), decide_eq_false h2f']
                · have h1f' : ¬ (lam * theta > 0) := fun hh => h1t ((rat_mul_gt_zero_iff hlam).mp hh)
                  rw [decide_eq_false h1t, decide_eq_false h1f']; rfl
              rw [hfire0] at hEq2
              cases hfireB : (decide (theta > 0) && decide (vrC1.run.nodeAcc t.targetNode ≥ theta)) with
              | true =>
                rw [hfireB] at hEq1 hEq2; simp only [↓reduceIte] at hEq1 hEq2
                rw [hEq1, hEq2]
                have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim t.targetNode theta tC1.remDt fuel' vrC1 vrC2 hco.1 hco.2
                dsimp only at hfw
                rw [hfw.2.2]
                exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _ _ hfw.1 hfw.2.1
              | false =>
                rw [hfireB] at hEq1 hEq2; simp only [Bool.false_eq_true, ↓reduceIte] at hEq1 hEq2
                have hdec_eq : vrC2.run.nodeDecayedDt t.targetNode = vrC1.run.nodeDecayedDt t.targetNode := by
                  dsimp only [vrC2]; rw [hco.2]; rfl
                rw [hdec_eq] at hEq2
                have hpre := vrDecaySingleLifNode_scale adp1 adp2 cfg lam hlam hdim vrC1 vrC2 hco.1 hco.2 t.targetNode theta gamma
                  (clampNonneg (clampNonneg (tickDt - clampNonneg tC1.remDt) - vrC1.run.nodeDecayedDt t.targetNode)) tickDt
                have hdec_tail : ∀ (vrDec1 : VerifiedRun cg W Locus) (vrDec2 : VerifiedRun (scaleCoreGraph lam cg) W Locus) (remF1 remF2 : Rat),
                    remF2 = remF1 →
                    vrDec2.world = vrDec1.world → vrDec2.run = scaleRunState lam vrDec1.run →
                    let r1 := match h1d : vrDec1.run.pendingTokens with
                      | [] => vrResolveCascade clex adp1 cfg vrDec1 tickDt fuel'
                      | t1 :: ts1 =>
                        if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                          let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec1 gamma ⟨t1, ts1, h1d, hm1⟩
                          let fireRes := vrFireWhileReady adp1 t.targetNode theta remF1 vrAcc fuel'
                          vrResolveCascade clex adp1 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                        else vrResolveCascade clex adp1 cfg vrDec1 tickDt fuel'
                    let r2 := match h2d : vrDec2.run.pendingTokens with
                      | [] => vrResolveCascade clex adp2 cfg vrDec2 tickDt fuel'
                      | t1 :: ts1 =>
                        if hm1 : t1.measureId = ((scaleCoreGraph lam cg).nodes t1.targetNode).measure then
                          let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec2 gamma ⟨t1, ts1, h2d, hm1⟩
                          let fireRes := vrFireWhileReady adp2 t.targetNode (lam * theta) remF2 vrAcc fuel'
                          vrResolveCascade clex adp2 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                        else vrResolveCascade clex adp2 cfg vrDec2 tickDt fuel'
                    r2.1.world = r1.1.world ∧ r2.1.run = scaleRunState lam r1.1.run ∧ r2.2 = r1.2 := by
                  intro vrDec1 vrDec2 remF1 remF2 hremF hwd hrd
                  subst remF2
                  intro r1 r2
                  have hcases : vrDec1.run.pendingTokens = [] ∨ ∃ t1 ts1, vrDec1.run.pendingTokens = t1 :: ts1 := by
                    cases vrDec1.run.pendingTokens with | nil => exact Or.inl rfl | cons a b => exact Or.inr ⟨a, b, rfl⟩
                  rcases hcases with h1d | ⟨t1, ts1, h1d⟩
                  · have h2d : vrDec2.run.pendingTokens = [] := by rw [hrd]; simp [scaleRunState, h1d]
                    have hr1 : r1 = vrResolveCascade clex adp1 cfg vrDec1 tickDt fuel' := by
                      dsimp only [r1]; split
                      · rfl
                      · rename_i _ _ hc; rw [h1d] at hc; cases hc
                    have hr2 : r2 = vrResolveCascade clex adp2 cfg vrDec2 tickDt fuel' := by
                      dsimp only [r2]; split
                      · rfl
                      · rename_i _ _ hc; rw [h2d] at hc; cases hc
                    rw [hr1, hr2]
                    exact ih fuel' (Nat.lt_succ_self _) vrDec1 vrDec2 hwd hrd
                  · have h2d : vrDec2.run.pendingTokens = scaleToken lam t1 :: ts1.map (scaleToken lam) := by
                      rw [hrd]; simp [scaleRunState, h1d]
                    have hr1 : r1 =
                        (if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                          let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec1 gamma ⟨t1, ts1, h1d, hm1⟩
                          let fireRes := vrFireWhileReady adp1 t.targetNode theta remF1 vrAcc fuel'
                          vrResolveCascade clex adp1 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                        else vrResolveCascade clex adp1 cfg vrDec1 tickDt fuel') := by
                      dsimp only [r1]; split
                      · rename_i hc; rw [h1d] at hc; cases hc
                      · rename_i t1' ts1' hc
                        have ht : t1' = t1 ∧ ts1' = ts1 := by rw [h1d] at hc; cases hc; exact ⟨rfl, rfl⟩
                        rcases ht with ⟨_, _⟩; subst t1'; subst ts1'; rfl
                    have hr2 : r2 =
                        (if hm1 : (scaleToken lam t1).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam t1).targetNode).measure then
                          let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec2 gamma ⟨scaleToken lam t1, ts1.map (scaleToken lam), h2d, hm1⟩
                          let fireRes := vrFireWhileReady adp2 t.targetNode (lam * theta) remF1 vrAcc fuel'
                          vrResolveCascade clex adp2 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                        else vrResolveCascade clex adp2 cfg vrDec2 tickDt fuel') := by
                      dsimp only [r2]; split
                      · rename_i hc; rw [h2d] at hc; cases hc
                      · rename_i t2' ts2' hc
                        have ht : t2' = scaleToken lam t1 ∧ ts2' = ts1.map (scaleToken lam) := by rw [h2d] at hc; cases hc; exact ⟨rfl, rfl⟩
                        rcases ht with ⟨_, _⟩; subst t2'; subst ts2'; rfl
                    rw [hr1, hr2]
                    by_cases hm1 : t1.measureId = (cg.nodes t1.targetNode).measure
                    · have hm1' : (scaleToken lam t1).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam t1).targetNode).measure := by
                        simpa [scaleCoreGraph, scaleToken, scaleCoreNode_measure] using hm1
                      rw [dite_eq_left hm1, dite_eq_left hm1']
                      let vrA1 := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec1 gamma ⟨t1, ts1, h1d, hm1⟩
                      let vrA2 := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec2 gamma ⟨_, _, h2d, hm1'⟩
                      have hacc := vrAccumulateHeadToNode_scale adp1 adp2 cfg.decayModel lam hlam hdim vrDec1 vrDec2 hwd hrd gamma ⟨t1, ts1, h1d, hm1⟩ ⟨_, _, h2d, hm1'⟩
                      have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim t.targetNode theta remF1 fuel' vrA1 vrA2 hacc.1 hacc.2
                      have hgoal := ih (min (vrFireWhileReady adp1 t.targetNode theta remF1 vrA1 fuel').2 fuel') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _ _ hfw.1 hfw.2.1
                      dsimp only [vrA1, vrA2] at hfw hgoal ⊢
                      simpa only [hfw.2.2] using hgoal
                    · have hm1' : ¬ ((scaleToken lam t1).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam t1).targetNode).measure) := by
                        simpa [scaleCoreGraph, scaleToken, scaleCoreNode_measure] using hm1
                      rw [dite_eq_right hm1, dite_eq_right hm1']
                      exact ih fuel' (Nat.lt_succ_self _) vrDec1 vrDec2 hwd hrd
                have hexact_tail : ∀ (vrPre1 : VerifiedRun cg W Locus) (vrPre2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
                    vrPre2.world = vrPre1.world → vrPre2.run = scaleRunState lam vrPre1.run →
                    let r1 := match hpre : vrPre1.run.pendingTokens with
                      | [] => vrResolveCascade clex adp1 cfg vrPre1 tickDt fuel'
                      | tP :: tsP =>
                        if hmP : tP.measureId = (cg.nodes tP.targetNode).measure then
                          let aPre := vrPre1.run.nodeAcc t.targetNode
                          let availDecay := clampNonneg (tickDt - vrPre1.run.nodeDecayedDt t.targetNode)
                          let effFullDecay := fmin (clampNonneg tP.remDt) availDecay
                          if tP.isContinuous && decide (theta > 0) && decide (aPre < theta) && decide (tP.remDt > 0) && decide (tP.amount > 0) then
                            let aFull := if decide (effFullDecay > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effFullDecay).1 0 1 else 1
                            let bFull := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma tP.remDt).2 0 1 else 1
                            let aEnd := aFull * aPre + bFull * tP.amount
                            if aEnd ≥ theta then
                              let tau0 := bisectLifCrossing cfg.decayModel availDecay theta gamma aPre tP.amount tP.remDt
                              let remAfter := clampNonneg (tP.remDt - tau0)
                              let amt1 := tP.amount * (tau0 / tP.remDt)
                              let vrSp := vrSplitHeadToken vrPre1 amt1 tau0 remAfter ⟨tP, tsP, hpre⟩
                              let vrDec := vrDecaySingleLifNode adp1 cfg vrSp t.targetNode theta gamma tau0 tickDt
                              match hsp2 : vrDec.run.pendingTokens with
                              | [] => vrResolveCascade clex adp1 cfg vrDec tickDt fuel'
                              | t1 :: ts1 =>
                                if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                                  let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec gamma ⟨t1, ts1, hsp2, hm1⟩
                                  let fireRes := vrFireWhileReady adp1 t.targetNode theta remAfter vrAcc fuel'
                                  vrResolveCascade clex adp1 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                                else vrResolveCascade clex adp1 cfg vrDec tickDt fuel'
                            else
                              let vrDec := vrDecaySingleLifNode adp1 cfg vrPre1 t.targetNode theta gamma tP.remDt tickDt
                              match hdec : vrDec.run.pendingTokens with
                              | [] => vrResolveCascade clex adp1 cfg vrDec tickDt fuel'
                              | t1 :: ts1 =>
                                if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                                  let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec gamma ⟨t1, ts1, hdec, hm1⟩
                                  let fireRes := vrFireWhileReady adp1 t.targetNode theta tP.remDt vrAcc fuel'
                                  vrResolveCascade clex adp1 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                                else vrResolveCascade clex adp1 cfg vrDec tickDt fuel'
                          else
                            let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrPre1 gamma ⟨tP, tsP, hpre, hmP⟩
                            let fireRes := vrFireWhileReady adp1 t.targetNode theta tP.remDt vrAcc fuel'
                            vrResolveCascade clex adp1 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                        else vrResolveCascade clex adp1 cfg vrPre1 tickDt fuel'
                    let r2 := match hpre : vrPre2.run.pendingTokens with
                      | [] => vrResolveCascade clex adp2 cfg vrPre2 tickDt fuel'
                      | tP :: tsP =>
                        if hmP : tP.measureId = ((scaleCoreGraph lam cg).nodes tP.targetNode).measure then
                          let aPre := vrPre2.run.nodeAcc t.targetNode
                          let availDecay := clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)
                          let effFullDecay := fmin (clampNonneg tP.remDt) availDecay
                          if tP.isContinuous && decide (lam * theta > 0) && decide (aPre < lam * theta) && decide (tP.remDt > 0) && decide (tP.amount > 0) then
                            let aFull := if decide (effFullDecay > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effFullDecay).1 0 1 else 1
                            let bFull := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma tP.remDt).2 0 1 else 1
                            let aEnd := aFull * aPre + bFull * tP.amount
                            if aEnd ≥ lam * theta then
                              let tau0 := bisectLifCrossing cfg.decayModel availDecay (lam * theta) gamma aPre tP.amount tP.remDt
                              let remAfter := clampNonneg (tP.remDt - tau0)
                              let amt1 := tP.amount * (tau0 / tP.remDt)
                              let vrSp := vrSplitHeadToken vrPre2 amt1 tau0 remAfter ⟨tP, tsP, hpre⟩
                              let vrDec := vrDecaySingleLifNode adp2 cfg vrSp t.targetNode (lam * theta) gamma tau0 tickDt
                              match hsp2 : vrDec.run.pendingTokens with
                              | [] => vrResolveCascade clex adp2 cfg vrDec tickDt fuel'
                              | t1 :: ts1 =>
                                if hm1 : t1.measureId = ((scaleCoreGraph lam cg).nodes t1.targetNode).measure then
                                  let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec gamma ⟨t1, ts1, hsp2, hm1⟩
                                  let fireRes := vrFireWhileReady adp2 t.targetNode (lam * theta) remAfter vrAcc fuel'
                                  vrResolveCascade clex adp2 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                                else vrResolveCascade clex adp2 cfg vrDec tickDt fuel'
                            else
                              let vrDec := vrDecaySingleLifNode adp2 cfg vrPre2 t.targetNode (lam * theta) gamma tP.remDt tickDt
                              match hdec : vrDec.run.pendingTokens with
                              | [] => vrResolveCascade clex adp2 cfg vrDec tickDt fuel'
                              | t1 :: ts1 =>
                                if hm1 : t1.measureId = ((scaleCoreGraph lam cg).nodes t1.targetNode).measure then
                                  let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec gamma ⟨t1, ts1, hdec, hm1⟩
                                  let fireRes := vrFireWhileReady adp2 t.targetNode (lam * theta) tP.remDt vrAcc fuel'
                                  vrResolveCascade clex adp2 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                                else vrResolveCascade clex adp2 cfg vrDec tickDt fuel'
                          else
                            let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrPre2 gamma ⟨tP, tsP, hpre, hmP⟩
                            let fireRes := vrFireWhileReady adp2 t.targetNode (lam * theta) tP.remDt vrAcc fuel'
                            vrResolveCascade clex adp2 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                        else vrResolveCascade clex adp2 cfg vrPre2 tickDt fuel'
                    r2.1.world = r1.1.world ∧ r2.1.run = scaleRunState lam r1.1.run ∧ r2.2 = r1.2 := by
                  intro vrPre1 vrPre2 hwP hrP
                  intro r1 r2
                  have hcases : vrPre1.run.pendingTokens = [] ∨ ∃ tP tsP, vrPre1.run.pendingTokens = tP :: tsP := by
                    cases vrPre1.run.pendingTokens with | nil => exact Or.inl rfl | cons a b => exact Or.inr ⟨a, b, rfl⟩
                  rcases hcases with hpre1 | ⟨tP, tsP, hpre1⟩
                  · have hpre2 : vrPre2.run.pendingTokens = [] := by rw [hrP]; simp [scaleRunState, hpre1]
                    have hr1 : r1 = vrResolveCascade clex adp1 cfg vrPre1 tickDt fuel' := by
                      dsimp only [r1]; split
                      · rfl
                      · rename_i _ _ hc; rw [hpre1] at hc; cases hc
                    have hr2 : r2 = vrResolveCascade clex adp2 cfg vrPre2 tickDt fuel' := by
                      dsimp only [r2]; split
                      · rfl
                      · rename_i _ _ hc; rw [hpre2] at hc; cases hc
                    rw [hr1, hr2]
                    exact ih fuel' (Nat.lt_succ_self _) vrPre1 vrPre2 hwP hrP
                  · have hpre2 : vrPre2.run.pendingTokens = scaleToken lam tP :: tsP.map (scaleToken lam) := by
                      rw [hrP]; simp [scaleRunState, hpre1]
                    have hr1 : r1 =
                        (if hmP : tP.measureId = (cg.nodes tP.targetNode).measure then
                          let aPre := vrPre1.run.nodeAcc t.targetNode
                          let availDecay := clampNonneg (tickDt - vrPre1.run.nodeDecayedDt t.targetNode)
                          let effFullDecay := fmin (clampNonneg tP.remDt) availDecay
                          if tP.isContinuous && decide (theta > 0) && decide (aPre < theta) && decide (tP.remDt > 0) && decide (tP.amount > 0) then
                            let aFull := if decide (effFullDecay > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effFullDecay).1 0 1 else 1
                            let bFull := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma tP.remDt).2 0 1 else 1
                            let aEnd := aFull * aPre + bFull * tP.amount
                            if aEnd ≥ theta then
                              let tau0 := bisectLifCrossing cfg.decayModel availDecay theta gamma aPre tP.amount tP.remDt
                              let remAfter := clampNonneg (tP.remDt - tau0)
                              let amt1 := tP.amount * (tau0 / tP.remDt)
                              let vrSp := vrSplitHeadToken vrPre1 amt1 tau0 remAfter ⟨tP, tsP, hpre1⟩
                              let vrDec := vrDecaySingleLifNode adp1 cfg vrSp t.targetNode theta gamma tau0 tickDt
                              match hsp2 : vrDec.run.pendingTokens with
                              | [] => vrResolveCascade clex adp1 cfg vrDec tickDt fuel'
                              | t1 :: ts1 =>
                                if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                                  let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec gamma ⟨t1, ts1, hsp2, hm1⟩
                                  let fireRes := vrFireWhileReady adp1 t.targetNode theta remAfter vrAcc fuel'
                                  vrResolveCascade clex adp1 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                                else vrResolveCascade clex adp1 cfg vrDec tickDt fuel'
                            else
                              let vrDec := vrDecaySingleLifNode adp1 cfg vrPre1 t.targetNode theta gamma tP.remDt tickDt
                              match hdec : vrDec.run.pendingTokens with
                              | [] => vrResolveCascade clex adp1 cfg vrDec tickDt fuel'
                              | t1 :: ts1 =>
                                if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                                  let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec gamma ⟨t1, ts1, hdec, hm1⟩
                                  let fireRes := vrFireWhileReady adp1 t.targetNode theta tP.remDt vrAcc fuel'
                                  vrResolveCascade clex adp1 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                                else vrResolveCascade clex adp1 cfg vrDec tickDt fuel'
                          else
                            let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrPre1 gamma ⟨tP, tsP, hpre1, hmP⟩
                            let fireRes := vrFireWhileReady adp1 t.targetNode theta tP.remDt vrAcc fuel'
                            vrResolveCascade clex adp1 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                        else vrResolveCascade clex adp1 cfg vrPre1 tickDt fuel') := by
                      dsimp only [r1]; split
                      · rename_i hc; rw [hpre1] at hc; cases hc
                      · rename_i tP' tsP' hc
                        have htP : tP' = tP ∧ tsP' = tsP := by rw [hpre1] at hc; cases hc; exact ⟨rfl, rfl⟩
                        rcases htP with ⟨_, _⟩; subst tP'; subst tsP'; rfl
                    have hr2 : r2 =
                        (if hmP : (scaleToken lam tP).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam tP).targetNode).measure then
                          let aPre := vrPre2.run.nodeAcc t.targetNode
                          let availDecay := clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)
                          let effFullDecay := fmin (clampNonneg (scaleToken lam tP).remDt) availDecay
                          if (scaleToken lam tP).isContinuous && decide (lam * theta > 0) && decide (aPre < lam * theta) && decide ((scaleToken lam tP).remDt > 0) && decide ((scaleToken lam tP).amount > 0) then
                            let aFull := if decide (effFullDecay > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effFullDecay).1 0 1 else 1
                            let bFull := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma (scaleToken lam tP).remDt).2 0 1 else 1
                            let aEnd := aFull * aPre + bFull * (scaleToken lam tP).amount
                            if aEnd ≥ lam * theta then
                              let tau0 := bisectLifCrossing cfg.decayModel availDecay (lam * theta) gamma aPre (scaleToken lam tP).amount (scaleToken lam tP).remDt
                              let remAfter := clampNonneg ((scaleToken lam tP).remDt - tau0)
                              let amt1 := (scaleToken lam tP).amount * (tau0 / (scaleToken lam tP).remDt)
                              let vrSp := vrSplitHeadToken vrPre2 amt1 tau0 remAfter ⟨scaleToken lam tP, tsP.map (scaleToken lam), hpre2⟩
                              let vrDec := vrDecaySingleLifNode adp2 cfg vrSp t.targetNode (lam * theta) gamma tau0 tickDt
                              match hsp2 : vrDec.run.pendingTokens with
                              | [] => vrResolveCascade clex adp2 cfg vrDec tickDt fuel'
                              | t1 :: ts1 =>
                                if hm1 : t1.measureId = ((scaleCoreGraph lam cg).nodes t1.targetNode).measure then
                                  let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec gamma ⟨t1, ts1, hsp2, hm1⟩
                                  let fireRes := vrFireWhileReady adp2 t.targetNode (lam * theta) remAfter vrAcc fuel'
                                  vrResolveCascade clex adp2 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                                else vrResolveCascade clex adp2 cfg vrDec tickDt fuel'
                            else
                              let vrDec := vrDecaySingleLifNode adp2 cfg vrPre2 t.targetNode (lam * theta) gamma (scaleToken lam tP).remDt tickDt
                              match hdec : vrDec.run.pendingTokens with
                              | [] => vrResolveCascade clex adp2 cfg vrDec tickDt fuel'
                              | t1 :: ts1 =>
                                if hm1 : t1.measureId = ((scaleCoreGraph lam cg).nodes t1.targetNode).measure then
                                  let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec gamma ⟨t1, ts1, hdec, hm1⟩
                                  let fireRes := vrFireWhileReady adp2 t.targetNode (lam * theta) (scaleToken lam tP).remDt vrAcc fuel'
                                  vrResolveCascade clex adp2 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                                else vrResolveCascade clex adp2 cfg vrDec tickDt fuel'
                          else
                            let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrPre2 gamma ⟨scaleToken lam tP, tsP.map (scaleToken lam), hpre2, hmP⟩
                            let fireRes := vrFireWhileReady adp2 t.targetNode (lam * theta) (scaleToken lam tP).remDt vrAcc fuel'
                            vrResolveCascade clex adp2 cfg fireRes.1 tickDt (min fireRes.2 fuel')
                        else vrResolveCascade clex adp2 cfg vrPre2 tickDt fuel') := by
                      dsimp only [r2]; split
                      · rename_i hc; rw [hpre2] at hc; cases hc
                      · rename_i tP2 tsP2 hc
                        have htP : tP2 = scaleToken lam tP ∧ tsP2 = tsP.map (scaleToken lam) := by rw [hpre2] at hc; cases hc; exact ⟨rfl, rfl⟩
                        rcases htP with ⟨_, _⟩; subst tP2; subst tsP2; rfl
                    rw [hr1, hr2]
                    by_cases hmP : tP.measureId = (cg.nodes tP.targetNode).measure
                    · have hmP2 : (scaleToken lam tP).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam tP).targetNode).measure := by
                        simpa [scaleCoreGraph, scaleToken, scaleCoreNode_measure] using hmP
                      rw [dite_eq_left hmP, dite_eq_left hmP2]
                      have hapre : vrPre2.run.nodeAcc t.targetNode = lam * vrPre1.run.nodeAcc t.targetNode := by rw [hrP]; rfl
                      have hdecP : vrPre2.run.nodeDecayedDt t.targetNode = vrPre1.run.nodeDecayedDt t.targetNode := by rw [hrP]; rfl
                      have hcont_eq :
                          ((scaleToken lam tP).isContinuous && decide (lam * theta > 0) && decide (vrPre2.run.nodeAcc t.targetNode < lam * theta) &&
                           decide ((scaleToken lam tP).remDt > 0) && decide ((scaleToken lam tP).amount > 0)) =
                          (tP.isContinuous && decide (theta > 0) && decide (vrPre1.run.nodeAcc t.targetNode < theta) &&
                           decide (tP.remDt > 0) && decide (tP.amount > 0)) := by
                        rw [hapre]
                        have h1' : decide (lam * theta > 0) = decide (theta > 0) := by
                          by_cases h : theta > 0
                          · simp [h, (rat_mul_gt_zero_iff hlam).mpr h]
                          · have hn : ¬ (lam * theta > 0) := fun hp => h ((rat_mul_gt_zero_iff hlam).mp hp)
                            simp [h, hn]
                        have h2' : decide (lam * vrPre1.run.nodeAcc t.targetNode < lam * theta) =
                                   decide (vrPre1.run.nodeAcc t.targetNode < theta) := by
                          by_cases h : vrPre1.run.nodeAcc t.targetNode < theta
                          · simp [h, (rat_mul_lt_mul_iff_left hlam).mpr h]
                          · have hn : ¬ (lam * vrPre1.run.nodeAcc t.targetNode < lam * theta) :=
                              fun hp => h ((rat_mul_lt_mul_iff_left hlam).mp hp)
                            simp [h, hn]
                        have h3' : decide ((scaleToken lam tP).amount > 0) = decide (tP.amount > 0) := by
                          dsimp only [scaleToken]
                          by_cases h : tP.amount > 0
                          · simp [h, (rat_mul_gt_zero_iff hlam).mpr h]
                          · have hn : ¬ (lam * tP.amount > 0) := fun hp => h ((rat_mul_gt_zero_iff hlam).mp hp)
                            simp [h, hn]
                        have h4' : decide ((scaleToken lam tP).remDt > 0) = decide (tP.remDt > 0) := rfl
                        have h5' : (scaleToken lam tP).isContinuous = tP.isContinuous := rfl
                        rw [h1', h2', h3', h4', h5']
                      by_cases hcontB : (tP.isContinuous && decide (theta > 0) && decide (vrPre1.run.nodeAcc t.targetNode < theta) &&
                             decide (tP.remDt > 0) && decide (tP.amount > 0)) = true
                      · rw [ite_eq_left hcontB, ite_eq_left (hcont_eq.trans hcontB)]
                        let aFull := if (decide (fmin (clampNonneg tP.remDt) (clampNonneg (tickDt - vrPre1.run.nodeDecayedDt t.targetNode)) > 0) && decide (gamma > 0)) = true
                                     then fclamp (cfg.decayModel.eval gamma (fmin (clampNonneg tP.remDt) (clampNonneg (tickDt - vrPre1.run.nodeDecayedDt t.targetNode)))).1 0 1 else 1
                        let bFull := if decide (gamma > 0) = true then fclamp (cfg.decayModel.eval gamma tP.remDt).2 0 1 else 1
                        have haEnd :
                            (if (decide (fmin (clampNonneg (scaleToken lam tP).remDt) (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) > 0) && decide (gamma > 0)) = true
                             then fclamp (cfg.decayModel.eval gamma (fmin (clampNonneg (scaleToken lam tP).remDt) (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)))).1 0 1 else 1) * vrPre2.run.nodeAcc t.targetNode +
                            (if decide (gamma > 0) = true then fclamp (cfg.decayModel.eval gamma (scaleToken lam tP).remDt).2 0 1 else 1) * (scaleToken lam tP).amount =
                            lam * (aFull * vrPre1.run.nodeAcc t.targetNode + bFull * tP.amount) := by
                          simp only [hapre, hdecP, scaleToken]
                          dsimp only [aFull, bFull]
                          rw [Rat.mul_add, ← Rat.mul_assoc aFull lam, Rat.mul_comm aFull lam, Rat.mul_assoc lam aFull,
                              ← Rat.mul_assoc bFull lam, Rat.mul_comm bFull lam, Rat.mul_assoc lam bFull]
                        by_cases hcross : aFull * vrPre1.run.nodeAcc t.targetNode + bFull * tP.amount ≥ theta
                        · have hcross2 :
                              (if (decide (fmin (clampNonneg (scaleToken lam tP).remDt) (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) > 0) && decide (gamma > 0)) = true
                               then fclamp (cfg.decayModel.eval gamma (fmin (clampNonneg (scaleToken lam tP).remDt) (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)))).1 0 1 else 1) * vrPre2.run.nodeAcc t.targetNode +
                              (if decide (gamma > 0) = true then fclamp (cfg.decayModel.eval gamma (scaleToken lam tP).remDt).2 0 1 else 1) * (scaleToken lam tP).amount ≥ lam * theta := by
                            rw [haEnd]; exact (rat_mul_ge_mul_iff_left hlam).mpr hcross
                          rw [ite_eq_left hcross, ite_eq_left hcross2]
                          have htau : bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) (lam * theta) gamma (vrPre2.run.nodeAcc t.targetNode) (scaleToken lam tP).amount (scaleToken lam tP).remDt =
                                      bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre1.run.nodeDecayedDt t.targetNode)) theta gamma (vrPre1.run.nodeAcc t.targetNode) tP.amount tP.remDt := by
                            rw [hdecP, hapre]; exact bisectLifCrossing_scale cfg.decayModel _ theta gamma _ tP.amount tP.remDt lam hlam
                          let tau0 := bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre1.run.nodeDecayedDt t.targetNode)) theta gamma (vrPre1.run.nodeAcc t.targetNode) tP.amount tP.remDt
                          have hsp_eq : vrSplitHeadToken vrPre2
                              ((scaleToken lam tP).amount * (bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) (lam * theta) gamma (vrPre2.run.nodeAcc t.targetNode) (scaleToken lam tP).amount (scaleToken lam tP).remDt / (scaleToken lam tP).remDt))
                              (bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) (lam * theta) gamma (vrPre2.run.nodeAcc t.targetNode) (scaleToken lam tP).amount (scaleToken lam tP).remDt)
                              (clampNonneg ((scaleToken lam tP).remDt - bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) (lam * theta) gamma (vrPre2.run.nodeAcc t.targetNode) (scaleToken lam tP).amount (scaleToken lam tP).remDt))
                              ⟨scaleToken lam tP, tsP.map (scaleToken lam), hpre2⟩ =
                              vrSplitHeadToken vrPre2 (lam * (tP.amount * (tau0 / tP.remDt))) tau0 (clampNonneg (tP.remDt - tau0)) ⟨scaleToken lam tP, tsP.map (scaleToken lam), hpre2⟩ := by
                            rw [htau]; dsimp only [scaleToken, tau0]; rw [Rat.mul_assoc]
                          have hsp := vrSplitHeadToken_scale lam hlam vrPre1 vrPre2 hwP hrP (tP.amount * (tau0 / tP.remDt)) tau0 (clampNonneg (tP.remDt - tau0)) ⟨tP, tsP, hpre1⟩ ⟨_, _, hpre2⟩
                          have hdec2 := vrDecaySingleLifNode_scale adp1 adp2 cfg lam hlam hdim _ _ hsp.1 hsp.2 t.targetNode theta gamma tau0 tickDt
                          have hdec_rw : vrDecaySingleLifNode adp2 cfg
                              (vrSplitHeadToken vrPre2
                                ((scaleToken lam tP).amount * (bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) (lam * theta) gamma (vrPre2.run.nodeAcc t.targetNode) (scaleToken lam tP).amount (scaleToken lam tP).remDt / (scaleToken lam tP).remDt))
                                (bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) (lam * theta) gamma (vrPre2.run.nodeAcc t.targetNode) (scaleToken lam tP).amount (scaleToken lam tP).remDt)
                                (clampNonneg ((scaleToken lam tP).remDt - bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) (lam * theta) gamma (vrPre2.run.nodeAcc t.targetNode) (scaleToken lam tP).amount (scaleToken lam tP).remDt))
                                ⟨scaleToken lam tP, tsP.map (scaleToken lam), hpre2⟩)
                              t.targetNode (lam * theta) gamma
                              (bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) (lam * theta) gamma (vrPre2.run.nodeAcc t.targetNode) (scaleToken lam tP).amount (scaleToken lam tP).remDt) tickDt =
                              vrDecaySingleLifNode adp2 cfg (vrSplitHeadToken vrPre2 (lam * (tP.amount * (tau0 / tP.remDt))) tau0 (clampNonneg (tP.remDt - tau0)) ⟨scaleToken lam tP, tsP.map (scaleToken lam), hpre2⟩) t.targetNode (lam * theta) gamma tau0 tickDt := by
                            rw [hsp_eq, htau]
                          have hrem_rw : clampNonneg ((scaleToken lam tP).remDt - bisectLifCrossing cfg.decayModel (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) (lam * theta) gamma (vrPre2.run.nodeAcc t.targetNode) (scaleToken lam tP).amount (scaleToken lam tP).remDt) =
                                         clampNonneg (tP.remDt - tau0) := by
                            rw [htau]; rfl
                          exact hdec_tail _ _ (clampNonneg (tP.remDt - tau0)) _ hrem_rw
                            (by rw [hdec_rw]; exact hdec2.1) (by rw [hdec_rw]; exact hdec2.2)
                        · have hcross2 : ¬ (
                              (if (decide (fmin (clampNonneg (scaleToken lam tP).remDt) (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)) > 0) && decide (gamma > 0)) = true
                               then fclamp (cfg.decayModel.eval gamma (fmin (clampNonneg (scaleToken lam tP).remDt) (clampNonneg (tickDt - vrPre2.run.nodeDecayedDt t.targetNode)))).1 0 1 else 1) * vrPre2.run.nodeAcc t.targetNode +
                              (if decide (gamma > 0) = true then fclamp (cfg.decayModel.eval gamma (scaleToken lam tP).remDt).2 0 1 else 1) * (scaleToken lam tP).amount ≥ lam * theta) := by
                            rw [haEnd]; exact fun hh => hcross ((rat_mul_ge_mul_iff_left hlam).mp hh)
                          rw [ite_eq_right hcross, ite_eq_right hcross2]
                          have hdec2 := vrDecaySingleLifNode_scale adp1 adp2 cfg lam hlam hdim vrPre1 vrPre2 hwP hrP t.targetNode theta gamma tP.remDt tickDt
                          exact hdec_tail _ _ tP.remDt (scaleToken lam tP).remDt rfl hdec2.1 hdec2.2
                      · have hcontB2 : ¬ (((scaleToken lam tP).isContinuous && decide (lam * theta > 0) && decide (vrPre2.run.nodeAcc t.targetNode < lam * theta) &&
                               decide ((scaleToken lam tP).remDt > 0) && decide ((scaleToken lam tP).amount > 0)) = true) :=
                          fun hh => hcontB (hcont_eq.symm.trans hh)
                        rw [ite_eq_right hcontB, ite_eq_right hcontB2]
                        let vrA1 := vrAccumulateHeadToNode adp1 cfg.decayModel vrPre1 gamma ⟨tP, tsP, hpre1, hmP⟩
                        let vrA2 := vrAccumulateHeadToNode adp2 cfg.decayModel vrPre2 gamma ⟨_, _, hpre2, hmP2⟩
                        have hacc2 := vrAccumulateHeadToNode_scale adp1 adp2 cfg.decayModel lam hlam hdim vrPre1 vrPre2 hwP hrP gamma ⟨tP, tsP, hpre1, hmP⟩ ⟨_, _, hpre2, hmP2⟩
                        have hfw := vrFireWhileReady_scale adp1 adp2 lam hlam hdim t.targetNode theta tP.remDt fuel' vrA1 vrA2 hacc2.1 hacc2.2
                        have hgoal := ih (min (vrFireWhileReady adp1 t.targetNode theta tP.remDt vrA1 fuel').2 fuel') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _ _ hfw.1 hfw.2.1
                        have hfw22 : (vrFireWhileReady adp2 t.targetNode (lam * theta) (scaleToken lam tP).remDt vrA2 fuel').2 =
                                     (vrFireWhileReady adp1 t.targetNode theta tP.remDt vrA1 fuel').2 := hfw.2.2
                        dsimp only [vrA1, vrA2] at hfw22 hgoal ⊢
                        rw [hfw22]; exact hgoal
                    · have hmP2 : ¬ ((scaleToken lam tP).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam tP).targetNode).measure) := by
                        simpa [scaleCoreGraph, scaleToken, scaleCoreNode_measure] using hmP
                      rw [dite_eq_right hmP, dite_eq_right hmP2]
                      exact ih fuel' (Nat.lt_succ_self _) vrPre1 vrPre2 hwP hrP
                rw [hEq1, hEq2]
                exact hexact_tail _ _ hpre.1 hpre.2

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
      let res := cg0.inEntries.foldl (fun (acc : W × List (InChState nM nCV Locus) × Nat) p =>
          let cid := acc.2.2
          let chHandle := mkCh vr0.run.runId cid
          let openInfo : ChannelOpenInfo nM nC Locus :=
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , params := [], topologyBandwidth := p.topoB, locus := vr0.run.initLocus, sourceTag := vr0.run.sourceTag }
          let (w1raw, rep) := adp0.openChannel acc.1 openInfo
          let w1 := match rep.effectiveB with
            | .finite b => if b < 0 then adp0.onDiagnostic w1raw { code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 } else w1raw
            | .infinite => w1raw
          let effB := clampBandwidth rep.effectiveB
          let loc1 := rep.newLocus.getD vr0.run.initLocus
          let closed0 := rep.shouldClose || decide (effB = .finite 0)
          let w2 := if closed0 then adp0.closeChannel w1
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , reason := .byWorld, params := [], locus := loc1, sourceTag := vr0.run.sourceTag } else w1
          let ch : InChState nM nCV Locus := { channelId := cid, targetNode := p.targetNode, measureId := p.measure, effB := effB, locus := loc1, closed := closed0 }
          (w2, acc.2.1 ++ [ch], cid + 1)) (vr0.world, [], vr0.run.nextChannelId)
      (vrEnsureInEntriesOpened adp0 vr0).world = res.1 ∧
      (vrEnsureInEntriesOpened adp0 vr0).run = { vr0.run with inEntriesOpened := true, nextChannelId := res.2.2, inChannels := res.2.1 } := by
    intro cg0 adp0 vr0 hf; unfold vrEnsureInEntriesOpened; simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
  cases hio : vr1.run.inEntriesOpened with
  | true =>
    rw [htrue adp1 vr1 hio, htrue adp2 vr2 (hop_eq.trans hio)]
    exact ⟨hw, hr⟩
  | false =>
    rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
    rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
    dsimp only [AdapterScalePair] at hdim
    rcases hdim with ⟨hm, ho, hs, rfl, hd⟩
    have hp1 := hfalse ⟨o1, s1, c2, m1, d1⟩ vr1 hio
    have hp2 := hfalse ⟨o2, s2, c2, m2, d2⟩ vr2 (hop_eq.trans hio)
    rw [hp1.1, hp1.2, hp2.1, hp2.2]
    have hrid : vr2.run.runId = vr1.run.runId := by rw [hr]; rfl
    have hiloc : vr2.run.initLocus = vr1.run.initLocus := by rw [hr]; rfl
    have hstag : vr2.run.sourceTag = vr1.run.sourceTag := by rw [hr]; rfl
    have hnid : vr2.run.nextChannelId = vr1.run.nextChannelId := by rw [hr]; rfl
    have hfold : ∀ (es : List (InEntryDef nM nCV)) (wA : W) (chsA : List (InChState nM nCV Locus)) (nidA : Nat),
        (es.map (scaleInEntry lam)).foldl (fun (acc : W × List (InChState nM nCV Locus) × Nat) p =>
          let cid := acc.2.2
          let chHandle := mkCh vr1.run.runId cid
          let openInfo : ChannelOpenInfo nM nC Locus :=
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , params := [], topologyBandwidth := p.topoB, locus := vr1.run.initLocus, sourceTag := vr1.run.sourceTag }
          let (w1raw, rep) := o2 acc.1 openInfo
          let w1 := match rep.effectiveB with
            | .finite b => if b < 0 then d2 w1raw { code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 } else w1raw
            | .infinite => w1raw
          let effB := clampBandwidth rep.effectiveB
          let loc1 := rep.newLocus.getD vr1.run.initLocus
          let closed0 := rep.shouldClose || decide (effB = .finite 0)
          let w2 := if closed0 then c2 w1
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1
          let ch : InChState nM nCV Locus := { channelId := cid, targetNode := p.targetNode, measureId := p.measure, effB := effB, locus := loc1, closed := closed0 }
          (w2, acc.2.1 ++ [ch], cid + 1)) (wA, chsA.map (scaleInCh lam), nidA) =
        let r := es.foldl (fun (acc : W × List (InChState nM nCV Locus) × Nat) p =>
          let cid := acc.2.2
          let chHandle := mkCh vr1.run.runId cid
          let openInfo : ChannelOpenInfo nM nC Locus :=
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , params := [], topologyBandwidth := p.topoB, locus := vr1.run.initLocus, sourceTag := vr1.run.sourceTag }
          let (w1raw, rep) := o1 acc.1 openInfo
          let w1 := match rep.effectiveB with
            | .finite b => if b < 0 then d1 w1raw { code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 } else w1raw
            | .infinite => w1raw
          let effB := clampBandwidth rep.effectiveB
          let loc1 := rep.newLocus.getD vr1.run.initLocus
          let closed0 := rep.shouldClose || decide (effB = .finite 0)
          let w2 := if closed0 then c2 w1
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1
          let ch : InChState nM nCV Locus := { channelId := cid, targetNode := p.targetNode, measureId := p.measure, effB := effB, locus := loc1, closed := closed0 }
          (w2, acc.2.1 ++ [ch], cid + 1)) (wA, chsA, nidA)
        (r.1, r.2.1.map (scaleInCh lam), r.2.2) := by
      intro es; induction es with
      | nil => intros; rfl
      | cons p ps ih =>
        intro wA chsA nidA
        simp only [List.map_cons, List.foldl_cons, scaleInEntry]
        have hop := ho wA
          { channel := mkCh vr1.run.runId nidA, direction := .inp, measureId := p.measure, conceptId := none
          , params := [], topologyBandwidth := p.topoB, locus := vr1.run.initLocus, sourceTag := vr1.run.sourceTag }
        cases h1 : o1 wA
          { channel := mkCh vr1.run.runId nidA, direction := .inp, measureId := p.measure, conceptId := none
          , params := [], topologyBandwidth := p.topoB, locus := vr1.run.initLocus, sourceTag := vr1.run.sourceTag } with
        | mk w1raw rep =>
          simp only [h1] at hop
          rw [hop]
          dsimp only
          have hw1 :
              (match rep.effectiveB.scale lam with
               | .finite b => if b < 0 then d2 w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.runId nidA), reported := b, clamped := 0 } else w1raw
               | .infinite => w1raw) =
              (match rep.effectiveB with
               | .finite b => if b < 0 then d1 w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.runId nidA), reported := b, clamped := 0 } else w1raw
               | .infinite => w1raw) := by
            cases rep.effectiveB with
            | infinite => rfl
            | finite b =>
              simp only [bwScale_finite]
              by_cases hn : b < 0
              · simp only [hn, (rat_mul_lt_zero_iff hlam).mpr hn, ↓reduceIte]
                have hdiag := (hd w1raw { code := .bandwidthClamped, channel := some (mkCh vr1.run.runId nidA), reported := b, clamped := 0 }).1 (Or.inl rfl)
                simpa [Rat.mul_zero] using hdiag
              · have hn' : ¬ (lam * b < 0) := fun hp => hn ((rat_mul_lt_zero_iff hlam).mp hp)
                simp only [hn, hn', ↓reduceIte]
          simp only [hw1, clampBandwidth_scale hlam, bandwidth_scale_eq_zero_iff hlam]
          have hsnoc : chsA.map (scaleInCh lam) ++
              [({ channelId := nidA, targetNode := p.targetNode, measureId := p.measure
                , effB := (clampBandwidth rep.effectiveB).scale lam
                , locus := rep.newLocus.getD vr1.run.initLocus
                , closed := rep.shouldClose || decide (clampBandwidth rep.effectiveB = .finite 0) } : InChState nM nCV Locus)] =
              (chsA ++ [({ channelId := nidA, targetNode := p.targetNode, measureId := p.measure
                         , effB := clampBandwidth rep.effectiveB
                         , locus := rep.newLocus.getD vr1.run.initLocus
                         , closed := rep.shouldClose || decide (clampBandwidth rep.effectiveB = .finite 0) } : InChState nM nCV Locus)]).map (scaleInCh lam) := by
            rw [List.map_append, List.map_singleton]; rfl
          rw [hsnoc]
          exact ih _ _ (nidA + 1)
    have hf := hfold cg.inEntries vr1.world [] vr1.run.nextChannelId
    simp only [List.map_nil] at hf
    have hfold_eq :
        (scaleCoreGraph lam cg).inEntries.foldl (fun (acc : W × List (InChState nM nCV Locus) × Nat) p =>
          let cid := acc.2.2
          let chHandle := mkCh vr2.run.runId cid
          let openInfo : ChannelOpenInfo nM nC Locus :=
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , params := [], topologyBandwidth := p.topoB, locus := vr2.run.initLocus, sourceTag := vr2.run.sourceTag }
          let (w1raw, rep) := o2 acc.1 openInfo
          let w1 := match rep.effectiveB with
            | .finite b => if b < 0 then d2 w1raw { code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 } else w1raw
            | .infinite => w1raw
          let effB := clampBandwidth rep.effectiveB
          let loc1 := rep.newLocus.getD vr2.run.initLocus
          let closed0 := rep.shouldClose || decide (effB = .finite 0)
          let w2 := if closed0 then c2 w1
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag } else w1
          let ch : InChState nM nCV Locus := { channelId := cid, targetNode := p.targetNode, measureId := p.measure, effB := effB, locus := loc1, closed := closed0 }
          (w2, acc.2.1 ++ [ch], cid + 1)) (vr2.world, [], vr2.run.nextChannelId) =
        let r := cg.inEntries.foldl (fun (acc : W × List (InChState nM nCV Locus) × Nat) p =>
          let cid := acc.2.2
          let chHandle := mkCh vr1.run.runId cid
          let openInfo : ChannelOpenInfo nM nC Locus :=
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , params := [], topologyBandwidth := p.topoB, locus := vr1.run.initLocus, sourceTag := vr1.run.sourceTag }
          let (w1raw, rep) := o1 acc.1 openInfo
          let w1 := match rep.effectiveB with
            | .finite b => if b < 0 then d1 w1raw { code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 } else w1raw
            | .infinite => w1raw
          let effB := clampBandwidth rep.effectiveB
          let loc1 := rep.newLocus.getD vr1.run.initLocus
          let closed0 := rep.shouldClose || decide (effB = .finite 0)
          let w2 := if closed0 then c2 w1
            { channel := chHandle, direction := .inp, measureId := p.measure, conceptId := none
            , reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1
          let ch : InChState nM nCV Locus := { channelId := cid, targetNode := p.targetNode, measureId := p.measure, effB := effB, locus := loc1, closed := closed0 }
          (w2, acc.2.1 ++ [ch], cid + 1)) (vr1.world, [], vr1.run.nextChannelId)
        (r.1, r.2.1.map (scaleInCh lam), r.2.2) := by
      simp only [hw, hrid, hiloc, hstag, hnid, scaleCoreGraph]
      exact hf
    refine ⟨by rw [hfold_eq], ?_⟩
    dsimp only
    rw [hfold_eq, hr]
    rfl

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
          { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := 0, budget := .finite 0, locus := ch.locus, sourceTag := vr1.run.sourceTag }
        rw [bwScale_finite, Rat.mul_zero] at hst
        cases h1 : s1 vr1.world
          { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := 0, budget := .finite 0, locus := ch.locus, sourceTag := vr1.run.sourceTag } with
        | mk w1raw rep =>
          simp only [h1] at hst
          have hw1 :
              (if lam * rep.amount ≠ 0 then d2 w1raw { code := .suppliedClamped, channel := some (mkCh vr1.run.runId ch.channelId), reported := lam * rep.amount, clamped := 0 } else w1raw) =
              (if rep.amount ≠ 0 then d1 w1raw { code := .suppliedClamped, channel := some (mkCh vr1.run.runId ch.channelId), reported := rep.amount, clamped := 0 } else w1raw) := by
            by_cases hnz : rep.amount ≠ 0
            · have hnz' : lam * rep.amount ≠ 0 := fun hh => hnz ((rat_mul_eq_zero_iff hlam).mp hh)
              rw [ite_eq_left hnz, ite_eq_left hnz']
              have hd := (hdim.2.2.2.2 w1raw { code := .suppliedClamped, channel := some (mkCh vr1.run.runId ch.channelId), reported := rep.amount, clamped := 0 }).1 (Or.inr (Or.inl rfl))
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
          { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := 0, budget := .finite 0, locus := ch.locus, sourceTag := vr1.run.sourceTag }
        rw [bwScale_finite, Rat.mul_zero] at hst
        cases h1 : s1 vr1.world
          { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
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
          let chHandle := mkCh rA1.runId ch.channelId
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
          { channel := mkCh rA1.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
          , locus := ch.locus, sourceTag := rA1.sourceTag }
        rw [bwScale_inf] at hst
        cases h1 : s1 wA1
          { channel := mkCh rA1.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
          , locus := ch.locus, sourceTag := rA1.sourceTag } with
        | mk wRaw rep =>
          simp only [h1] at hst
          simp only [hst]
          rw [rat_clampNonneg_mul_left hlam]
          have hw' :
              (if lam * rep.amount < 0 then d2 wRaw { code := .suppliedClamped, channel := some (mkCh rA1.runId ch.channelId), reported := lam * rep.amount, clamped := 0 } else wRaw) =
              (if rep.amount < 0 then d1 wRaw { code := .suppliedClamped, channel := some (mkCh rA1.runId ch.channelId), reported := rep.amount, clamped := 0 } else wRaw) := by
            by_cases hn : rep.amount < 0
            · simp only [hn, (rat_mul_lt_zero_iff hlam).mpr hn, ↓reduceIte]
              have hd := (hdim.2.2.2.2 wRaw { code := .suppliedClamped, channel := some (mkCh rA1.runId ch.channelId), reported := rep.amount, clamped := 0 }).1 (Or.inr (Or.inl rfl))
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
            { channel := mkCh rA1.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
            , locus := ch.locus, sourceTag := rA1.sourceTag }
          rw [bwScale_finite] at hst
          cases h1 : s1 wA1
            { channel := mkCh rA1.runId ch.channelId, direction := .inp, measureId := ch.measureId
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
              rw [(hdim.2.2.2.2 wRaw { code := .suppliedClamped, channel := some (mkCh rA1.runId ch.channelId)
                                     , reported := rep.amount, clamped := fclamp rep.amount 0 (b * clampNonneg dTau) }).1 (Or.inr (Or.inl rfl))]
            · have hcl' : ¬ (lam * rep.amount < 0 ∨ lam * rep.amount > lam * (b * clampNonneg dTau)) :=
                fun hh => hcl (hcond.mp hh)
              simp only [hcl, hcl', ↓reduceIte]
        · have hcap' : ¬ (lam * (b * clampNonneg dTau) > 0) := fun hp => hcap ((rat_mul_pos_iff hlam).mp hp)
          simp [hcap, hcap', Rat.mul_zero]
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
            c2 w1 { channel := mkCh vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag }
           else w1) =
          (if isCl = true then
            c1 w1 { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag }
           else w1) := by
        intro w1 loc1 isCl; rw [hrid, hstag, hdim.2.2.2.1]
      dsimp only [scaleInCh]
      have hcasesB : ch.effB = .infinite ∨ ∃ b, ch.effB = .finite b := by
        cases ch.effB with
        | infinite => exact Or.inl rfl
        | finite b => exact Or.inr ⟨b, rfl⟩
      rcases hcasesB with hB | ⟨b, hB⟩
      · simp only [hB, bwScale_inf]
        have hs := hdim.2.2.1 vr1.world
          { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
          , locus := ch.locus, sourceTag := vr1.run.sourceTag }
        simp only [bwScale_inf] at hs
        have hs2 : s2 vr1.world
            { channel := mkCh vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
            , locus := ch.locus, sourceTag := vr2.run.sourceTag } =
            let r := s1 vr1.world
              { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
              , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
              , locus := ch.locus, sourceTag := vr1.run.sourceTag }
            (r.1, { r.2 with amount := lam * r.2.amount }) := by rw [hrid, hstag]; exact hs
        let s1v := s1 vr1.world
          { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
          , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite
          , locus := ch.locus, sourceTag := vr1.run.sourceTag }
        simp only [hs2]
        have hw' :
            (if lam * s1v.2.amount < 0 then
              d2 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr2.run.runId ch.channelId), reported := lam * s1v.2.amount, clamped := 0 }
             else s1v.1) =
            (if s1v.2.amount < 0 then
              d1 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr1.run.runId ch.channelId), reported := s1v.2.amount, clamped := 0 }
             else s1v.1) := by
          rw [hrid]
          by_cases hneg : s1v.2.amount < 0
          · simp only [hneg, (rat_mul_lt_zero_iff hlam).mpr hneg, ↓reduceIte]
            have hd := (hdim.2.2.2.2 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr1.run.runId ch.channelId), reported := s1v.2.amount, clamped := 0 }).1 (Or.inr (Or.inl rfl))
            simpa [Rat.mul_zero] using hd
          · have hneg' : ¬ (lam * s1v.2.amount < 0) := fun hp => hneg ((rat_mul_lt_zero_iff hlam).mp hp)
            simp only [hneg, hneg', ↓reduceIte]
        have hcl : clampNonneg (lam * s1v.2.amount) = lam * clampNonneg s1v.2.amount := rat_clampNonneg_mul_left hlam
        have hstep_res : ∀ (w1' : W) (sup1 : Rat) (loc1 : Locus) (isCl : Bool)
            (inv2 : RunInv (scaleCoreGraph lam cg) { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) })
            (inv1 : RunInv cg { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }),
            let vr2' : VerifiedRun (scaleCoreGraph lam cg) W Locus :=
              if hsup : lam * sup1 > 0 then
                vrInflow { world := if isCl = true then c2 w1' { channel := mkCh vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag } else w1', run := { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv2 } ch.targetNode ch.measureId (lam * sup1) loc1 (!isCl) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
              else { world := if isCl = true then c2 w1' { channel := mkCh vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag } else w1', run := { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv2 }
            let vr1' : VerifiedRun cg W Locus :=
              if hsup : sup1 > 0 then
                vrInflow { world := if isCl = true then c1 w1' { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1', run := { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv1 } ch.targetNode ch.measureId sup1 loc1 (!isCl) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
              else { world := if isCl = true then c1 w1' { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1', run := { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv1 }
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
            { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
            , locus := ch.locus, sourceTag := vr1.run.sourceTag }
          simp only [bwScale_finite] at hs
          rw [← hcap_mul] at hs
          have hs2 : s2 vr1.world
              { channel := mkCh vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
              , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (lam * b * clampNonneg dTau)
              , locus := ch.locus, sourceTag := vr2.run.sourceTag } =
              let r := s1 vr1.world
                { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
                , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
                , locus := ch.locus, sourceTag := vr1.run.sourceTag }
              (r.1, { r.2 with amount := lam * r.2.amount }) := by rw [hrid, hstag]; exact hs
          let s1v := s1 vr1.world
            { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau)
            , locus := ch.locus, sourceTag := vr1.run.sourceTag }
          simp only [hs2]
          have hcl : fclamp (lam * s1v.2.amount) 0 (lam * b * clampNonneg dTau) = lam * fclamp s1v.2.amount 0 (b * clampNonneg dTau) := by
            rw [hcap_mul, rat_fclamp_zero_mul_left hlam]
          have hw' :
              (if lam * s1v.2.amount < 0 ∨ lam * s1v.2.amount > lam * b * clampNonneg dTau then
                d2 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr2.run.runId ch.channelId), reported := lam * s1v.2.amount, clamped := lam * fclamp s1v.2.amount 0 (b * clampNonneg dTau) }
               else s1v.1) =
              (if s1v.2.amount < 0 ∨ s1v.2.amount > b * clampNonneg dTau then
                d1 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr1.run.runId ch.channelId), reported := s1v.2.amount, clamped := fclamp s1v.2.amount 0 (b * clampNonneg dTau) }
               else s1v.1) := by
            rw [hrid, hcap_mul]
            have hcond : (lam * s1v.2.amount < 0 ∨ lam * s1v.2.amount > lam * (b * clampNonneg dTau)) ↔
                         (s1v.2.amount < 0 ∨ s1v.2.amount > b * clampNonneg dTau) := by
              rw [rat_mul_lt_zero_iff hlam]
              exact ⟨fun h => h.imp id (rat_mul_lt_mul_iff_left hlam).mp, fun h => h.imp id (rat_mul_lt_mul_iff_left hlam).mpr⟩
            by_cases hc : s1v.2.amount < 0 ∨ s1v.2.amount > b * clampNonneg dTau
            · simp only [hc, hcond.mpr hc, ↓reduceIte]
              exact (hdim.2.2.2.2 s1v.1 { code := .suppliedClamped, channel := some (mkCh vr1.run.runId ch.channelId), reported := s1v.2.amount, clamped := fclamp s1v.2.amount 0 (b * clampNonneg dTau) }).1 (Or.inr (Or.inl rfl))
            · have hc' : ¬ (lam * s1v.2.amount < 0 ∨ lam * s1v.2.amount > lam * (b * clampNonneg dTau)) := fun hh => hc (hcond.mp hh)
              simp only [hc, hc', ↓reduceIte]
          have hstep_res : ∀ (w1' : W) (sup1 : Rat) (loc1 : Locus) (isCl : Bool)
              (inv2 : RunInv (scaleCoreGraph lam cg) { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) })
              (inv1 : RunInv cg { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }),
              let vr2' : VerifiedRun (scaleCoreGraph lam cg) W Locus :=
                if hsup : lam * sup1 > 0 then
                  vrInflow { world := if isCl = true then c2 w1' { channel := mkCh vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag } else w1', run := { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv2 } ch.targetNode ch.measureId (lam * sup1) loc1 (decide (lam * b > 0)) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
                else { world := if isCl = true then c2 w1' { channel := mkCh vr2.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr2.run.sourceTag } else w1', run := { vr2.run with inChannels := vr2.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv2 }
              let vr1' : VerifiedRun cg W Locus :=
                if hsup : sup1 > 0 then
                  vrInflow { world := if isCl = true then c1 w1' { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1', run := { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv1 } ch.targetNode ch.measureId sup1 loc1 (decide (b > 0)) (.inCh ch.channelId) (clampNonneg dTau) (Rat.le_of_lt hsup)
                else { world := if isCl = true then c1 w1' { channel := mkCh vr1.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := vr1.run.sourceTag } else w1', run := { vr1.run with inChannels := vr1.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }, inv := inv1 }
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
      ((scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = u) && coreReach (scaleCoreGraph lam cg) ce.toNode v)) =
      (cg.edges.any (fun ce => decide (ce.fromNode = u) && coreReach cg ce.toNode v)) := by
    intro u
    have haux : ∀ (es : List (CoreEdge nCV)),
        (es.map (scaleCoreEdge lam)).any (fun ce => decide (ce.fromNode = u) && coreReach (scaleCoreGraph lam cg) ce.toNode v) =
        es.any (fun ce => decide (ce.fromNode = u) && coreReach cg ce.toNode v) := by
      intro es; induction es with
      | nil => rfl
      | cons e es ih => simp only [List.map_cons, List.any_cons, ih]; rw [coreReach_scaleCoreGraph]; rfl
    exact haux cg.edges
  have h4 : (r.outChannels.map (scaleOutCh lam)).any (fun c => !c.closed && decide (c.q > 0) &&
              ((scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = c.nodeId) && coreReach (scaleCoreGraph lam cg) ce.toNode v))) =
            r.outChannels.any (fun c => !c.closed && decide (c.q > 0) &&
              (cg.edges.any (fun ce => decide (ce.fromNode = c.nodeId) && coreReach cg ce.toNode v))) := by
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
      have he : ((scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = (scaleOutCh lam c).nodeId) && coreReach (scaleCoreGraph lam cg) ce.toNode v)) =
                (cg.edges.any (fun ce => decide (ce.fromNode = c.nodeId) && coreReach cg ce.toNode v)) := hedges c.nodeId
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

private theorem vrDecayAllNodes_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dTau : Rat) (ou : Bool)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    (vrDecayAllNodes adp2 cfg vr2 dTau ou).world = (vrDecayAllNodes adp1 cfg vr1 dTau ou).world ∧
    (vrDecayAllNodes adp2 cfg vr2 dTau ou).run = scaleRunState lam (vrDecayAllNodes adp1 cfg vr1 dTau ou).run := by
  unfold vrDecayAllNodes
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
      · simp only [hrem, ↓reduceIte]; exact ih vr1 vr2 hw hr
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

private theorem vrRunStage2Wave_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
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
          have hst := vrStepOneIntBuf_scale lam hlam vr1 vr2 hw hr eid
          have hcas := vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim tickDt fl _ _ hst.1 hst.2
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
            have hcas := vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim tickDt (fl - 1) _ _ hset.1 hset.2
            dsimp only at hcas
            rw [hcas.2.2]
            exact ih _ _ se _ hcas.1 hcas.2.1
          | some ch =>
            simp only [Option.map_some, scaleOutCh]
            have hset := vrSettleOutChAt_scale adp1 adp2 lam hlam hdim vr1 vr2 hw hr cid ch.availDt false false ch.availDt
            have hcas := vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim tickDt (fl - 1) _ _ hset.1 hset.2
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
  rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
  rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
  dsimp only [AdapterScalePair] at hdim
  unfold vrFlushPersistentUnhandled; dsimp only; rw [hw, hr]; dsimp only [scaleRunState]
  have hfold : ∀ (us : List (UnhandledChState nM Locus)) (wA : W) (accA : List (UnhandledChState nM Locus)),
      (us.map (scaleUnhandledCh lam)).foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
        if !u.closed && decide (u.pendingAmt > (0 : Rat)) then
          let (w1, _) := s2 acc.1
            { channel := mkCh vr1.run.runId u.channelId, direction := .out, measureId := u.measureId
            , conceptId := none, params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
            , locus := u.locus, sourceTag := vr1.run.sourceTag }
          (w1, acc.2 ++ [{ u with pendingAmt := 0, pendingDt := 0 }])
        else (acc.1, acc.2 ++ [u])) (wA, accA.map (scaleUnhandledCh lam)) =
      let r := us.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
        if !u.closed && decide (u.pendingAmt > (0 : Rat)) then
          let (w1, _) := s1 acc.1
            { channel := mkCh vr1.run.runId u.channelId, direction := .out, measureId := u.measureId
            , conceptId := none, params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
            , locus := u.locus, sourceTag := vr1.run.sourceTag }
          (w1, acc.2 ++ [{ u with pendingAmt := 0, pendingDt := 0 }])
        else (acc.1, acc.2 ++ [u])) (wA, accA)
      (r.1, r.2.map (scaleUnhandledCh lam)) := by
    intro us; induction us with
    | nil => intros; rfl
    | cons u us ih =>
      intro wA accA
      simp only [List.map_cons, List.foldl_cons, scaleUnhandledCh]
      have hp : decide (lam * u.pendingAmt > (0 : Rat)) = decide (u.pendingAmt > (0 : Rat)) := by
        by_cases h : u.pendingAmt > (0 : Rat)
        · simp [h, (rat_mul_pos_iff hlam).mpr h]
        · have h' : ¬ (lam * u.pendingAmt > (0 : Rat)) := fun hp => h ((rat_mul_pos_iff hlam).mp hp)
          simp [h, h']
      rw [hp]
      cases (!u.closed && decide (u.pendingAmt > (0 : Rat))) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsn : accA.map (scaleUnhandledCh lam) ++ [{ u with pendingAmt := lam * u.pendingAmt }] =
                   (accA ++ [u]).map (scaleUnhandledCh lam) := by
          rw [List.map_append, List.map_singleton]; rfl
        rw [hsn]; exact ih wA (accA ++ [u])
      | true =>
        simp only [↓reduceIte]
        have hst := hdim.2.2.1 wA
          { channel := mkCh vr1.run.runId u.channelId, direction := .out, measureId := u.measureId
          , conceptId := none, params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
          , locus := u.locus, sourceTag := vr1.run.sourceTag }
        rw [bwScale_finite] at hst
        cases h1 : s1 wA
          { channel := mkCh vr1.run.runId u.channelId, direction := .out, measureId := u.measureId
          , conceptId := none, params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
          , locus := u.locus, sourceTag := vr1.run.sourceTag } with
        | mk w1 rep =>
          simp only [h1] at hst
          rw [hst]
          have hsn : accA.map (scaleUnhandledCh lam) ++ [{ u with pendingAmt := 0, pendingDt := 0 }] =
                     (accA ++ [{ u with pendingAmt := 0, pendingDt := 0 }]).map (scaleUnhandledCh lam) := by
            rw [List.map_append, List.map_singleton]; simp [scaleUnhandledCh, Rat.mul_zero]
          rw [hsn]
          exact ih w1 (accA ++ [{ u with pendingAmt := 0, pendingDt := 0 }])
  have hf := hfold vr1.run.unhandledChs vr1.world []
  simp only [List.map_nil] at hf
  rw [hf]
  exact ⟨rfl, rfl⟩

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
  unfold vrEmitMaxActDiag
  dsimp only
  rw [h1, h2, h3, h4]
  split
  · dsimp only; rw [hw, hr]
    exact ⟨(hdim.2.2.2.2 vr1.world { code := .activationLimitHit, channel := none, reported := cfg.maxActivationsPerStep, clamped := cfg.maxActivationsPerStep }).2 (Or.inl rfl), rfl, rfl⟩
  · exact ⟨hw, hr, rfl⟩

private theorem vrCloseDrainedChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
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
  have hfoldClose : ∀ (us : List (UnhandledChState nM Locus)) (wA : W) (accA : List (UnhandledChState nM Locus)) (anyS1 anyS2 tr1 : Bool),
      anyS2 = anyS1 →
      (us.map (scaleUnhandledCh lam)).foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
        if !u.closed ∧ (!anyS2 || (decide (dt > 0) && !u.fedThisTick && !tr1)) then
          let w1 := adp2.closeChannel acc.1 { channel := mkCh r1_1.run.runId u.channelId, direction := .out, measureId := u.measureId, conceptId := none, reason := .depleted, params := [], locus := u.locus, sourceTag := r1_1.run.sourceTag }
          (w1, acc.2 ++ [{ u with closed := true }])
        else (acc.1, acc.2 ++ [u])) (wA, accA.map (scaleUnhandledCh lam)) =
      let res := us.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
        if !u.closed ∧ (!anyS1 || (decide (dt > 0) && !u.fedThisTick && !tr1)) then
          let w1 := adp1.closeChannel acc.1 { channel := mkCh r1_1.run.runId u.channelId, direction := .out, measureId := u.measureId, conceptId := none, reason := .depleted, params := [], locus := u.locus, sourceTag := r1_1.run.sourceTag }
          (w1, acc.2 ++ [{ u with closed := true }])
        else (acc.1, acc.2 ++ [u])) (wA, accA)
      (res.1, res.2.map (scaleUnhandledCh lam)) := by
    intro us; induction us with
    | nil => intros; rfl
    | cons u us ih =>
      intro wA accA anyS1 anyS2 tr1 hEqS; subst anyS2
      simp only [List.map_cons, List.foldl_cons, scaleUnhandledCh]
      split
      · have hsn : accA.map (scaleUnhandledCh lam) ++ [{ u with pendingAmt := lam * u.pendingAmt, closed := true }] =
                   (accA ++ [{ u with closed := true }]).map (scaleUnhandledCh lam) := by
          rw [List.map_append, List.map_singleton]; rfl
        have hw1 : adp2.closeChannel wA { channel := mkCh r1_1.run.runId u.channelId, direction := .out, measureId := u.measureId, conceptId := none, reason := .depleted, params := [], locus := u.locus, sourceTag := r1_1.run.sourceTag } =
                   adp1.closeChannel wA { channel := mkCh r1_1.run.runId u.channelId, direction := .out, measureId := u.measureId, conceptId := none, reason := .depleted, params := [], locus := u.locus, sourceTag := r1_1.run.sourceTag } :=
          congrFun (congrFun hdim.2.2.2.1 wA) _
        rw [hw1, hsn]; exact ih _ _ anyS1 anyS1 tr1 rfl
      · have hsn : accA.map (scaleUnhandledCh lam) ++ [{ u with pendingAmt := lam * u.pendingAmt }] =
                   (accA ++ [u]).map (scaleUnhandledCh lam) := by
          rw [List.map_append, List.map_singleton]; rfl
        rw [hsn]; exact ih _ _ anyS1 anyS1 tr1 rfl
  have hclose_pair : ∀ (anyS1 anyS2 tr1 tr2 : Bool), anyS2 = anyS1 → tr2 = tr1 →
      let f2 := (scaleRunState lam r1_1.run).unhandledChs.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
        if !u.closed ∧ (!anyS2 || (decide (dt > 0) && !u.fedThisTick && !tr2)) then
          let w1 := adp2.closeChannel acc.1 { channel := mkCh (scaleRunState lam r1_1.run).runId u.channelId, direction := .out, measureId := u.measureId, conceptId := none, reason := .depleted, params := [], locus := u.locus, sourceTag := (scaleRunState lam r1_1.run).sourceTag }
          (w1, acc.2 ++ [{ u with closed := true }])
        else (acc.1, acc.2 ++ [u])) (r1_1.world, [])
      let f1 := r1_1.run.unhandledChs.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
        if !u.closed ∧ (!anyS1 || (decide (dt > 0) && !u.fedThisTick && !tr1)) then
          let w1 := adp1.closeChannel acc.1 { channel := mkCh r1_1.run.runId u.channelId, direction := .out, measureId := u.measureId, conceptId := none, reason := .depleted, params := [], locus := u.locus, sourceTag := r1_1.run.sourceTag }
          (w1, acc.2 ++ [{ u with closed := true }])
        else (acc.1, acc.2 ++ [u])) (r1_1.world, [])
      f2.1 = f1.1 ∧
      { scaleRunState lam r1_1.run with unhandledChs := f2.2 } =
        scaleRunState lam { r1_1.run with unhandledChs := f1.2 } := by
    intro anyS1 anyS2 tr1 tr2 hS hT; subst anyS2; subst tr2
    have hfc := hfoldClose r1_1.run.unhandledChs r1_1.world [] anyS1 anyS1 tr1 rfl
    simp only [List.map_nil] at hfc
    dsimp only [scaleRunState]
    refine ⟨by rw [hfc], ?_⟩
    congr 1
    rw [hfc]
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
  have h1 : (vr1.run.intBufs.map (scaleIntBuf lam)).map (fun b => { b with availDt := dt }) =
            (vr1.run.intBufs.map (fun b => { b with availDt := dt })).map (scaleIntBuf lam) := by
    rw [List.map_map, List.map_map]; rfl
  have h2 : (vr1.run.outChannels.map (scaleOutCh lam)).map (fun c => { c with fedThisTick := false, steppedThisTick := false, availDt := if !c.closed && decide (c.q > 0) then dt else 0 }) =
            (vr1.run.outChannels.map (fun c => { c with fedThisTick := false, steppedThisTick := false, availDt := if !c.closed && decide (c.q > 0) then dt else 0 })).map (scaleOutCh lam) := by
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
  rw [h1, h2, h3]

private theorem vrWakeOutChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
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
  · funext _; unfold scaleLedger zeroLedger; simp [rat_fzero_eq, Rat.mul_zero]

theorem engine_wakeChannelCore_scale_homogeneous {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (lam : Rat)
    (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) (ch : ChannelHandle) :
    (wakeChannelCore vr2 ch).world = (wakeChannelCore vr1 ch).world ∧
    (wakeChannelCore vr2 ch).run = scaleRunState lam (wakeChannelCore vr1 ch).run := by
  have hcond : (decide (vr2.run.status ≠ .active) || decide (ch.runId ≠ vr2.run.runId)) =
               (decide (vr1.run.status ≠ .active) || decide (ch.runId ≠ vr1.run.runId)) := by
    rw [hr]; rfl
  have hskip : ∀ {cg0 : CoreGraph nM nC nCV} (vr0 : VerifiedRun cg0 W Locus),
      (decide (vr0.run.status ≠ .active) || decide (ch.runId ≠ vr0.run.runId)) = true →
      wakeChannelCore vr0 ch = vr0 := by
    intro cg0 vr0 ht; unfold wakeChannelCore; rw [ite_eq_left ht]
  have hdo : ∀ {cg0 : CoreGraph nM nC nCV} (vr0 : VerifiedRun cg0 W Locus),
      ¬ ((decide (vr0.run.status ≠ .active) || decide (ch.runId ≠ vr0.run.runId)) = true) →
      (wakeChannelCore vr0 ch).world = vr0.world ∧
      (wakeChannelCore vr0 ch).run =
        { vr0.run with
            inChannels := vr0.run.inChannels.map (fun c => if c.channelId = ch.slotId ∧ !c.closed then { c with woken := true } else c)
          , outChannels := vr0.run.outChannels.map (fun c => if c.channelId = ch.slotId ∧ !c.closed then { c with woken := true } else c) } := by
    intro cg0 vr0 hf; unfold wakeChannelCore; rw [ite_eq_right hf]; exact ⟨rfl, rfl⟩
  by_cases hc : (decide (vr1.run.status ≠ .active) || decide (ch.runId ≠ vr1.run.runId)) = true
  · rw [hskip vr1 hc, hskip vr2 (hcond.trans hc)]; exact ⟨hw, hr⟩
  · have hc' : ¬ ((decide (vr2.run.status ≠ .active) || decide (ch.runId ≠ vr2.run.runId)) = true) :=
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
  have hrid_eq : vr2.run.runId = vr1.run.runId := by rw [hr]; rfl
  have htag_eq : vr2.run.sourceTag = vr1.run.sourceTag := by rw [hr]; rfl
  have hskip : ∀ {cg0 : CoreGraph nM nC nCV} (adp0 : Adapter nM nC W Locus) (vr0 : VerifiedRun cg0 W Locus),
      vr0.run.status ≠ .active → cancelRunCore cg0 adp0 vr0 = vr0 := by
    intro cg0 adp0 vr0 hne; unfold cancelRunCore; rw [ite_eq_left hne]
  by_cases hna : vr1.run.status ≠ .active
  · have hna2 : vr2.run.status ≠ .active := by rwa [hst_eq]
    rw [hskip adp1 vr1 hna, hskip adp2 vr2 hna2]
    exact ⟨hw, hr⟩
  · have hna2 : ¬ (vr2.run.status ≠ .active) := by rwa [hst_eq]
    unfold cancelRunCore
    rw [ite_eq_right hna, ite_eq_right hna2]
    dsimp only
    have hIn : ∀ (cs : List (InChState nM nCV Locus)) (w1 w2 : W)
        (acc1 acc2 : List (InChState nM nCV Locus)),
        w2 = w1 → acc2 = acc1.map (scaleInCh lam) →
        let r1 := cs.foldl (fun (acc : W × List (InChState nM nCV Locus)) c =>
          if !c.closed then
            let w' := adp1.closeChannel acc.1
              { channel := mkCh vr1.run.runId c.channelId, direction := .inp, measureId := c.measureId
              , conceptId := none, reason := .cancelled, params := [], locus := c.locus
              , sourceTag := vr1.run.sourceTag }
            (w', acc.2 ++ [{ c with closed := true, woken := false }])
          else (acc.1, acc.2 ++ [c])) (w1, acc1)
        let r2 := (cs.map (scaleInCh lam)).foldl (fun (acc : W × List (InChState nM nCV Locus)) c =>
          if !c.closed then
            let w' := adp2.closeChannel acc.1
              { channel := mkCh vr2.run.runId c.channelId, direction := .inp, measureId := c.measureId
              , conceptId := none, reason := .cancelled, params := [], locus := c.locus
              , sourceTag := vr2.run.sourceTag }
            (w', acc.2 ++ [{ c with closed := true, woken := false }])
          else (acc.1, acc.2 ++ [c])) (w2, acc2)
        r2.1 = r1.1 ∧ r2.2 = r1.2.map (scaleInCh lam) := by
      intro cs; induction cs with
      | nil => intro w1 w2 acc1 acc2 hw0 ha0; exact ⟨hw0, ha0⟩
      | cons c rest ih =>
        intro w1 w2 acc1 acc2 hw0 ha0
        simp only [List.map_cons, List.foldl_cons]
        cases hcl : c.closed with
        | false =>
          have hcl' : (scaleInCh lam c).closed = false := hcl
          simp only [hcl', Bool.not_false, ↓reduceIte]
          apply ih
          · rw [hw0, hrid_eq, htag_eq, hdim.2.2.2.1]; rfl
          · rw [ha0, List.map_append]; rfl
        | true =>
          have hcl' : (scaleInCh lam c).closed = true := hcl
          simp only [hcl', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply ih _ _ _ _ hw0
          rw [ha0, List.map_append]; rfl
    have hOut : ∀ (cs : List (OutChState nM nC nCV Locus)) (w1 w2 : W)
        (acc1 acc2 : List (OutChState nM nC nCV Locus)),
        w2 = w1 → acc2 = acc1.map (scaleOutCh lam) →
        let r1 := cs.foldl (fun (acc : W × List (OutChState nM nC nCV Locus)) c =>
          if !c.closed then
            let w' := adp1.closeChannel acc.1
              { channel := mkCh vr1.run.runId c.channelId, direction := .out, measureId := c.measureId
              , conceptId := some c.conceptId, reason := .cancelled, params := c.params
              , locus := c.locus, sourceTag := vr1.run.sourceTag }
            (w', acc.2 ++ [{ c with closed := true, woken := false }])
          else (acc.1, acc.2 ++ [c])) (w1, acc1)
        let r2 := (cs.map (scaleOutCh lam)).foldl (fun (acc : W × List (OutChState nM nC nCV Locus)) c =>
          if !c.closed then
            let w' := adp2.closeChannel acc.1
              { channel := mkCh vr2.run.runId c.channelId, direction := .out, measureId := c.measureId
              , conceptId := some c.conceptId, reason := .cancelled, params := c.params
              , locus := c.locus, sourceTag := vr2.run.sourceTag }
            (w', acc.2 ++ [{ c with closed := true, woken := false }])
          else (acc.1, acc.2 ++ [c])) (w2, acc2)
        r2.1 = r1.1 ∧ r2.2 = r1.2.map (scaleOutCh lam) := by
      intro cs; induction cs with
      | nil => intro w1 w2 acc1 acc2 hw0 ha0; exact ⟨hw0, ha0⟩
      | cons c rest ih =>
        intro w1 w2 acc1 acc2 hw0 ha0
        simp only [List.map_cons, List.foldl_cons]
        cases hcl : c.closed with
        | false =>
          have hcl' : (scaleOutCh lam c).closed = false := hcl
          simp only [hcl', Bool.not_false, ↓reduceIte]
          apply ih
          · rw [hw0, hrid_eq, htag_eq, hdim.2.2.2.1]; rfl
          · rw [ha0, List.map_append]; rfl
        | true =>
          have hcl' : (scaleOutCh lam c).closed = true := hcl
          simp only [hcl', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply ih _ _ _ _ hw0
          rw [ha0, List.map_append]; rfl
    have hUnh : ∀ (cs : List (UnhandledChState nM Locus)) (w1 w2 : W)
        (acc1 acc2 : List (UnhandledChState nM Locus)),
        w2 = w1 → acc2 = acc1.map (scaleUnhandledCh lam) →
        let r1 := cs.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
          if !u.closed then
            let w' := adp1.closeChannel acc.1
              { channel := mkCh vr1.run.runId u.channelId, direction := .out, measureId := u.measureId
              , conceptId := none, reason := .cancelled, params := [], locus := u.locus
              , sourceTag := vr1.run.sourceTag }
            (w', acc.2 ++ [{ u with closed := true }])
          else (acc.1, acc.2 ++ [u])) (w1, acc1)
        let r2 := (cs.map (scaleUnhandledCh lam)).foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
          if !u.closed then
            let w' := adp2.closeChannel acc.1
              { channel := mkCh vr2.run.runId u.channelId, direction := .out, measureId := u.measureId
              , conceptId := none, reason := .cancelled, params := [], locus := u.locus
              , sourceTag := vr2.run.sourceTag }
            (w', acc.2 ++ [{ u with closed := true }])
          else (acc.1, acc.2 ++ [u])) (w2, acc2)
        r2.1 = r1.1 ∧ r2.2 = r1.2.map (scaleUnhandledCh lam) := by
      intro cs; induction cs with
      | nil => intro w1 w2 acc1 acc2 hw0 ha0; exact ⟨hw0, ha0⟩
      | cons u rest ih =>
        intro w1 w2 acc1 acc2 hw0 ha0
        simp only [List.map_cons, List.foldl_cons]
        cases hcl : u.closed with
        | false =>
          have hcl' : (scaleUnhandledCh lam u).closed = false := hcl
          simp only [hcl', Bool.not_false, ↓reduceIte]
          apply ih
          · rw [hw0, hrid_eq, htag_eq, hdim.2.2.2.1]; rfl
          · rw [ha0, List.map_append]; rfl
        | true =>
          have hcl' : (scaleUnhandledCh lam u).closed = true := hcl
          simp only [hcl', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply ih _ _ _ _ hw0
          rw [ha0, List.map_append]; rfl
    have h1 := hIn vr1.run.inChannels vr1.world vr2.world [] [] hw rfl
    have h2 := hOut vr1.run.outChannels _ _ [] [] h1.1 rfl
    have h3 := hUnh vr1.run.unhandledChs _ _ [] [] h2.1 rfl
    have hin_eq : vr2.run.inChannels = vr1.run.inChannels.map (scaleInCh lam) := by rw [hr]; rfl
    have hout_eq : vr2.run.outChannels = vr1.run.outChannels.map (scaleOutCh lam) := by rw [hr]; rfl
    have hunh_eq : vr2.run.unhandledChs = vr1.run.unhandledChs.map (scaleUnhandledCh lam) := by rw [hr]; rfl
    dsimp only at h1 h2 h3 ⊢
    rw [hin_eq, hout_eq, hunh_eq]
    refine ⟨h3.1, ?_⟩
    rw [h1.2, h2.2, h3.2, hr]
    rfl

/-- **Full-Engine Single-Step M3 Unit-Rescaling Homogeneity (`engine_stepRunCore_scale_homogeneous`)**:
    For ANY `clex`, ANY `cg`, ANY `AdapterScalePair adp1 adp2 lam` (`lam > 0`) — including BOTH
    the universal canonical rescaled adapter `scaleAdapter lam adp` AND same-adapter unbound
    `DimensionallySoundUnbound` + `ScaleInvariantMergeLoci` adapters — ANY `cfg` (both `FIXED` and
    `EXACT_SUBSTEP` modes), and ANY step duration `dTau`, executing `stepRunCore` on
    `scaleCoreGraph lam cg` from a `λ`-scaled state yields the **identically equal World** and the
    **identically equal `λ`-rescaled `RunState`**! -/
theorem engine_stepRunCore_scale_homogeneous {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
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
      exact vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim (clampNonneg dTau) cfg.maxActivationsPerStep _ _ hd.1 hd.2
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
        exact vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim (clampNonneg dTau) _ _ _ hdec.1 hdec.2
      | exactSubstep =>
        exact vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim (clampNonneg dTau) _ _ _ hin.1 hin.2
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
      have hc := vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim (clampNonneg dTau)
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
    {W Locus : Type} (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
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
