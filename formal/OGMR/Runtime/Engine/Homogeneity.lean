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

@[local simp] private theorem decide_rat_mul_gt_zero {lam a : Rat} (hlam : (0 : Rat) < lam)
    {d1 : Decidable (lam * a > 0)} [Decidable (a > 0)] :
    @decide (lam * a > 0) d1 = decide (a > 0) :=
  decide_eq_decide.mpr (rat_mul_gt_zero_iff hlam)

@[local simp] private theorem decide_rat_mul_pos {lam a : Rat} (hlam : (0 : Rat) < lam)
    {d1 : Decidable ((0 : Rat) < lam * a)} [Decidable ((0 : Rat) < a)] :
    @decide ((0 : Rat) < lam * a) d1 = decide ((0 : Rat) < a) :=
  decide_eq_decide.mpr (rat_mul_pos_iff hlam)

@[local simp] private theorem decide_rat_mul_ge_mul {lam a b : Rat} (hlam : (0 : Rat) < lam)
    {d1 : Decidable (lam * a ≥ lam * b)} [Decidable (a ≥ b)] :
    @decide (lam * a ≥ lam * b) d1 = decide (a ≥ b) :=
  decide_eq_decide.mpr (rat_mul_ge_mul_iff_left hlam)

@[local simp] private theorem decide_rat_mul_lt_mul {lam a b : Rat} (hlam : (0 : Rat) < lam)
    {d1 : Decidable (lam * a < lam * b)} [Decidable (a < b)] :
    @decide (lam * a < lam * b) d1 = decide (a < b) :=
  decide_eq_decide.mpr (rat_mul_lt_mul_iff_left hlam)

@[local simp] private theorem decide_rat_mul_eq_zero {lam a : Rat} (hlam : (0 : Rat) < lam)
    {d1 : Decidable (lam * a = 0)} [Decidable (a = 0)] :
    @decide (lam * a = 0) d1 = decide (a = 0) :=
  decide_eq_decide.mpr (rat_mul_eq_zero_iff hlam)

@[local simp] private theorem decide_bwScale_inf (lam : Rat) (B : Bandwidth Rat)
    {d1 : Decidable (B.scale lam = .infinite)} [Decidable (B = .infinite)] :
    @decide (B.scale lam = .infinite) d1 = decide (B = .infinite) :=
  decide_eq_decide.mpr (bandwidth_scale_eq_inf_iff lam B)

@[local simp] private theorem decide_bwScale_zero {lam : Rat} (hlam : (0 : Rat) < lam) (B : Bandwidth Rat)
    {d1 : Decidable (B.scale lam = .finite 0)} [Decidable (B = .finite 0)] :
    @decide (B.scale lam = .finite 0) d1 = decide (B = .finite 0) :=
  decide_eq_decide.mpr (bandwidth_scale_eq_zero_iff hlam B)

@[local simp] private theorem decide_bwScale_ne_inf (lam : Rat) (B : Bandwidth Rat)
    {d1 : Decidable (B.scale lam ≠ .infinite)} [Decidable (B ≠ .infinite)] :
    @decide (B.scale lam ≠ .infinite) d1 = decide (B ≠ .infinite) :=
  decide_eq_decide.mpr (not_congr (bandwidth_scale_eq_inf_iff lam B))

@[local simp] private theorem decide_bwScale_ne_zero {lam : Rat} (hlam : (0 : Rat) < lam) (B : Bandwidth Rat)
    {d1 : Decidable (B.scale lam ≠ .finite 0)} [Decidable (B ≠ .finite 0)] :
    @decide (B.scale lam ≠ .finite 0) d1 = decide (B ≠ .finite 0) :=
  decide_eq_decide.mpr (not_congr (bandwidth_scale_eq_zero_iff hlam B))

private theorem rat_mul_comm_left (a lam b : Rat) : a * (lam * b) = lam * (a * b) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a lam, Rat.mul_assoc]

private theorem list_any_map_eq {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (h : ∀ x, p (f x) = q x) (xs : List α) :
    (xs.map f).any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.any_cons, h, ih]

private theorem list_find?_map_eq {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (h : ∀ x, p (f x) = q x) (xs : List α) :
    (xs.map f).find? p = (xs.find? q).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, h]
    cases q x <;> simp [ih]

private theorem list_filterMap_map_eq {α β γ : Type} (f : α → β) (p : β → Option γ) (q : α → Option γ)
    (h : ∀ x, p (f x) = q x) (xs : List α) :
    (xs.map f).filterMap p = xs.filterMap q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filterMap_cons, h]
    cases q x <;> simp [ih]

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

@[local simp] private theorem scaleVerifiedRun_world {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (vr : VerifiedRun cg W Locus) :
    (scaleVerifiedRun cg lam hlam vr).world = vr.world := rfl

@[local simp] private theorem scaleVerifiedRun_run {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (vr : VerifiedRun cg W Locus) :
    (scaleVerifiedRun cg lam hlam vr).run = scaleRunState lam vr.run := rfl

private theorem verifiedRun_eq_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam)
    {vr1 : VerifiedRun cg W Locus} {vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus}
    (hw : vr2.world = vr1.world) (hr : vr2.run = scaleRunState lam vr1.run) :
    vr2 = scaleVerifiedRun cg lam hlam vr1 :=
  VerifiedRun.ext hw hr

private theorem scale_foldl_vr {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus α : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam)
    (f1 : VerifiedRun cg W Locus → α → VerifiedRun cg W Locus)
    (f2 : VerifiedRun (scaleCoreGraph lam cg) W Locus → α → VerifiedRun (scaleCoreGraph lam cg) W Locus)
    (hstep : ∀ cur x, f2 (scaleVerifiedRun cg lam hlam cur) x = scaleVerifiedRun cg lam hlam (f1 cur x))
    (xs : List α) (vr : VerifiedRun cg W Locus) :
    xs.foldl f2 (scaleVerifiedRun cg lam hlam vr) = scaleVerifiedRun cg lam hlam (xs.foldl f1 vr) := by
  induction xs generalizing vr with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, hstep, ih]

private theorem anyIn_open_scale {nM nCV : Nat} {Locus : Type} (lam : Rat) (cs : List (InChState nM nCV Locus)) :
    (cs.map (scaleInCh lam)).any (fun c => !c.closed) = cs.any (fun c => !c.closed) :=
  list_any_map_eq (scaleInCh lam) _ _ (fun _ => rfl) cs

private theorem anyOut_open_scale {nM nC nCV : Nat} {Locus : Type} (lam : Rat) (cs : List (OutChState nM nC nCV Locus)) :
    (cs.map (scaleOutCh lam)).any (fun c => !c.closed) = cs.any (fun c => !c.closed) :=
  list_any_map_eq (scaleOutCh lam) _ _ (fun _ => rfl) cs

private theorem anyUnh_open_scale {nM : Nat} {Locus : Type} (lam : Rat) (cs : List (UnhandledChState nM Locus)) :
    (cs.map (scaleUnhandledCh lam)).any (fun c => !c.closed) = cs.any (fun c => !c.closed) :=
  list_any_map_eq (scaleUnhandledCh lam) _ _ (fun _ => rfl) cs

private theorem anyIntBuf_pos_scale {nM nCV : Nat} {Locus : Type} (lam : Rat) (hlam : (0 : Rat) < lam)
    (bs : List (IntBuf nM nCV Locus)) :
    (bs.map (scaleIntBuf lam)).any (fun b => decide (b.q > 0)) = bs.any (fun b => decide (b.q > 0)) :=
  list_any_map_eq (scaleIntBuf lam) _ _ (fun _ => decide_rat_mul_gt_zero hlam) bs

private theorem anyOutCh_pos_scale {nM nC nCV : Nat} {Locus : Type} (lam : Rat) (hlam : (0 : Rat) < lam)
    (cs : List (OutChState nM nC nCV Locus)) :
    (cs.map (scaleOutCh lam)).any (fun c => !c.closed && decide (c.q > 0)) =
    cs.any (fun c => !c.closed && decide (c.q > 0)) :=
  list_any_map_eq (scaleOutCh lam) _ _ (fun c => by
    change (!c.closed && decide (lam * c.q > 0)) = (!c.closed && decide (c.q > 0))
    rw [decide_rat_mul_gt_zero hlam]) cs

private theorem pending_isEmpty_scale {nM nCV : Nat} {Locus : Type} (lam : Rat)
    (ts : List (Token nM nCV Locus)) :
    (ts.map (scaleToken lam)).isEmpty = ts.isEmpty := by
  cases ts <;> rfl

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
    (allocateFlow es dq).map (fun p => (scaleCoreEdge lam p.1, lam * p.2)) :=
  congrArg Prod.fst (allocateEdges_scale lam dq es)

private theorem routeAllocated_scale {nM nC nCV : Nat} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hmerge : ∀ (w : W) (xs : List (Locus × Rat)),
      adp2.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp1.mergeLoci w xs)
    (w : W) (m0 : Fin nM) (loc : Locus)
    (isCont : Bool) (sk : StreamKey) (remDt : Rat) (allocs : List (CoreEdge nCV × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (nzh : Nat) (refS : Rat) (zeroRej : List (ZeroVisit nCV Locus))
    (spanDt : Option Rat) (cleanCredit : Bool) :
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

private def scaleSettleOutPre {nCV : Nat} (lam : Rat) (p : SettleOutPre nCV) : SettleOutPre nCV :=
  { p with effBStep := p.effBStep.scale lam
         , flowEdges := p.flowEdges.map (scaleCoreEdge lam)
         , matchEdges := p.matchEdges.map (scaleCoreEdge lam)
         , restEdges := p.restEdges.map (scaleCoreEdge lam)
         , dq := lam * p.dq
         , budget := lam * p.budget }

private theorem mkSettleOutPre_scale {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (ch : OutChState nM nC nCV Locus)
    (lam : Rat) (hlam : (0 : Rat) < lam) (dTau : Rat) (wz : Bool) (crd : Rat) :
    mkSettleOutPre (scaleCoreGraph lam cg) (scaleOutCh lam ch) dTau wz crd =
    scaleSettleOutPre lam (mkSettleOutPre cg ch dTau wz crd) := by
  unfold mkSettleOutPre scaleSettleOutPre scaleOutCh
  dsimp only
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
  have hps : outSupport (scaleOutCh lam ch) (clampNonneg dTau)
      ((if wz = true then Bandwidth.finite 0 else clampBandwidth ch.effB).scale lam) =
      outSupport ch (clampNonneg dTau) (if wz = true then Bandwidth.finite 0 else clampBandwidth ch.effB) :=
    outSupport_scale hlam _ _ _
  have hisFin : ∀ (B : Bandwidth Rat) (dur : Rat),
      (match B.scale lam with | .finite b => decide (b > 0 && dur > 0) | .infinite => false) =
      (match B with | .finite b => decide (b > 0 && dur > 0) | .infinite => false) := by
    intro B dur; cases B with
    | infinite => rfl
    | finite b => simp [bwScale_finite, hlam]
  dsimp only [scaleOutCh] at hps
  simp only [heffB, hps, hdtAct, serviceDuration_scale hlam, coreExitEdges_scale, cleanWeightSum_scale,
    sliceQty_scale hlam, rat_mul_comm_left, decide_bwScale_ne_inf]
  congr 1
  · cases wz <;> cases ch.effB <;> rfl
  · cases ch.effB with | infinite => rfl | finite b => simp [bwScale_finite, hlam]
  · exact hisFin _ _

private def scaleSettleOutPost {nM nC nCV : Nat} {Locus : Type} (lam : Rat)
    (q : SettleOutPost nM nC nCV Locus) : SettleOutPost nM nC nCV Locus :=
  { q with consumed := lam * q.consumed
         , out := { q.out with dq := lam * q.out.dq, q_after := lam * q.out.q_after
                             , mu_flow := lam * q.out.mu_flow, budget := lam * q.out.budget
                             , r_slice := lam * q.out.r_slice
                             , mu_matches := q.out.mu_matches.map (fun x => lam * x)
                             , mu_rest := lam * q.out.mu_rest, q_next := lam * q.out.q_next }
         , outRef := lam * q.outRef
         , matchPairs := q.matchPairs.map (fun p => (p.1, lam * p.2))
         , flowAllocs := q.flowAllocs.map (fun p => (scaleCoreEdge lam p.1, lam * p.2))
         , restAllocs := q.restAllocs.map (fun p => (scaleCoreEdge lam p.1, lam * p.2))
         , restRem := lam * q.restRem
         , chNext := scaleOutCh lam q.chNext }

private theorem mkSettleOutPost_scale {nM nC nCV : Nat} {Locus : Type} [DecidableEq Locus]
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (ch : OutChState nM nC nCV Locus)
    (p : SettleOutPre nCV) (lam : Rat) (hlam : (0 : Rat) < lam)
    (fc wz : Bool) (rep : StepReply Locus) :
    mkSettleOutPost (scaleCoreGraph lam cg) (scaleRunState lam r) (scaleOutCh lam ch)
      (scaleSettleOutPre lam p) fc wz { rep with amount := lam * rep.amount } =
    scaleSettleOutPost lam (mkSettleOutPost cg r ch p fc wz rep) := by
  unfold mkSettleOutPost scaleSettleOutPost scaleSettleOutPre scaleOutCh
  dsimp only
  rw [hasReadyLifNode_scale lam hlam cg r]
  dsimp only [scaleRunState]
  have hcons : fclamp (lam * rep.amount) 0 (lam * p.budget) = lam * fclamp rep.amount 0 p.budget :=
    rat_fclamp_zero_mul_left hlam
  have hzip : ∀ (ms : List (MatchReport Locus)) (mus : List Rat),
      ms.zip (mus.map (fun x => lam * x)) = (ms.zip mus).map (fun x => (x.1, lam * x.2)) := by
    intro ms; induction ms with
    | nil => intro _; rfl
    | cons m ms ih => intro mus; cases mus with | nil => rfl | cons u us => simp [ih]
  have hposMatch : ∀ (ps : List (MatchReport Locus × Rat)),
      (ps.map (fun x => (x.1, lam * x.2))).any (fun x => decide (x.2 > 0)) =
      ps.any (fun x => decide (x.2 > 0)) :=
    list_any_map_eq _ _ _ (fun _ => decide_rat_mul_gt_zero hlam)
  have houtRef : (if p.isFiniteDelay = true then lam * p.dq else fmax (lam * ch.refScale) (lam * ch.q)) =
                 lam * (if p.isFiniteDelay = true then p.dq else fmax ch.refScale ch.q) := by
    rw [rat_fmax_mul_left hlam]; split <;> rfl
  have hout_eq : ∀ (cl : Bool),
      channelStep (lam * ch.q) p.service p.wFlow (lam * fclamp rep.amount 0 p.budget)
        ((normalizeMatches rep.matchList).map (·.gain)) (p.effBStep.scale lam) cl =
      let o := channelStep ch.q p.service p.wFlow (fclamp rep.amount 0 p.budget)
        ((normalizeMatches rep.matchList).map (·.gain)) p.effBStep cl
      { dq := lam * o.dq, q_after := lam * o.q_after, mu_flow := lam * o.mu_flow
      , budget := lam * o.budget, r_slice := lam * o.r_slice
      , mu_matches := o.mu_matches.map (fun x => lam * x)
      , mu_rest := lam * o.mu_rest, q_next := lam * o.q_next } := by
    intro cl
    have hcs := channelStep_scale (lam := lam) (Q := ch.q) (dt := p.service) (w_flow := p.wFlow)
      (consumed := fclamp rep.amount 0 p.budget) (gains := (normalizeMatches rep.matchList).map (·.gain))
      (B := p.effBStep) (closing := cl) hlam
    dsimp only at hcs
    cases h1 : channelStep (lam * ch.q) p.service p.wFlow (lam * fclamp rep.amount 0 p.budget)
        ((normalizeMatches rep.matchList).map (·.gain)) (p.effBStep.scale lam) cl
    cases h2 : channelStep ch.q p.service p.wFlow (fclamp rep.amount 0 p.budget)
        ((normalizeMatches rep.matchList).map (·.gain)) p.effBStep cl
    rw [h1, h2] at hcs
    rcases hcs with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
    dsimp only at c1 c2 c3 c4 c5 c6 c7 c8
    rw [c1, c2, c3, c4, c5, c6, c7, c8]
  simp only [hcons, ← rat_mul_sub, decide_rat_mul_eq_zero hlam, pending_isEmpty_scale,
    hout_eq, hzip, hposMatch, houtRef, allocateFlow_scale, allocateEdges_scale, List.map_nil]

private theorem vrSettleOutChAt_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus)
    (cid : Nat) (dTau : Rat) (fc wz : Bool) (crd : Rat) :
    vrSettleOutChAt adp2 (scaleVerifiedRun cg lam hlam vr) cid dTau fc wz crd =
    scaleVerifiedRun cg lam hlam (vrSettleOutChAt adp1 vr cid dTau fc wz crd) := by
  have hsp_eq : splitActiveOutCh cid (scaleVerifiedRun cg lam hlam vr).run.outChannels =
      (splitActiveOutCh cid vr.run.outChannels).map
        (fun p => (p.1.map (scaleOutCh lam), scaleOutCh lam p.2.1, p.2.2.map (scaleOutCh lam))) :=
    splitActiveOutCh_scale lam cid vr.run.outChannels
  unfold vrSettleOutChAt
  split <;> split
  · rfl
  · rename_i h2 pre ch suf h1; rw [hsp_eq, h1] at h2; cases h2
  · rename_i pre ch suf h2 h1; rw [hsp_eq, h1] at h2; cases h2
  · rename_i pre2 ch2 suf2 h2 pre ch suf h1
    rw [hsp_eq, h1] at h2
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩
    suffices hbody :
        vrSettleOutChWorldRun adp2 (scaleVerifiedRun cg lam hlam vr)
          (pre.map (scaleOutCh lam)) (scaleOutCh lam ch) (suf.map (scaleOutCh lam)) dTau fc wz crd =
        (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
          (vrSettleOutChWorldRun adp1 vr pre ch suf dTau fc wz crd) by
      apply VerifiedRun.ext <;> simp only [scaleVerifiedRun_world, scaleVerifiedRun_run] <;> rw [hbody]
    unfold vrSettleOutChWorldRun
    dsimp only [scaleVerifiedRun]
    rw [mkSettleOutPre_scale cg ch lam hlam dTau wz crd]
    let p := mkSettleOutPre cg ch dTau wz crd
    apply letIn_map_post (fun x : W × StepReply Locus => (x.1, { x.2 with amount := lam * x.2.amount }))
      (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
    · exact vrCallOutStep_scale adp1 adp2 lam hlam hdim vr.world wz vr.run.contextId vr.run.runId
        ch.channelId ch.measureId ch.conceptId ch.params p.dtActual p.dq p.budget ch.locus vr.run.sourceTag
    · intro outCall
      dsimp only
      rw [mkSettleOutPost_scale cg vr.run ch p lam hlam fc wz outCall.2]
      let q := mkSettleOutPost cg vr.run ch p fc wz outCall.2
      dsimp only [scaleSettleOutPre, scaleSettleOutPost, scaleRunState, scaleOutCh]
      apply letIn_map_post (fun x : W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) =>
          (x.1, x.2.1.map (scaleIntBuf lam), x.2.2.map (scaleToken lam)))
        (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
      · exact routeSupported_scale p.pieces adp1 adp2 lam hlam hdim.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      · intro rt1; dsimp only
        apply letIn_map_post (fun x : W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) × List (Locus × Rat) × Rat =>
            (x.1, x.2.1.map (scaleIntBuf lam), x.2.2.1.map (scaleToken lam),
             x.2.2.2.1.map (fun z => (z.1, lam * z.2)), lam * x.2.2.2.2))
          (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
        · exact routeMatchList_scale _ adp1 adp2 lam hlam hdim.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
        · intro rm2; dsimp only
          apply letIn_map_post (fun x : W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) =>
              (x.1, x.2.1.map (scaleIntBuf lam), x.2.2.map (scaleToken lam)))
            (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
          · exact routeSupported_scale _ adp1 adp2 lam hlam hdim.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
          · intro rt3; dsimp only
            apply letIn_map_post (fun x : W × Nat × List (UnhandledChState nM Locus) =>
                (x.1, x.2.1, x.2.2.map (scaleUnhandledCh lam)))
              (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
            · have hfold_eu : ∀ (idx0 : Nat) (xs : List (Locus × Rat)) (wA : W) (nidA : Nat)
                  (uchsA : List (UnhandledChState nM Locus)),
                  (indexFrom idx0 (xs.map (fun z => (z.1, lam * z.2)))).foldl
                    (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
                      let mpk := if q.matchCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
                      emitUnhandled adp2 acc.1 acc.2.1 acc.2.2 ch.measureId q.spillDt ip.2.2 ip.2.1 mpk vr.run.sourceTag vr.run.contextId vr.run.runId)
                    (wA, nidA, uchsA.map (scaleUnhandledCh lam)) =
                  let res := (indexFrom idx0 xs).foldl
                    (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
                      let mpk := if q.matchCont then some (.matchSpill ch.nodeId.val ip.1 ch.flowStreamKey) else none
                      emitUnhandled adp1 acc.1 acc.2.1 acc.2.2 ch.measureId q.spillDt ip.2.2 ip.2.1 mpk vr.run.sourceTag vr.run.contextId vr.run.runId)
                    (wA, nidA, uchsA)
                  (res.1, res.2.1, res.2.2.map (scaleUnhandledCh lam)) := by
                intro idx0 xs; induction xs generalizing idx0 with
                | nil => intros; rfl
                | cons x xs ih =>
                  intro wA nidA uchsA
                  simp only [List.map_cons, indexFrom, List.foldl_cons, emitUnhandled_scale adp1 adp2 lam hlam hdim]
                  exact ih (idx0 + 1) _ _ _
              exact hfold_eu 0 rm2.2.2.2.1 rt3.1 vr.run.nextChannelId vr.run.unhandledChs
            · intro eu2; dsimp only
              apply letIn_map_post (fun x : W × Nat × List (UnhandledChState nM Locus) =>
                  (x.1, x.2.1, x.2.2.map (scaleUnhandledCh lam)))
                (fun res : W × RunState nM nC nCV Locus => (res.1, scaleRunState lam res.2))
              · exact emitUnhandled_scale adp1 adp2 lam hlam hdim _ _ _ _ _ _ _ _ _ _ _
              · intro eu3; dsimp only
                rw [hdim.2.2.2.1, ← Rat.mul_add, ledgerWorldSettle_scale]
                simp only [scaleRunState, List.map_append, List.map_cons, scaleOutCh]
                rfl

private theorem vrInflow_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (vr : VerifiedRun cg W Locus)
    (tn : Fin nCV) (m0 : Fin nM) (s : Rat) (loc : Locus) (ic : Bool) (sk : StreamKey) (dt : Rat)
    (hs : (0 : Rat) ≤ s) (hs' : (0 : Rat) ≤ lam * s) :
    vrInflow (scaleVerifiedRun cg lam hlam vr) tn m0 (lam * s) loc ic sk dt hs' =
    scaleVerifiedRun cg lam hlam (vrInflow vr tn m0 s loc ic sk dt hs) := by
  apply VerifiedRun.ext
  · rfl
  · simp only [vrInflow, scaleVerifiedRun_run, scaleRunState, List.map_cons, scaleToken, ledgerInflow_scale]; rfl

private theorem vrConvertHeadHop_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus)
    (e : ConvEdge nM Rat) (dTau : Rat)
    (htok1 : ∃ t ts, vr.run.pendingTokens = t :: ts ∧ t.measureId = e.u)
    (htok2 : ∃ t ts, (scaleVerifiedRun cg lam hlam vr).run.pendingTokens = t :: ts ∧ t.measureId = e.u) :
    vrConvertHeadHop adp2 (scaleVerifiedRun cg lam hlam vr) e dTau htok2 =
    scaleVerifiedRun cg lam hlam (vrConvertHeadHop adp1 vr e dTau htok1) := by
  rcases htok1 with ⟨t, ts, h1, hmu⟩
  rcases vr with ⟨w0, r0, inv0⟩; cases r0; dsimp only at h1 htok2 ⊢; subst h1
  unfold vrConvertHeadHop
  dsimp only [scaleVerifiedRun, scaleRunState, List.map]
  apply VerifiedRun.ext
  · simp only [scaleToken, Token.terminalDt, Token.effSpan, rat_mul_comm_left, emitUnhandled_scale adp1 adp2 lam hlam hdim]; rfl
  · simp only [scaleToken, Token.terminalDt, Token.effSpan, rat_mul_comm_left,
               emitUnhandled_scale adp1 adp2 lam hlam hdim, ledgerConvertHop_scale]
    congr 1; congr 1; congr 1
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro p _; simp only [Function.comp, rat_mul_comm_left]

private theorem vrConvertHeadAlong_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (route : List (ConvEdge nM Rat)) (dTau : Rat)
    (vr : VerifiedRun cg W Locus) :
    vrConvertHeadAlong adp2 (scaleVerifiedRun cg lam hlam vr) route dTau =
    scaleVerifiedRun cg lam hlam (vrConvertHeadAlong adp1 vr route dTau) := by
  induction route generalizing vr with
  | nil => rfl
  | cons e es ih =>
    rcases vr with ⟨w0, r0, inv0⟩; cases r0
    rename_i ctx rid st io il stg nid na nl ndd nca nzr ib ic oc uc pt led
    cases pt with
    | nil => unfold vrConvertHeadAlong; dsimp only [scaleVerifiedRun, scaleRunState, List.map]
    | cons t ts =>
      let vr0 : VerifiedRun cg W Locus :=
        ⟨w0, ⟨ctx, rid, st, io, il, stg, nid, na, nl, ndd, nca, nzr, ib, ic, oc, uc, t :: ts, led⟩, inv0⟩
      change (if hmu : t.measureId = e.u then
                vrConvertHeadAlong adp2 (vrConvertHeadHop adp2 (scaleVerifiedRun cg lam hlam vr0) e dTau
                  ⟨scaleToken lam t, ts.map (scaleToken lam), rfl, hmu⟩) es dTau
              else scaleVerifiedRun cg lam hlam vr0) =
             scaleVerifiedRun cg lam hlam (if hmu : t.measureId = e.u then
                vrConvertHeadAlong adp1 (vrConvertHeadHop adp1 vr0 e dTau ⟨t, ts, rfl, hmu⟩) es dTau
              else vr0)
      by_cases hm : t.measureId = e.u
      · rw [dite_eq_left hm, dite_eq_left hm, vrConvertHeadHop_scale adp1 adp2 lam hlam hdim]; exact ih _
      · rw [dite_eq_right hm, dite_eq_right hm]

private theorem vrLeakNode_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus)
    (v : Fin nCV) (delta dTau : Rat) (isCont : Bool) :
    vrLeakNode adp2 (scaleVerifiedRun cg lam hlam vr) v (lam * delta) dTau isCont =
    scaleVerifiedRun cg lam hlam (vrLeakNode adp1 vr v delta dTau isCont) := by
  unfold vrLeakNode
  by_cases hle : fclamp delta 0 (vr.run.nodeAcc v) ≤ 0
  · have hle2 : fclamp (lam * delta) 0 ((scaleVerifiedRun cg lam hlam vr).run.nodeAcc v) ≤ 0 := by
      change fclamp (lam * delta) 0 (lam * vr.run.nodeAcc v) ≤ 0
      rw [rat_fclamp_zero_mul_left hlam, rat_mul_le_zero_iff hlam]; exact hle
    rw [ite_eq_left hle, ite_eq_left hle2]
  · have hle2 : ¬ (fclamp (lam * delta) 0 ((scaleVerifiedRun cg lam hlam vr).run.nodeAcc v) ≤ 0) := by
      change ¬ (fclamp (lam * delta) 0 (lam * vr.run.nodeAcc v) ≤ 0)
      rw [rat_fclamp_zero_mul_left hlam, rat_mul_le_zero_iff hlam]; exact hle
    rw [ite_eq_right hle, ite_eq_right hle2]
    apply VerifiedRun.ext
    · dsimp only [scaleVerifiedRun, scaleRunState, scaleCoreGraph]
      rw [scaleCoreNode_measure, rat_fclamp_zero_mul_left hlam, emitUnhandled_scale adp1 adp2 lam hlam hdim]
    · dsimp only [scaleVerifiedRun, scaleRunState, scaleCoreGraph]
      simp only [scaleCoreNode_measure, rat_fclamp_zero_mul_left hlam, emitUnhandled_scale adp1 adp2 lam hlam hdim,
                 ledgerUnhandled_scale, ← rat_mul_sub, rat_mul_eq_zero_iff hlam, rat_fmin_mul_left hlam]
      congr 1 <;> funext u <;> split <;> simp only [Rat.mul_add, Rat.mul_neg] <;> rfl

private theorem vrAccumulateHeadToNode_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (decay : DecayModel) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus) (gamma : Rat)
    (htok1 : ∃ t ts, vr.run.pendingTokens = t :: ts ∧ t.measureId = (cg.nodes t.targetNode).measure)
    (htok2 : ∃ t ts, (scaleVerifiedRun cg lam hlam vr).run.pendingTokens = t :: ts ∧ t.measureId = ((scaleCoreGraph lam cg).nodes t.targetNode).measure) :
    vrAccumulateHeadToNode adp2 decay (scaleVerifiedRun cg lam hlam vr) gamma htok2 =
    scaleVerifiedRun cg lam hlam (vrAccumulateHeadToNode adp1 decay vr gamma htok1) := by
  rcases htok1 with ⟨t, ts, h1, hmeq⟩
  rcases vr with ⟨w0, r0, inv0⟩; cases r0; dsimp only at h1 htok2 ⊢; subst h1
  rename_i ctx rid st io il stg nid na nl ndd nca nzr ib ic oc uc led
  unfold vrAccumulateHeadToNode
  dsimp only [scaleVerifiedRun, scaleRunState, scaleCoreGraph, List.map]
  let beta0 : Rat := if t.isContinuous && decide (gamma > 0) && decide (t.effSpan > 0) then fclamp (decay.eval gamma t.effSpan).2 0 1 else 1
  have htw1 : tokenWeightedLoci (scaleToken lam t) 1 = (tokenWeightedLoci t 1).map (fun p => (p.1, lam * p.2)) :=
    tokenWeightedLoci_scale lam hlam t 1
  have htwb : tokenWeightedLoci (scaleToken lam t) beta0 = (tokenWeightedLoci t beta0).map (fun p => (p.1, lam * p.2)) :=
    tokenWeightedLoci_scale lam hlam t beta0
  have hrp0 : resolvePoolLocus adp2 w0 (scaleToken lam t).locus none ((tokenWeightedLoci t 1).map (fun p => (p.1, lam * p.2))) =
              resolvePoolLocus adp1 w0 t.locus none (tokenWeightedLoci t 1) := by
    simpa [Option.map_none, scaleToken] using resolvePoolLocus_scale adp1 adp2 lam hlam hdim.1 w0 t.locus none (tokenWeightedLoci t 1)
  have hneed :
      (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) ||
        !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) =
      (decide (t.amount - beta0 * t.amount > 0) ||
        !(decide (na t.targetNode > 0) && decide (beta0 * t.amount > 0))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    simp only [scaleToken, rat_mul_comm_left, ← rat_mul_sub, rat_mul_gt_zero_iff hlam]
  have hbatch :
      (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) ||
            !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true
       then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1)
       else (w0, (scaleToken lam t).locus)) =
      (if (decide (t.amount - beta0 * t.amount > 0) ||
            !(decide (na t.targetNode > 0) && decide (beta0 * t.amount > 0))) = true
       then resolvePoolLocus adp1 w0 t.locus none (tokenWeightedLoci t 1)
       else (w0, t.locus)) := by
    rw [hneed, htw1, hrp0]; rfl
  have hmerge2 : ∀ wA (locA : Locus),
      (if lam * na (scaleToken lam t).targetNode > 0 ∧ beta0 * (scaleToken lam t).amount > 0 then
        let existingOpt := match nl (scaleToken lam t).targetNode with | some oldL => some (oldL, lam * na (scaleToken lam t).targetNode) | none => none
        let (w1, ml) := resolvePoolLocus adp2 wA locA existingOpt (tokenWeightedLoci (scaleToken lam t) beta0)
        (w1, some ml)
      else if lam * na (scaleToken lam t).targetNode > 0 then (wA, nl (scaleToken lam t).targetNode) else (wA, some locA)) =
      (if na t.targetNode > 0 ∧ beta0 * t.amount > 0 then
        let existingOpt := match nl t.targetNode with | some oldL => some (oldL, na t.targetNode) | none => none
        let (w1, ml) := resolvePoolLocus adp1 wA locA existingOpt (tokenWeightedLoci t beta0)
        (w1, some ml)
      else if na t.targetNode > 0 then (wA, nl t.targetNode) else (wA, some locA)) := by
    intro wA locA
    have hcond1 : (lam * na (scaleToken lam t).targetNode > 0 ∧ beta0 * (scaleToken lam t).amount > 0) ↔
                  (na t.targetNode > 0 ∧ beta0 * t.amount > 0) := by
      change (lam * na t.targetNode > 0 ∧ beta0 * (lam * t.amount) > 0) ↔ _
      rw [rat_mul_comm_left, rat_mul_gt_zero_iff hlam, rat_mul_gt_zero_iff hlam]
    have hcond2 : (lam * na (scaleToken lam t).targetNode > 0) ↔ (na t.targetNode > 0) :=
      rat_mul_gt_zero_iff hlam
    by_cases h1c : na t.targetNode > 0 ∧ beta0 * t.amount > 0
    · rw [ite_eq_left h1c, ite_eq_left (hcond1.mpr h1c)]
      have hex : (match nl (scaleToken lam t).targetNode with | some oldL => some (oldL, lam * na (scaleToken lam t).targetNode) | none => none) =
                 (match nl t.targetNode with | some oldL => some (oldL, na t.targetNode) | none => none).map (fun p : Locus × Rat => (p.1, lam * p.2)) := by
        dsimp only [scaleToken]; cases nl t.targetNode <;> rfl
      dsimp only
      rw [hex, htwb, resolvePoolLocus_scale adp1 adp2 lam hlam hdim.1]
    · rw [ite_eq_right h1c, ite_eq_right (mt hcond1.mp h1c)]
      by_cases h2c : na t.targetNode > 0
      · rw [ite_eq_left h2c, ite_eq_left (hcond2.mpr h2c)]; rfl
      · rw [ite_eq_right h2c, ite_eq_right (mt hcond2.mp h2c)]
  have hbe_eq : (if (scaleToken lam t).isContinuous && decide (gamma > 0) && decide ((scaleToken lam t).effSpan > 0) then fclamp (decay.eval gamma (scaleToken lam t).effSpan).2 0 1 else 1) = beta0 := rfl
  have hleak_eq : (scaleToken lam t).amount - beta0 * (scaleToken lam t).amount = lam * (t.amount - beta0 * t.amount) := by
    change lam * t.amount - beta0 * (lam * t.amount) = _
    rw [rat_mul_comm_left, ← rat_mul_sub]
  have hkept_eq : beta0 * (scaleToken lam t).amount = lam * (beta0 * t.amount) := by
    change beta0 * (lam * t.amount) = _; exact rat_mul_comm_left ..
  have hmeas_eq : ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure = (cg.nodes t.targetNode).measure :=
    scaleCoreNode_measure lam (cg.nodes t.targetNode)
  apply VerifiedRun.ext
  · change (let wb := if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)
            let eu := emitUnhandled adp2 wb.1 nid (uc.map (scaleUnhandledCh lam)) ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure (scaleToken lam t).effSpan ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount) wb.2 (some (.nodeLeak (scaleToken lam t).targetNode.val)) stg ctx rid
            (if lam * na (scaleToken lam t).targetNode > 0 ∧ beta0 * (scaleToken lam t).amount > 0 then
              let existingOpt := match nl (scaleToken lam t).targetNode with | some oldL => some (oldL, lam * na (scaleToken lam t).targetNode) | none => none
              let (w1, ml) := resolvePoolLocus adp2 eu.1 wb.2 existingOpt (tokenWeightedLoci (scaleToken lam t) beta0)
              (w1, some ml)
            else if lam * na (scaleToken lam t).targetNode > 0 then (eu.1, nl (scaleToken lam t).targetNode) else (eu.1, some wb.2)).1) = _
    dsimp only
    rw [hbatch, hmeas_eq, hleak_eq, emitUnhandled_scale adp1 adp2 lam hlam hdim]
    exact congrArg Prod.fst (hmerge2 _ _)
  · change ({ contextId := ctx, runId := rid, status := st, inEntriesOpened := io, initLocus := il, sourceTag := stg
            , nextChannelId := (emitUnhandled adp2 (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).1 nid (uc.map (scaleUnhandledCh lam)) ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure (scaleToken lam t).effSpan ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount) (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).2 (some (.nodeLeak (scaleToken lam t).targetNode.val)) stg ctx rid).2.1
            , nodeAcc := fun u => if u = (scaleToken lam t).targetNode then lam * na u + beta0 * (scaleToken lam t).amount else lam * na u
            , nodeLocus := fun u => if u = (scaleToken lam t).targetNode then
                (if lam * na (scaleToken lam t).targetNode > 0 ∧ beta0 * (scaleToken lam t).amount > 0 then
                  let existingOpt := match nl (scaleToken lam t).targetNode with | some oldL => some (oldL, lam * na (scaleToken lam t).targetNode) | none => none
                  let (w1, ml) := resolvePoolLocus adp2 (emitUnhandled adp2 (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).1 nid (uc.map (scaleUnhandledCh lam)) ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure (scaleToken lam t).effSpan ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount) (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).2 (some (.nodeLeak (scaleToken lam t).targetNode.val)) stg ctx rid).1 (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).2 existingOpt (tokenWeightedLoci (scaleToken lam t) beta0)
                  (w1, some ml)
                else if lam * na (scaleToken lam t).targetNode > 0 then ((emitUnhandled adp2 (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).1 nid (uc.map (scaleUnhandledCh lam)) ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure (scaleToken lam t).effSpan ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount) (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).2 (some (.nodeLeak (scaleToken lam t).targetNode.val)) stg ctx rid).1, nl (scaleToken lam t).targetNode)
                else ((emitUnhandled adp2 (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).1 nid (uc.map (scaleUnhandledCh lam)) ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure (scaleToken lam t).effSpan ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount) (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).2 (some (.nodeLeak (scaleToken lam t).targetNode.val)) stg ctx rid).1, some (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).2)).2
              else nl u
            , nodeDecayedDt := ndd
            , nodeCleanAcc := fun u => if u = (scaleToken lam t).targetNode ∧ ((scaleToken lam t).cleanCredit && (scaleToken lam t).zeroRejected.isEmpty) = true then lam * nca u + beta0 * (scaleToken lam t).amount else lam * nca u
            , nodeZeroRejected := fun u => if u = (scaleToken lam t).targetNode then mergeRejections (lam * na (scaleToken lam t).targetNode) (beta0 * (scaleToken lam t).amount) (nzr u) (scaleToken lam t).zeroRejected else nzr u
            , intBufs := ib.map (scaleIntBuf lam), inChannels := ic.map (scaleInCh lam), outChannels := oc.map (scaleOutCh lam)
            , unhandledChs := (emitUnhandled adp2 (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).1 nid (uc.map (scaleUnhandledCh lam)) ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure (scaleToken lam t).effSpan ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount) (if (decide ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount > 0) || !(decide (lam * na (scaleToken lam t).targetNode > 0) && decide (beta0 * (scaleToken lam t).amount > 0))) = true then resolvePoolLocus adp2 w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) else (w0, (scaleToken lam t).locus)).2 (some (.nodeLeak (scaleToken lam t).targetNode.val)) stg ctx rid).2.2
            , pendingTokens := ts.map (scaleToken lam)
            , ledger := ledgerUnhandled (fun m => scaleLedger lam (led m)) ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure ((scaleToken lam t).amount - beta0 * (scaleToken lam t).amount) } : RunState nM nC nCV Locus) = _
    rw [hbatch, hmeas_eq, hleak_eq, emitUnhandled_scale adp1 adp2 lam hlam hdim, ledgerUnhandled_scale]
    congr 1
    · funext u; rw [hkept_eq]
      change (if u = t.targetNode then lam * na u + lam * (beta0 * t.amount) else lam * na u) =
             lam * (if u = t.targetNode then na u + beta0 * t.amount else na u)
      by_cases hu : u = t.targetNode <;> simp only [hu, ↓reduceIte, Rat.mul_add]
    · funext u; change (if u = t.targetNode then _ else nl u) = _
      by_cases hu : u = t.targetNode
      · simp only [hu, ↓reduceIte]; exact congrArg Prod.snd (hmerge2 _ _)
      · simp only [hu, ↓reduceIte]
    · funext u; rw [hkept_eq]
      change (if u = t.targetNode ∧ (t.cleanCredit && t.zeroRejected.isEmpty) = true then lam * nca u + lam * (beta0 * t.amount) else lam * nca u) =
             lam * (if u = t.targetNode ∧ (t.cleanCredit && t.zeroRejected.isEmpty) = true then nca u + beta0 * t.amount else nca u)
      by_cases hu : u = t.targetNode ∧ (t.cleanCredit && t.zeroRejected.isEmpty) = true
      · rw [ite_eq_left hu, ite_eq_left hu, Rat.mul_add]
      · rw [ite_eq_right hu, ite_eq_right hu]
    · funext u; rw [hkept_eq]
      change (if u = t.targetNode then mergeRejections (lam * na t.targetNode) (lam * (beta0 * t.amount)) (nzr u) t.zeroRejected else nzr u) =
             (if u = t.targetNode then mergeRejections (na t.targetNode) (beta0 * t.amount) (nzr u) t.zeroRejected else nzr u)
      by_cases hu : u = t.targetNode <;> simp only [hu, ↓reduceIte, mergeRejections, rat_mul_gt_zero_iff hlam]

private theorem vrFireFromNode_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus)
    (v : Fin nCV) (amt dTau : Rat) (loc : Locus) (es : List (CoreEdge nCV))
    (hamt1 : (0 : Rat) ≤ amt ∧ amt ≤ vr.run.nodeAcc v)
    (hamt2 : (0 : Rat) ≤ lam * amt ∧ lam * amt ≤ (scaleVerifiedRun cg lam hlam vr).run.nodeAcc v) :
    vrFireFromNode adp2 (scaleVerifiedRun cg lam hlam vr) v (lam * amt) dTau loc (es.map (scaleCoreEdge lam)) hamt2 =
    scaleVerifiedRun cg lam hlam (vrFireFromNode adp1 vr v amt dTau loc es hamt1) := by
  apply VerifiedRun.ext
  · unfold vrFireFromNode; dsimp only [scaleVerifiedRun_world, scaleVerifiedRun_run, scaleRunState, scaleCoreGraph]
    simp only [rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]
    rw [scaleCoreNode_measure, allocateEdges_scale,
        routeAllocated_scale adp1 adp2 lam hlam hdim.1,
        emitUnhandled_scale adp1 adp2 lam hlam hdim]
  · unfold vrFireFromNode; dsimp only [scaleVerifiedRun_world, scaleVerifiedRun_run, scaleRunState, scaleCoreGraph]
    simp only [rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]
    rw [scaleCoreNode_measure, allocateEdges_scale,
        routeAllocated_scale adp1 adp2 lam hlam hdim.1,
        emitUnhandled_scale adp1 adp2 lam hlam hdim]
    simp only [ledgerUnhandled_scale, ← rat_mul_sub, rat_mul_eq_zero_iff hlam, rat_clampNonneg_mul_left hlam]
    congr 1 <;> funext u <;> split <;> simp only [Rat.mul_add, Rat.mul_neg] <;> rfl

private theorem vrDropHeadUnhandled_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h1 : vr.run.pendingTokens = t :: ts)
    (h2 : (scaleVerifiedRun cg lam hlam vr).run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam))
    (dTau : Rat) (pk : Option UnhandledKey) :
    vrDropHeadUnhandled adp2 (scaleVerifiedRun cg lam hlam vr) (scaleToken lam t) (ts.map (scaleToken lam)) h2 dTau pk =
    scaleVerifiedRun cg lam hlam (vrDropHeadUnhandled adp1 vr t ts h1 dTau pk) := by
  apply VerifiedRun.ext <;>
    simp only [vrDropHeadUnhandled, scaleVerifiedRun, scaleRunState, scaleToken,
      emitUnhandled_scale adp1 adp2 lam hlam hdim, ledgerUnhandled_scale]

private theorem vrRouteHeadInternal_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus) (dTau qEps : Rat)
    (htok1 : ∃ t ts, vr.run.pendingTokens = t :: ts)
    (htok2 : ∃ t ts, (scaleVerifiedRun cg lam hlam vr).run.pendingTokens = t :: ts) :
    vrRouteHeadInternal adp2 (scaleVerifiedRun cg lam hlam vr) dTau qEps htok2 =
    scaleVerifiedRun cg lam hlam (vrRouteHeadInternal adp1 vr dTau qEps htok1) := by
  rcases htok1 with ⟨t, ts, h1⟩
  rcases vr with ⟨w0, r0, inv0⟩; cases r0; dsimp only at h1 htok2 ⊢; subst h1
  rename_i ctx rid st io il stg nid na nl ndd nca nzr ib ic oc uc led
  let vr0 : VerifiedRun cg W Locus :=
    ⟨w0, ⟨ctx, rid, st, io, il, stg, nid, na, nl, ndd, nca, nzr, ib, ic, oc, uc, t :: ts, led⟩, inv0⟩
  unfold vrRouteHeadInternal
  change (if (decide ((scaleToken lam t).zeroHops ≥ nCV) && decide (qEps > 0) && decide ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale)) = true then
            vrDropHeadUnhandled adp2 (scaleVerifiedRun cg lam hlam vr0) (scaleToken lam t) (ts.map (scaleToken lam)) rfl ((scaleToken lam t).terminalDt dTau)
              (if (scaleToken lam t).isContinuous then some (.routerSpill (scaleToken lam t).targetNode.val (scaleToken lam t).streamKey) else none)
          else _) =
         scaleVerifiedRun cg lam hlam
          (if (decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps * t.refScale)) = true then
            vrDropHeadUnhandled adp1 vr0 t ts rfl (t.terminalDt dTau)
              (if t.isContinuous then some (.routerSpill t.targetNode.val t.streamKey) else none)
          else _)
  have hcond :
      (decide ((scaleToken lam t).zeroHops ≥ nCV) && decide (qEps > 0) && decide ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale)) =
      (decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps * t.refScale)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    simp only [scaleToken, rat_mul_comm_left, rat_mul_lt_mul_iff_left hlam]
  by_cases hc : (decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps * t.refScale)) = true
  · have hc2 : (decide ((scaleToken lam t).zeroHops ≥ nCV) && decide (qEps > 0) && decide ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale)) = true := by
      rw [hcond]; exact hc
    rw [ite_eq_left hc, ite_eq_left hc2]
    exact vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vr0 t ts rfl rfl (t.terminalDt dTau)
      (if t.isContinuous then some (.routerSpill t.targetNode.val t.streamKey) else none)
  · have hc2 : ¬ ((decide ((scaleToken lam t).zeroHops ≥ nCV) && decide (qEps > 0) && decide ((scaleToken lam t).amount < qEps * (scaleToken lam t).refScale)) = true) := by
      rw [hcond]; exact hc
    rw [ite_eq_right hc, ite_eq_right hc2]
    dsimp only [vr0, scaleVerifiedRun, scaleRunState]
    apply VerifiedRun.ext
    · simp only [scaleToken, Token.terminalDt, Token.effSpan, coreOutEdges_scale, allocateEdges_scale]
      rw [routeAllocated_scale adp1 adp2 lam hlam hdim.1, emitUnhandled_scale adp1 adp2 lam hlam hdim]; rfl
    · simp only [scaleToken, Token.terminalDt, Token.effSpan, coreOutEdges_scale, allocateEdges_scale]
      rw [routeAllocated_scale adp1 adp2 lam hlam hdim.1, emitUnhandled_scale adp1 adp2 lam hlam hdim, ledgerUnhandled_scale]; rfl

private theorem vrStepOneIntBuf_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus) (eid : Nat) :
    vrStepOneIntBuf adp2 (scaleVerifiedRun cg lam hlam vr) eid =
    scaleVerifiedRun cg lam hlam (vrStepOneIntBuf adp1 vr eid) := by
  apply VerifiedRun.ext <;>
    simp only [vrStepOneIntBuf, scaleVerifiedRun, scaleRunState,
      stepOneIntBufList_scale adp1 adp2 lam hlam hdim.1, List.map_append]

private theorem vrFeedHeadToOutCh_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus)
    (htok1 : ∃ t ts, vr.run.pendingTokens = t :: ts)
    (htok2 : ∃ t ts, (scaleVerifiedRun cg lam hlam vr).run.pendingTokens = t :: ts)
    (cId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat) :
    vrFeedHeadToOutCh adp2 (scaleVerifiedRun cg lam hlam vr) htok2 cId params (topoB.scale lam) tickDt =
    scaleVerifiedRun cg lam hlam (vrFeedHeadToOutCh adp1 vr htok1 cId params topoB tickDt) := by
  rcases htok1 with ⟨t, ts, h1⟩
  rcases vr with ⟨w0, r0, inv0⟩; cases r0; dsimp only at h1 htok2 ⊢; subst h1
  rename_i ctx rid st io il stg nid na nl ndd nca nzr ib ic oc uc led
  let vr0 : VerifiedRun cg W Locus :=
    ⟨w0, ⟨ctx, rid, st, io, il, stg, nid, na, nl, ndd, nca, nzr, ib, ic, oc, uc, t :: ts, led⟩, inv0⟩
  unfold vrFeedHeadToOutCh
  change (if (scaleToken lam t).blockedAt (scaleToken lam t).targetNode = true then
            vrDropBlockedOutHead adp2 (scaleVerifiedRun cg lam hlam vr0) (scaleToken lam t) (ts.map (scaleToken lam)) rfl tickDt
          else _) =
         scaleVerifiedRun cg lam hlam
          (if t.blockedAt t.targetNode = true then
            vrDropBlockedOutHead adp1 vr0 t ts rfl tickDt
          else _)
  have hblock : (scaleToken lam t).blockedAt (scaleToken lam t).targetNode = t.blockedAt t.targetNode := rfl
  by_cases hbl : t.blockedAt t.targetNode = true
  · rw [ite_eq_left hbl, ite_eq_left (by rw [hblock]; exact hbl)]
    unfold vrDropBlockedOutHead
    exact vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vr0 t ts rfl rfl (t.terminalDt (clampNonneg (fmin t.remDt tickDt)))
      (if t.isContinuous then some (.restSpill t.targetNode.val t.streamKey) else none)
  · rw [ite_eq_right hbl, ite_eq_right (by rw [hblock]; exact hbl)]
    suffices hbody :
        vrFeedHeadToOutChWorldRun adp2 (scaleVerifiedRun cg lam hlam vr0)
          (scaleToken lam t) (ts.map (scaleToken lam)) cId params (topoB.scale lam) tickDt =
        let res := vrFeedHeadToOutChWorldRun adp1 vr0 t ts cId params topoB tickDt
        (res.1, scaleRunState lam res.2) by
      have h1 := congrArg Prod.fst hbody
      have h2 := congrArg Prod.snd hbody
      apply VerifiedRun.ext
      · exact h1
      · exact h2
    rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
    rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
    rcases hdim with ⟨hm, ho, hs, hcEq, hd⟩
    subst hcEq
    have hdim' : AdapterScalePair ⟨o1, s1, c2, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam := ⟨hm, ho, hs, rfl, hd⟩
    unfold vrFeedHeadToOutChWorldRun; dsimp only [vr0, scaleVerifiedRun, scaleRunState]
    rw [refillOutCh_scale ⟨o1, s1, c2, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hm]
    cases refillOutCh ⟨o1, s1, c2, m1, d1⟩ w0 t tickDt oc with
    | some p => simp only [Option.map_some]
    | none =>
      simp only [Option.map_none]
      have hrp' : resolvePoolLocus ⟨o2, s2, c2, m2, d2⟩ w0 (scaleToken lam t).locus none (tokenWeightedLoci (scaleToken lam t) 1) =
                  resolvePoolLocus ⟨o1, s1, c2, m1, d1⟩ w0 t.locus none (tokenWeightedLoci t 1) := by
        rw [tokenWeightedLoci_scale lam hlam]
        simpa [Option.map_none, scaleToken] using resolvePoolLocus_scale ⟨o1, s1, c2, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hm w0 t.locus none (tokenWeightedLoci t 1)
      rw [hrp']; simp only [scaleToken]
      let p0 := resolvePoolLocus ⟨o1, s1, c2, m1, d1⟩ w0 t.locus none (tokenWeightedLoci t 1)
      have hop := ho p0.1
        { channel := mkCh ctx rid nid, direction := .out, measureId := t.measureId, conceptId := some cId
        , params := params, topologyBandwidth := topoB, locus := p0.2, sourceTag := stg }
      cases h1o : o1 p0.1
        { channel := mkCh ctx rid nid, direction := .out, measureId := t.measureId, conceptId := some cId
        , params := params, topologyBandwidth := topoB, locus := p0.2, sourceTag := stg } with
      | mk w1raw rep =>
        simp only [h1o] at hop; dsimp only [p0] at hop; simp only [hop]
        have hdiag : ∀ b0 : Rat,
            (if lam * b0 < 0 then d2 w1raw { code := .bandwidthClamped, channel := some (mkCh ctx rid nid), reported := lam * b0, clamped := 0 } else w1raw) =
            (if b0 < 0 then d1 w1raw { code := .bandwidthClamped, channel := some (mkCh ctx rid nid), reported := b0, clamped := 0 } else w1raw) := fun b0 => by
          simp only [rat_mul_lt_zero_iff hlam]
          split
          · simpa [Rat.mul_zero] using (hd w1raw { code := .bandwidthClamped, channel := some (mkCh ctx rid nid), reported := b0, clamped := 0 }).1 (Or.inl rfl)
          · rfl
        cases rep.effectiveB with
        | infinite =>
          simp only [bwScale_inf]
          cases rep.shouldClose with
          | true =>
            simp only [↓reduceIte, coreExitEdges_scale, allocateEdges_scale,
              routeAllocated_scale ⟨o1, s1, c2, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hm,
              emitUnhandled_scale ⟨o1, s1, c2, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hdim',
              clampBandwidth, bwScale_inf, List.map_append, List.map_cons, List.map_nil,
              scaleOutCh, Rat.mul_zero, ledgerUnhandled_scale]; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, clampBandwidth, bwScale_inf,
              List.map_append, List.map_cons, List.map_nil, scaleOutCh, recordArrival, rat_mul_gt_zero_iff hlam]
            by_cases ht : t.amount > 0 <;> simp only [ht, ↓reduceIte] <;> rfl
        | finite b0 =>
          simp only [bwScale_finite, hdiag]
          cases rep.shouldClose with
          | true =>
            simp only [↓reduceIte, coreExitEdges_scale, allocateEdges_scale,
              routeAllocated_scale ⟨o1, s1, c2, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hm,
              emitUnhandled_scale ⟨o1, s1, c2, m1, d1⟩ ⟨o2, s2, c2, m2, d2⟩ lam hlam hdim',
              clampBandwidth, rat_clampNonneg_mul_left hlam, bwScale_finite, List.map_append, List.map_cons, List.map_nil,
              scaleOutCh, Rat.mul_zero, ledgerUnhandled_scale]; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, clampBandwidth, rat_clampNonneg_mul_left hlam, bwScale_finite,
              List.map_append, List.map_cons, List.map_nil, scaleOutCh, recordArrival, rat_mul_gt_zero_iff hlam]
            by_cases ht : t.amount > 0 <;> simp only [ht, ↓reduceIte] <;> rfl

private theorem vrPromoteByPred_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (p1 p2 : Token nM nCV Locus → Bool)
    (hp : ∀ t, p2 (scaleToken lam t) = p1 t) (vr : VerifiedRun cg W Locus) :
    vrPromoteByPred (scaleCoreGraph lam cg) p2 (scaleVerifiedRun cg lam hlam vr) =
    scaleVerifiedRun cg lam hlam (vrPromoteByPred cg p1 vr) := by
  have hex : ∀ ts : List (Token nM nCV Locus),
      extractFirst p2 (ts.map (scaleToken lam)) =
      (extractFirst p1 ts).map (fun q => (scaleToken lam q.1, q.2.map (scaleToken lam))) := by
    intro ts; induction ts with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, extractFirst, hp]
      cases p1 x with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]; cases extractFirst p1 xs <;> rfl
  have hex_eq : extractFirst p2 (scaleVerifiedRun cg lam hlam vr).run.pendingTokens =
      (extractFirst p1 vr.run.pendingTokens).map (fun q => (scaleToken lam q.1, q.2.map (scaleToken lam))) :=
    hex vr.run.pendingTokens
  unfold vrPromoteByPred
  split <;> split
  · rfl
  · rename_i h2 pt rest h1; rw [hex_eq, h1] at h2; cases h2
  · rename_i pt rest h2 h1; rw [hex_eq, h1] at h2; cases h2
  · rename_i pt2 rest2 h2 pt rest h1
    rw [hex_eq, h1] at h2; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl⟩
    apply VerifiedRun.ext <;> simp only [scaleVerifiedRun, scaleRunState, List.map_cons]

private theorem vrPromotePassThrough_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (vr : VerifiedRun cg W Locus) :
    vrPromotePassThrough (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr) =
    scaleVerifiedRun cg lam hlam (vrPromotePassThrough cg vr) := by
  apply vrPromoteByPred_scale lam hlam (isPassThroughToken cg) (isPassThroughToken (scaleCoreGraph lam cg)) _ vr
  intro t; unfold isPassThroughToken scaleCoreGraph scaleToken; dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, scaleCoreNode_measure]
  cases cg.nodes t.targetNode <;> simp [scaleCoreNode]

private theorem hasUpstreamReadyStage2_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (se : List Nat) (v : Fin nCV) :
    hasUpstreamReadyStage2 (scaleCoreGraph lam cg) (scaleRunState lam r) se v =
    hasUpstreamReadyStage2 cg r se v := by
  unfold hasUpstreamReadyStage2
  dsimp only [scaleRunState]
  rw [List.any_map, List.any_map, List.any_map]
  congr 1
  · congr 1
    · apply list_any_congr; intro b _
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      simp only [scaleIntBuf, coreReach_scaleCoreGraph, rat_mul_gt_zero_iff hlam]
    · apply list_any_congr; intro c _
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      simp only [scaleOutCh, coreReach_scaleCoreGraph, rat_mul_gt_zero_iff hlam,
                 bandwidth_scale_eq_inf_iff, ne_eq, bandwidth_scale_eq_zero_iff hlam]
  · apply list_any_congr; intro t _; cases t
    dsimp only [Function.comp, scaleCoreGraph, scaleToken, coreReach_scaleCoreGraph]
    cases cg.nodes _ <;> rfl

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
  unfold lifNextEventOpt scaleToken scaleRunState; dsimp only
  change (match scaleCoreNode lam (cg.nodes tn) with | .lif _ _ _ => _ | _ => none) = _
  cases cg.nodes tn with
  | router _ | worldOut _ _ _ _ => rfl
  | lif m0 theta gamma =>
    dsimp only [scaleCoreNode]
    have hmax : (r.pendingTokens.map (scaleToken lam)).foldl (fun acc x =>
        if decide (x.targetNode = tn ∧ x.measureId = m0) then fmax acc x.remDt else acc) rdt =
        r.pendingTokens.foldl (fun acc x =>
        if decide (x.targetNode = tn ∧ x.measureId = m0) then fmax acc x.remDt else acc) rdt := by
      rw [List.foldl_map]; rfl
    rw [decide_rat_mul_gt_zero hlam, hmax]
    cases hth : decide (theta > 0) with
    | false => simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
    | true =>
      simp only [Bool.not_true, Bool.or_false]
      cases decide (mid ≠ m0) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        generalize r.pendingTokens.foldl (fun acc x =>
          if decide (x.targetNode = tn ∧ x.measureId = m0) then fmax acc x.remDt else acc) rdt = maxRem
        rw [decide_rat_mul_ge_mul hlam]
        cases hacc : decide (r.nodeAcc tn ≥ theta) with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.any_map]
          change (if r.pendingTokens.any (fun x => decide (x.targetNode = tn ∧ x.measureId = m0 ∧ x.remDt = maxRem) && !x.isContinuous) = true then _ else _) = _
          generalize fmin (clampNonneg (clampNonneg (tickDt - clampNonneg maxRem) - r.nodeDecayedDt tn))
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
            simp only [decide_rat_mul_gt_zero hlam, decide_rat_mul_lt_mul hlam]
            split
            · exact rat_mul_comm_left _ lam _
            · rfl
          split
          · rfl
          · simp only [findNextLifRemDt_scale]
            let width := clampNonneg (maxRem - (findNextLifRemDt tn m0 maxRem r.pendingTokens).getD 0)
            let add := fun (acc : Rat) (x : Token nM nCV Locus) =>
              if decide (x.targetNode = tn ∧ x.measureId = m0 ∧ x.remDt = maxRem) && x.isContinuous
              then acc + x.amount * (width / x.effSpan) else acc
            have hsum : ∀ (xs : List (Token nM nCV Locus)) (init : Rat),
                (xs.map (scaleToken lam)).foldl add (lam * init) = lam * xs.foldl add init := by
              intro xs; induction xs with
              | nil => intro _; rfl
              | cons x xs ih =>
                intro init; simp only [List.map_cons, List.foldl_cons]
                rw [show add (lam * init) (scaleToken lam x) = lam * add init x by
                  cases x; dsimp only [add, scaleToken, Token.effSpan]
                  split
                  · rw [Rat.mul_add, Rat.mul_assoc]
                  · rfl]
                exact ih _
            have hsa := hsum r.pendingTokens 0; rw [Rat.mul_zero] at hsa
            dsimp only [add, width] at hsa
            have hend (a b u w : Rat) : a * (lam * u) + b * (lam * w) = lam * (a * u + b * w) := by
              rw [rat_mul_comm_left a, rat_mul_comm_left b, ← Rat.mul_add]
            rw [haPre, hsa, decide_rat_mul_lt_mul hlam, decide_rat_mul_gt_zero hlam,
                hend, decide_rat_mul_ge_mul hlam, bisectLifCrossing_scale _ _ _ _ _ _ _ lam hlam]

private theorem vrPromoteEarliestLifEvent_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cfg : RunConfig) (defOpt : Option (List Nat)) (tickDt : Rat)
    (vr : VerifiedRun cg W Locus) :
    vrPromoteEarliestLifEvent (scaleCoreGraph lam cg) cfg defOpt tickDt (scaleVerifiedRun cg lam hlam vr) =
    scaleVerifiedRun cg lam hlam (vrPromoteEarliestLifEvent cg cfg defOpt tickDt vr) := by
  unfold vrPromoteEarliestLifEvent
  cases cfg.stepMode with
  | fixed => rfl
  | exactSubstep =>
    have hpt_eq : (scaleVerifiedRun cg lam hlam vr).run.pendingTokens = vr.run.pendingTokens.map (scaleToken lam) := rfl
    cases hpt : vr.run.pendingTokens with
    | nil => simp only [hpt_eq, hpt, List.map_nil]
    | cons t ts =>
      simp only [hpt_eq, hpt, List.map_cons]
      have hdef : isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt (scaleVerifiedRun cg lam hlam vr).run (scaleToken lam t) =
                  isCascadeTokenDeferred cg cfg defOpt vr.run t :=
        isCascadeTokenDeferred_scale lam hlam cg cfg defOpt vr.run t
      by_cases hd : isCascadeTokenDeferred cg cfg defOpt vr.run t = true
      · rw [ite_eq_left hd, ite_eq_left (by rw [hdef]; exact hd)]
      · rw [ite_eq_right hd, ite_eq_right (by rw [hdef]; exact hd)]
        change (match scaleCoreNode lam (cg.nodes t.targetNode) with | .lif _ _ _ => _ | _ => _) = _
        cases hnd : cg.nodes t.targetNode with
        | router _ | worldOut _ _ _ _ => rfl
        | lif m0 _ _ =>
          dsimp only [scaleCoreNode]
          by_cases hne : t.measureId ≠ m0
          · have hne2 : (scaleToken lam t).measureId ≠ m0 := hne
            rw [ite_eq_left hne2, ite_eq_left hne]
          · have hne2 : ¬ ((scaleToken lam t).measureId ≠ m0) := hne
            rw [ite_eq_right hne2, ite_eq_right hne]
            have hkey (x : Token nM nCV Locus) :
                lifEventKey (scaleCoreGraph lam cg) cfg defOpt (scaleVerifiedRun cg lam hlam vr).run tickDt (scaleToken lam x) =
                lifEventKey cg cfg defOpt vr.run tickDt x := by
              unfold lifEventKey; dsimp only [scaleVerifiedRun]
              simp only [isCascadeTokenDeferred_scale lam hlam, lifNextEventOpt_scale lam hlam, hasStrictUpstreamPendingTok_scale]
            have hkeys : (scaleToken lam t :: ts.map (scaleToken lam)).map (lifEventKey (scaleCoreGraph lam cg) cfg defOpt (scaleVerifiedRun cg lam hlam vr).run tickDt) =
                         (t :: ts).map (lifEventKey cg cfg defOpt vr.run tickDt) := by
              rw [← List.map_cons (f := scaleToken lam), List.map_map, show _ ∘ scaleToken lam = _ from funext hkey]
            have hfold : ((scaleToken lam t :: ts.map (scaleToken lam)).map (lifEventKey (scaleCoreGraph lam cg) cfg defOpt (scaleVerifiedRun cg lam hlam vr).run tickDt)).foldl bestLifEvent none =
                         ((t :: ts).map (lifEventKey cg cfg defOpt vr.run tickDt)).foldl bestLifEvent none :=
              congrArg (fun l => l.foldl bestLifEvent none) hkeys
            simp only [List.map_cons] at hfold
            rw [hfold]
            cases (lifEventKey cg cfg defOpt vr.run tickDt t :: ts.map (lifEventKey cg cfg defOpt vr.run tickDt)).foldl bestLifEvent none with
            | none => rfl
            | some best =>
              exact vrPromoteByPred_scale lam hlam _ _ (fun x => by rw [hkey]) vr

private theorem vrPromoteEarliestLifWindow_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cfg : RunConfig) (defOpt : Option (List Nat))
    (vr : VerifiedRun cg W Locus) :
    vrPromoteEarliestLifWindow (scaleCoreGraph lam cg) cfg defOpt (scaleVerifiedRun cg lam hlam vr) =
    scaleVerifiedRun cg lam hlam (vrPromoteEarliestLifWindow cg cfg defOpt vr) := by
  unfold vrPromoteEarliestLifWindow
  cases cfg.stepMode with
  | fixed => rfl
  | exactSubstep =>
    have hpt_eq : (scaleVerifiedRun cg lam hlam vr).run.pendingTokens = vr.run.pendingTokens.map (scaleToken lam) := rfl
    cases hpt : vr.run.pendingTokens with
    | nil => simp only [hpt_eq, hpt, List.map_nil]
    | cons t ts =>
      simp only [hpt_eq, hpt, List.map_cons]
      have hdef : isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt (scaleVerifiedRun cg lam hlam vr).run (scaleToken lam t) =
                  isCascadeTokenDeferred cg cfg defOpt vr.run t :=
        isCascadeTokenDeferred_scale lam hlam cg cfg defOpt vr.run t
      by_cases hd : isCascadeTokenDeferred cg cfg defOpt vr.run t = true
      · rw [ite_eq_left hd, ite_eq_left (by rw [hdef]; exact hd)]
      · rw [ite_eq_right hd, ite_eq_right (by rw [hdef]; exact hd)]
        change (match scaleCoreNode lam (cg.nodes t.targetNode) with | .lif _ _ _ => _ | _ => _) = _
        cases hnd : cg.nodes t.targetNode with
        | router _ | worldOut _ _ _ _ => rfl
        | lif m0 th0 gm0 =>
          dsimp only [scaleCoreNode]
          have hmeas : ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure = m0 := by
            change (scaleCoreNode lam (cg.nodes t.targetNode)).measure = m0; rw [hnd]; rfl
          by_cases hne : t.measureId ≠ m0
          · have hne2 : (scaleToken lam t).measureId ≠ ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure := by
              change t.measureId ≠ _; rw [hmeas]; exact hne
            have hne1 : t.measureId ≠ (CoreNode.lif m0 th0 gm0 : CoreNode nM nC).measure := hne
            rw [ite_eq_left hne2, ite_eq_left hne1]
          · have hne2 : ¬ ((scaleToken lam t).measureId ≠ ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure) := by
              change ¬ (t.measureId ≠ _); rw [hmeas]; exact hne
            have hne1 : ¬ (t.measureId ≠ (CoreNode.lif m0 th0 gm0 : CoreNode nM nC).measure) := hne
            rw [ite_eq_right hne2, ite_eq_right hne1]
            have hmr : (ts.map (scaleToken lam)).foldl (fun acc x =>
                if decide (x.targetNode = (scaleToken lam t).targetNode ∧ x.measureId = (scaleToken lam t).measureId) then fmax acc x.remDt else acc) (scaleToken lam t).remDt =
                ts.foldl (fun acc x =>
                if decide (x.targetNode = t.targetNode ∧ x.measureId = t.measureId) then fmax acc x.remDt else acc) t.remDt := by
              rw [List.foldl_map]; rfl
            have hd_eq : ∀ mr,
                (scaleToken lam t :: ts.map (scaleToken lam)).any (fun x =>
                  decide (x.targetNode = (scaleToken lam t).targetNode ∧ x.measureId = (scaleToken lam t).measureId ∧ x.remDt = mr) && !x.isContinuous) =
                (t :: ts).any (fun x =>
                  decide (x.targetNode = t.targetNode ∧ x.measureId = t.measureId ∧ x.remDt = mr) && !x.isContinuous) := fun mr => by
              rw [← List.map_cons (f := scaleToken lam), List.any_map]; rfl
            exact vrPromoteByPred_scale lam hlam _ _ (fun tok => by
              change (decide (tok.targetNode = t.targetNode ∧ tok.measureId = t.measureId ∧ tok.remDt = (ts.map (scaleToken lam)).foldl _ (scaleToken lam t).remDt) &&
                      (if (scaleToken lam t :: ts.map (scaleToken lam)).any _ = true then !tok.isContinuous else true)) = _
              rw [hd_eq, hmr]) vr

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
    simp only [Token.portion, scaleToken, List.map_map, Function.comp_def, rat_mul_comm_left]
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
      rw [show (scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode = scaleCoreNode lam (cg.nodes t.targetNode) from rfl]
      cases cg.nodes t.targetNode with
      | router _ | worldOut _ _ _ _ => rfl
      | lif m th g =>
        dsimp only [scaleCoreNode]
        rw [show (scaleToken lam t).isContinuous = t.isContinuous from rfl,
            show (scaleToken lam t).measureId = t.measureId from rfl]
        split
        · rw [← List.map_cons, List.flatMap_map, List.map_flatMap]
          congr 1; funext x; rw [List.foldl_map]; exact hpiece t x _
        · rfl

private theorem vrPromoteCascadeReady_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cfg : RunConfig) (defOpt : Option (List Nat)) (tickDt : Rat)
    (vr : VerifiedRun cg W Locus) :
    vrPromoteCascadeReady (scaleCoreGraph lam cg) cfg defOpt tickDt (scaleVerifiedRun cg lam hlam vr) =
    scaleVerifiedRun cg lam hlam (vrPromoteCascadeReady cg cfg defOpt tickDt vr) := by
  unfold vrPromoteCascadeReady
  have hfinish : ∀ u : VerifiedRun cg W Locus,
      vrAlignLifInputs cfg.stepMode (vrPromoteEarliestLifWindow (scaleCoreGraph lam cg) cfg defOpt
        (vrPromoteEarliestLifEvent (scaleCoreGraph lam cg) cfg defOpt tickDt (scaleVerifiedRun cg lam hlam u)))
        (mixedLifEvent (scaleCoreGraph lam cg) cfg
          (vrPromoteEarliestLifWindow (scaleCoreGraph lam cg) cfg defOpt
            (vrPromoteEarliestLifEvent (scaleCoreGraph lam cg) cfg defOpt tickDt (scaleVerifiedRun cg lam hlam u))).run tickDt) =
      scaleVerifiedRun cg lam hlam (vrAlignLifInputs cfg.stepMode (vrPromoteEarliestLifWindow cg cfg defOpt
        (vrPromoteEarliestLifEvent cg cfg defOpt tickDt u))
        (mixedLifEvent cg cfg (vrPromoteEarliestLifWindow cg cfg defOpt (vrPromoteEarliestLifEvent cg cfg defOpt tickDt u)).run tickDt)) := by
    intro u
    rw [vrPromoteEarliestLifEvent_scale lam hlam, vrPromoteEarliestLifWindow_scale lam hlam]
    apply VerifiedRun.ext
    · rfl
    · rw [scaleVerifiedRun_run, mixedLifEvent_scale lam hlam]
      simp only [vrAlignLifInputs, scaleVerifiedRun_run, scaleRunState, alignLifInputs_scale]
  dsimp only
  rw [vrPromotePassThrough_scale lam hlam]
  cases hm : cfg.stepMode with
  | fixed =>
    dsimp only
    simpa only [hm] using hfinish (vrPromotePassThrough cg vr)
  | exactSubstep =>
    cases defOpt with
    | none =>
      dsimp only
      rw [vrPromoteByPred_scale lam hlam _ _ (fun tok => by
            change (!isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg none (scaleRunState lam _) (scaleToken lam tok) &&
                    !hasStrictUpstreamPendingTok (scaleCoreGraph lam cg) (scaleRunState lam _) (scaleToken lam tok)) = _
            rw [isCascadeTokenDeferred_scale lam hlam, hasStrictUpstreamPendingTok_scale])]
      simpa only [hm] using hfinish _
    | some stepped =>
      dsimp only
      rw [vrPromoteByPred_scale lam hlam _ _ (fun tok => by
            change (!isDeferredExactLifToken (scaleCoreGraph lam cg) (scaleRunState lam _) stepped (scaleToken lam tok)) = _
            rw [isDeferredExactLifToken_scale lam hlam]),
          vrPromoteByPred_scale lam hlam _ _ (fun tok => by
            change (!isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg (some stepped) (scaleRunState lam _) (scaleToken lam tok) &&
                    !hasStrictUpstreamPendingTok (scaleCoreGraph lam cg) (scaleRunState lam _) (scaleToken lam tok)) = _
            rw [isCascadeTokenDeferred_scale lam hlam, hasStrictUpstreamPendingTok_scale])]
      simpa only [hm] using hfinish _

private theorem coalesceHeadTokens_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {Locus : Type} [DecidableEq Locus]
    (lam : Rat) (hlam : (0 : Rat) < lam) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) :
    coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam)) =
    let r := coalesceHeadTokens cg t ts
    (scaleToken lam r.1, r.2.map (scaleToken lam)) := by
  have hcan (t2 : Token nM nCV Locus) :
      canCoalesceToken (scaleCoreGraph lam cg) (scaleToken lam t) (scaleToken lam t2) = canCoalesceToken cg t t2 := by
    unfold canCoalesceToken scaleCoreGraph scaleToken; dsimp only; cases cg.nodes t.targetNode <;> rfl
  have hsp : ∀ xs : List (Token nM nCV Locus),
      splitCoalesce (canCoalesceToken (scaleCoreGraph lam cg) (scaleToken lam t)) (xs.map (scaleToken lam)) =
      let p := splitCoalesce (canCoalesceToken cg t) xs
      (p.1.map (scaleToken lam), p.2.map (scaleToken lam)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, splitCoalesce, hcan, ih]; cases canCoalesceToken cg t x <;> rfl
  have hfold_amt : ∀ (xs : List (Token nM nCV Locus)) (init : Rat),
      (xs.map (scaleToken lam)).foldl (fun a x => a + x.amount) (lam * init) = lam * xs.foldl (fun a x => a + x.amount) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, scaleToken, ← Rat.mul_add]; exact ih _
  have hfold_ref : ∀ (xs : List (Token nM nCV Locus)) (init : Rat),
      (xs.map (scaleToken lam)).foldl (fun a x => fmax a x.refScale) (lam * init) = lam * xs.foldl (fun a x => fmax a x.refScale) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, scaleToken, rat_fmax_mul_left hlam]; exact ih _
  have hflat : ∀ xs : List (Token nM nCV Locus),
      (xs.map (scaleToken lam)).flatMap rawTokenLoci = (xs.flatMap rawTokenLoci).map (fun p => (p.1, lam * p.2)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hraw : rawTokenLoci (scaleToken lam x) = (rawTokenLoci x).map (fun p => (p.1, lam * p.2)) := by
        unfold rawTokenLoci scaleToken; cases x.lociWeights <;> rfl
      simp [List.map_cons, List.flatMap_cons, hraw, ih, List.map_append]
  unfold coalesceHeadTokens; rw [hsp]; dsimp only
  cases (splitCoalesce (canCoalesceToken cg t) ts).1 with
  | nil => rfl
  | cons m ms =>
    have ha0 := hfold_amt (m :: ms) 0; rw [Rat.mul_zero] at ha0
    have href : ((m :: ms).map (scaleToken lam)).foldl (fun a x => fmax a x.refScale) (scaleToken lam t).refScale =
                lam * (m :: ms).foldl (fun a x => fmax a x.refScale) t.refScale := hfold_ref (m :: ms) t.refScale
    have hfl := hflat (t :: m :: ms)
    have hzh : ((m :: ms).map (scaleToken lam)).foldl (fun a x => max a x.zeroHops) (scaleToken lam t).zeroHops =
               (m :: ms).foldl (fun a x => max a x.zeroHops) t.zeroHops := by
      rw [List.foldl_map]; rfl
    have hrem : ((m :: ms).map (scaleToken lam)).foldl (fun a x => fmax a x.remDt) (scaleToken lam t).remDt =
                (m :: ms).foldl (fun a x => fmax a x.remDt) t.remDt := by
      rw [List.foldl_map]; rfl
    have hspn : ((m :: ms).map (scaleToken lam)).foldl (fun a x => fmax a x.spanDt) (scaleToken lam t).spanDt =
                (m :: ms).foldl (fun a x => fmax a x.spanDt) t.spanDt := by
      rw [List.foldl_map]; rfl
    have hzr : ((m :: ms).map (scaleToken lam)).flatMap (fun x => x.zeroRejected) =
               (m :: ms).flatMap (fun x => x.zeroRejected) := by
      rw [List.flatMap_map]; rfl
    simp only [List.map_cons] at hfl ha0 href hzh hrem hspn hzr ⊢
    rw [ha0, href, hzh, hrem, hspn, hzr, hfl]
    dsimp only [scaleToken]
    rw [maxWeightLocus_scale_invariant t.locus lam hlam, ← Rat.mul_add]

private theorem vrCoalesceWithHead_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (lam : Rat) (hlam : (0 : Rat) < lam) (vr : VerifiedRun cg W Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h1 : vr.run.pendingTokens = t :: ts)
    (h2 : (scaleVerifiedRun cg lam hlam vr).run.pendingTokens = scaleToken lam t :: ts.map (scaleToken lam)) :
    vrCoalesceWithHead (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr) (scaleToken lam t) (ts.map (scaleToken lam)) h2 =
    scaleVerifiedRun cg lam hlam (vrCoalesceWithHead cg vr t ts h1) := by
  apply VerifiedRun.ext <;>
    simp only [vrCoalesceWithHead, scaleVerifiedRun, scaleRunState, coalesceHeadTokens_scale lam hlam, List.map_cons]

private theorem vrDecaySingleLifNode_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus)
    (v : Fin nCV) (theta gamma tau tickDt : Rat) :
    vrDecaySingleLifNode adp2 cfg (scaleVerifiedRun cg lam hlam vr) v (lam * theta) gamma tau tickDt =
    scaleVerifiedRun cg lam hlam (vrDecaySingleLifNode adp1 cfg vr v theta gamma tau tickDt) := by
  unfold vrDecaySingleLifNode
  by_cases hdt : fmin (clampNonneg tau) (clampNonneg (tickDt - vr.run.nodeDecayedDt v)) ≤ 0
  · rw [ite_eq_left hdt, ite_eq_left (show fmin (clampNonneg tau) (clampNonneg (tickDt - (scaleVerifiedRun cg lam hlam vr).run.nodeDecayedDt v)) ≤ 0 from hdt)]
  · rw [ite_eq_right hdt, ite_eq_right (show ¬ (fmin (clampNonneg tau) (clampNonneg (tickDt - (scaleVerifiedRun cg lam hlam vr).run.nodeDecayedDt v)) ≤ 0) from hdt)]
    let dt := fmin (clampNonneg tau) (clampNonneg (tickDt - vr.run.nodeDecayedDt v))
    let fnd := fun u => if u = v then vr.run.nodeDecayedDt u + dt else vr.run.nodeDecayedDt u
    have hmark : vrSetNodeDecayedDt (scaleVerifiedRun cg lam hlam vr) fnd =
                 scaleVerifiedRun cg lam hlam (vrSetNodeDecayedDt vr fnd) :=
      VerifiedRun.ext rfl rfl
    change (let vr1 := vrSetNodeDecayedDt (scaleVerifiedRun cg lam hlam vr) fnd;
            if gamma > 0 ∧ vr1.run.nodeAcc v > 0 ∧ vr1.run.nodeAcc v < lam * theta then
              vrLeakNode adp2 vr1 v ((1 - fclamp (cfg.decayModel.eval gamma dt).1 0 1) * vr1.run.nodeAcc v) dt true
            else vr1) =
           scaleVerifiedRun cg lam hlam (let vr1 := vrSetNodeDecayedDt vr fnd;
            if gamma > 0 ∧ vr1.run.nodeAcc v > 0 ∧ vr1.run.nodeAcc v < theta then
              vrLeakNode adp1 vr1 v ((1 - fclamp (cfg.decayModel.eval gamma dt).1 0 1) * vr1.run.nodeAcc v) dt true
            else vr1)
    dsimp only; rw [hmark]
    let vr1 := vrSetNodeDecayedDt vr fnd
    have hcond : (gamma > 0 ∧ (scaleVerifiedRun cg lam hlam vr1).run.nodeAcc v > 0 ∧ (scaleVerifiedRun cg lam hlam vr1).run.nodeAcc v < lam * theta) ↔
                 (gamma > 0 ∧ vr1.run.nodeAcc v > 0 ∧ vr1.run.nodeAcc v < theta) := by
      change (gamma > 0 ∧ lam * vr1.run.nodeAcc v > 0 ∧ lam * vr1.run.nodeAcc v < lam * theta) ↔ _
      rw [rat_mul_gt_zero_iff hlam, rat_mul_lt_mul_iff_left hlam]
    by_cases hc : gamma > 0 ∧ vr1.run.nodeAcc v > 0 ∧ vr1.run.nodeAcc v < theta
    · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
      change vrLeakNode adp2 (scaleVerifiedRun cg lam hlam vr1) v
        ((1 - fclamp (cfg.decayModel.eval gamma dt).1 0 1) * (lam * vr1.run.nodeAcc v)) dt true = _
      rw [rat_mul_comm_left]
      exact vrLeakNode_scale adp1 adp2 lam hlam hdim vr1 v _ dt true
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.mp hc)]

private theorem vrSplitHeadToken_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (vr : VerifiedRun cg W Locus) (amt1Raw tau0 remDt2 : Rat)
    (htok1 : ∃ t ts, vr.run.pendingTokens = t :: ts)
    (htok2 : ∃ t ts, (scaleVerifiedRun cg lam hlam vr).run.pendingTokens = t :: ts) :
    vrSplitHeadToken (scaleVerifiedRun cg lam hlam vr) (lam * amt1Raw) tau0 remDt2 htok2 =
    scaleVerifiedRun cg lam hlam (vrSplitHeadToken vr amt1Raw tau0 remDt2 htok1) := by
  rcases htok1 with ⟨t, ts, h1⟩
  rcases vr with ⟨w0, r0, inv0⟩; cases r0; dsimp only at h1 htok2 ⊢; subst h1
  unfold vrSplitHeadToken splitHeadTokenFirst splitHeadTokenTail
  dsimp only [scaleVerifiedRun, scaleRunState, List.map]
  have hlw (f : Rat) :
      (t.lociWeights.map (fun p => (p.1, lam * p.2))).map (fun p => (p.1, f * p.2)) =
      (t.lociWeights.map (fun p => (p.1, f * p.2))).map (fun p => (p.1, lam * p.2)) := by
    rw [List.map_map, List.map_map]; apply List.map_congr_left; intro p _; simp only [Function.comp, rat_mul_comm_left]
  apply VerifiedRun.ext
  · rfl
  · by_cases hpos : t.amount > 0
    · by_cases hrem : t.amount - fclamp amt1Raw 0 t.amount = 0
      · simp only [scaleToken, rat_fclamp_zero_mul_left hlam, ← rat_mul_sub, rat_mul_eq_zero_iff hlam,
          rat_mul_gt_zero_iff hlam, rat_mul_div_mul_left hlam, hpos, hrem, ↓reduceIte,
          rat_mul_comm_left, hlw]; rfl
      · simp only [scaleToken, rat_fclamp_zero_mul_left hlam, ← rat_mul_sub, rat_mul_eq_zero_iff hlam,
          rat_mul_gt_zero_iff hlam, rat_mul_div_mul_left hlam, hpos, hrem, ↓reduceIte,
          List.map_cons, rat_mul_comm_left, hlw]; rfl
    · by_cases hrem : t.amount - fclamp amt1Raw 0 t.amount = 0
      · simp only [scaleToken, rat_fclamp_zero_mul_left hlam, ← rat_mul_sub, rat_mul_eq_zero_iff hlam,
          rat_mul_gt_zero_iff hlam, hpos, hrem, ↓reduceIte,
          rat_mul_comm_left, hlw]; rfl
      · simp only [scaleToken, rat_fclamp_zero_mul_left hlam, ← rat_mul_sub, rat_mul_eq_zero_iff hlam,
          rat_mul_gt_zero_iff hlam, hpos, hrem, ↓reduceIte,
          List.map_cons, rat_mul_comm_left, hlw]; rfl

private theorem vrFireWhileReady_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (v : Fin nCV) (theta remDt : Rat) (fuel : Nat)
    (vr : VerifiedRun cg W Locus) :
    vrFireWhileReady adp2 v (lam * theta) remDt (scaleVerifiedRun cg lam hlam vr) fuel =
    let r := vrFireWhileReady adp1 v theta remDt vr fuel
    (scaleVerifiedRun cg lam hlam r.1, r.2) := by
  induction fuel generalizing vr with
  | zero => rfl
  | succ fuel' ih =>
    unfold vrFireWhileReady
    have hcond : (lam * theta > 0 ∧ (scaleVerifiedRun cg lam hlam vr).run.nodeAcc v ≥ lam * theta) ↔
                 (theta > 0 ∧ vr.run.nodeAcc v ≥ theta) := by
      simp only [scaleVerifiedRun_run, scaleRunState, rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]
    by_cases hc : theta > 0 ∧ vr.run.nodeAcc v ≥ theta
    · rw [dite_eq_left hc, dite_eq_left (hcond.mpr hc)]
      have hfeq : vrFireFromNode adp2 (scaleVerifiedRun cg lam hlam vr) v (lam * theta) remDt
            (((scaleVerifiedRun cg lam hlam vr).run.nodeLocus v).getD (scaleVerifiedRun cg lam hlam vr).run.initLocus)
            (coreOutEdges (scaleCoreGraph lam cg) v) ⟨Rat.le_of_lt (hcond.mpr hc).1, (hcond.mpr hc).2⟩ =
          scaleVerifiedRun cg lam hlam (vrFireFromNode adp1 vr v theta remDt
            ((vr.run.nodeLocus v).getD vr.run.initLocus) (coreOutEdges cg v) ⟨Rat.le_of_lt hc.1, hc.2⟩) := by
        simp only [scaleVerifiedRun_run, scaleRunState, coreOutEdges_scale]
        exact vrFireFromNode_scale adp1 adp2 lam hlam hdim vr v theta remDt _ _ _ _
      dsimp only
      rw [hfeq]; exact ih _
    · rw [dite_eq_right hc, dite_eq_right (mt hcond.mp hc)]

/-! ## 6. Full `vrResolveCascade` & 4-Stage Pipeline Homogeneity -/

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

private theorem vrAccumulateLifWindow_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp1 adp2 : Adapter nM nC W Locus)
    (dm : DecayModel) (head : Token nM nCV Locus)
    (lam : Rat) (hlam : 0 < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (vr : VerifiedRun cg W Locus) (gm : Rat) (ht1 ht2) :
    vrAccumulateLifWindow adp2 dm (scaleToken lam head) (scaleVerifiedRun cg lam hlam vr) gm ht2 =
    scaleVerifiedRun cg lam hlam (vrAccumulateLifWindow adp1 dm head vr gm ht1) := by
  unfold vrAccumulateLifWindow
  suffices hstep : ∀ (a1 : VerifiedRun cg W Locus) (a2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
      a2 = scaleVerifiedRun cg lam hlam a1 →
      (let b := vrPromoteByPred (scaleCoreGraph lam cg) (scaleToken lam head).complementaryWindow a2
       match h : b.run.pendingTokens with
       | [] => a2
       | t :: ts =>
         if hv : (scaleToken lam head).complementaryWindow t = true ∧
                 t.measureId = ((scaleCoreGraph lam cg).nodes t.targetNode).measure then
           let c := vrCoalesceWithHead (scaleCoreGraph lam cg) b t ts h
           have hm : (coalesceHeadTokens (scaleCoreGraph lam cg) t ts).1.measureId =
               ((scaleCoreGraph lam cg).nodes (coalesceHeadTokens (scaleCoreGraph lam cg) t ts).1.targetNode).measure := by
             have hmt := coalesceHeadTokens_meta (scaleCoreGraph lam cg) t ts
             rw [hmt.1, hmt.2]; exact hv.2
           vrAccumulateHeadToNode adp2 dm c gm ⟨_, _, vrCoalesceWithHead_pendingTokens _ _ t ts h, hm⟩
         else a2) =
      scaleVerifiedRun cg lam hlam
      (let b := vrPromoteByPred cg head.complementaryWindow a1
       match h : b.run.pendingTokens with
       | [] => a1
       | t :: ts =>
         if hv : head.complementaryWindow t = true ∧ t.measureId = (cg.nodes t.targetNode).measure then
           let c := vrCoalesceWithHead cg b t ts h
           have hm : (coalesceHeadTokens cg t ts).1.measureId =
               (cg.nodes (coalesceHeadTokens cg t ts).1.targetNode).measure := by
             have hmt := coalesceHeadTokens_meta cg t ts
             rw [hmt.1, hmt.2]; exact hv.2
           vrAccumulateHeadToNode adp1 dm c gm ⟨_, _, vrCoalesceWithHead_pendingTokens _ _ t ts h, hm⟩
         else a1) by
    exact hstep _ _ (vrAccumulateHeadToNode_scale adp1 adp2 dm lam hlam hdim vr gm ht1 ht2)
  intro a1 a2 ha; subst ha
  suffices hstep2 : ∀ (b1 : VerifiedRun cg W Locus) (b2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
      b2 = scaleVerifiedRun cg lam hlam b1 →
      (match h : b2.run.pendingTokens with
       | [] => scaleVerifiedRun cg lam hlam a1
       | t :: ts =>
         if hv : (scaleToken lam head).complementaryWindow t = true ∧
                 t.measureId = ((scaleCoreGraph lam cg).nodes t.targetNode).measure then
           let c := vrCoalesceWithHead (scaleCoreGraph lam cg) b2 t ts h
           have hm : (coalesceHeadTokens (scaleCoreGraph lam cg) t ts).1.measureId =
               ((scaleCoreGraph lam cg).nodes (coalesceHeadTokens (scaleCoreGraph lam cg) t ts).1.targetNode).measure := by
             have hmt := coalesceHeadTokens_meta (scaleCoreGraph lam cg) t ts
             rw [hmt.1, hmt.2]; exact hv.2
           vrAccumulateHeadToNode adp2 dm c gm ⟨_, _, vrCoalesceWithHead_pendingTokens _ _ t ts h, hm⟩
         else scaleVerifiedRun cg lam hlam a1) =
      scaleVerifiedRun cg lam hlam
      (match h : b1.run.pendingTokens with
       | [] => a1
       | t :: ts =>
         if hv : head.complementaryWindow t = true ∧ t.measureId = (cg.nodes t.targetNode).measure then
           let c := vrCoalesceWithHead cg b1 t ts h
           have hm : (coalesceHeadTokens cg t ts).1.measureId =
               (cg.nodes (coalesceHeadTokens cg t ts).1.targetNode).measure := by
             have hmt := coalesceHeadTokens_meta cg t ts
             rw [hmt.1, hmt.2]; exact hv.2
           vrAccumulateHeadToNode adp1 dm c gm ⟨_, _, vrCoalesceWithHead_pendingTokens _ _ t ts h, hm⟩
         else a1) by
    exact hstep2 _ _ (vrPromoteByPred_scale lam hlam head.complementaryWindow (scaleToken lam head).complementaryWindow (fun _ => rfl) a1)
  intro b1 b2 hb; subst hb
  rcases b1 with ⟨w, r, inv⟩; cases r
  rename_i ctx rid st io il stg nid na nl ndd nca nzr ib ic oc uc pt led
  cases pt with
  | nil => rfl
  | cons t ts =>
    let b0 : VerifiedRun cg W Locus :=
      ⟨w, ⟨ctx, rid, st, io, il, stg, nid, na, nl, ndd, nca, nzr, ib, ic, oc, uc, t :: ts, led⟩, inv⟩
    change (if hv : (scaleToken lam head).complementaryWindow (scaleToken lam t) = true ∧
                     (scaleToken lam t).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure then
              let c2 := vrCoalesceWithHead (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam b0) (scaleToken lam t) (ts.map (scaleToken lam)) rfl
              vrAccumulateHeadToNode adp2 dm c2 gm _
            else scaleVerifiedRun cg lam hlam a1) =
           scaleVerifiedRun cg lam hlam (if hv : head.complementaryWindow t = true ∧ t.measureId = (cg.nodes t.targetNode).measure then
              let c1 := vrCoalesceWithHead cg b0 t ts rfl
              vrAccumulateHeadToNode adp1 dm c1 gm _
            else a1)
    have hm : ((scaleToken lam head).complementaryWindow (scaleToken lam t) = true ∧
        (scaleToken lam t).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure) ↔
        (head.complementaryWindow t = true ∧ t.measureId = (cg.nodes t.targetNode).measure) := by
      change (head.complementaryWindow t = true ∧ t.measureId = (scaleCoreNode lam (cg.nodes t.targetNode)).measure) ↔ _
      rw [scaleCoreNode_measure]
    by_cases hv : head.complementaryWindow t = true ∧ t.measureId = (cg.nodes t.targetNode).measure
    · rw [dite_eq_left hv, dite_eq_left (hm.mpr hv)]
      dsimp only
      have hc := vrCoalesceWithHead_scale lam hlam b0 t ts rfl rfl
      suffices hacc : ∀ (c1 : VerifiedRun cg W Locus) (c2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
          (hc1 : ∃ t ts, c1.run.pendingTokens = t :: ts ∧ t.measureId = (cg.nodes t.targetNode).measure)
          (hc2 : ∃ t ts, c2.run.pendingTokens = t :: ts ∧ t.measureId = ((scaleCoreGraph lam cg).nodes t.targetNode).measure),
          c2 = scaleVerifiedRun cg lam hlam c1 →
          vrAccumulateHeadToNode adp2 dm c2 gm hc2 = scaleVerifiedRun cg lam hlam (vrAccumulateHeadToNode adp1 dm c1 gm hc1) by
        exact hacc _ _ _ _ hc
      intro c1 c2 hc1 hc2 hceq; subst hceq
      exact vrAccumulateHeadToNode_scale adp1 adp2 dm lam hlam hdim c1 gm hc1 hc2
    · rw [dite_eq_right hv, dite_eq_right (mt hm.mp hv)]

private theorem vrResolveLifExactStep_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (vrC : VerifiedRun cg W Locus) (v : Fin nCV) (theta gamma tickDt : Rat)
    (tC : Token nM nCV Locus) (tsC : List (Token nM nCV Locus))
    (hC1 : vrC.run.pendingTokens = tC :: tsC)
    (hC2 : (scaleVerifiedRun cg lam hlam vrC).run.pendingTokens = scaleToken lam tC :: tsC.map (scaleToken lam))
    (hmC1 : tC.measureId = (cg.nodes tC.targetNode).measure)
    (hmC2 : (scaleToken lam tC).measureId = ((scaleCoreGraph lam cg).nodes (scaleToken lam tC).targetNode).measure)
    (fuel' : Nat) :
    vrResolveLifExactStep adp2 cfg (scaleVerifiedRun cg lam hlam vrC) v (lam * theta) gamma tickDt
      (scaleToken lam tC) (tsC.map (scaleToken lam)) hC2 hmC2 fuel' =
    let r := vrResolveLifExactStep adp1 cfg vrC v theta gamma tickDt tC tsC hC1 hmC1 fuel'
    (scaleVerifiedRun cg lam hlam r.1, r.2) := by
  unfold vrResolveLifExactStep
  have hready :
      (decide (lam * theta > 0) && decide ((scaleVerifiedRun cg lam hlam vrC).run.nodeAcc v ≥ lam * theta)) =
      (decide (theta > 0) && decide (vrC.run.nodeAcc v ≥ theta)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [scaleVerifiedRun_run, scaleRunState, Bool.and_eq_true, decide_eq_true_eq,
               rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]
  by_cases hr0 : (decide (theta > 0) && decide (vrC.run.nodeAcc v ≥ theta)) = true
  · rw [ite_eq_left hr0, ite_eq_left (by rw [hready]; exact hr0)]
    simp only [scaleToken, vrFireWhileReady_scale adp1 adp2 lam hlam hdim]
  · rw [ite_eq_right hr0, ite_eq_right (by rw [hready]; exact hr0)]
    have hAcc : ∀ (u1 : VerifiedRun cg W Locus) (u2 : VerifiedRun (scaleCoreGraph lam cg) W Locus) (ht1 ht2),
        u2 = scaleVerifiedRun cg lam hlam u1 →
        vrAccumulateHeadToNode adp2 cfg.decayModel u2 gamma ht2 =
        scaleVerifiedRun cg lam hlam (vrAccumulateHeadToNode adp1 cfg.decayModel u1 gamma ht1) := by
      intro u1 u2 ht1 ht2 heq; subst heq
      exact vrAccumulateHeadToNode_scale adp1 adp2 cfg.decayModel lam hlam hdim u1 gamma ht1 ht2
    have hWin : ∀ (u1 : VerifiedRun cg W Locus) (u2 : VerifiedRun (scaleCoreGraph lam cg) W Locus) (ht1 ht2),
        u2 = scaleVerifiedRun cg lam hlam u1 →
        vrAccumulateLifWindow adp2 cfg.decayModel (scaleToken lam tC) u2 gamma ht2 =
        scaleVerifiedRun cg lam hlam (vrAccumulateLifWindow adp1 cfg.decayModel tC u1 gamma ht1) := by
      intro u1 u2 ht1 ht2 heq; subst heq
      exact vrAccumulateLifWindow_scale adp1 adp2 cfg.decayModel tC lam hlam hdim u1 gamma ht1 ht2
    have hSp : ∀ (u1 : VerifiedRun cg W Locus) (u2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
        (a tau r2 : Rat) (ht1 ht2),
        u2 = scaleVerifiedRun cg lam hlam u1 →
        vrSplitHeadToken u2 (lam * a) tau r2 ht2 = scaleVerifiedRun cg lam hlam (vrSplitHeadToken u1 a tau r2 ht1) := by
      intro u1 u2 a tau r2 ht1 ht2 heq; subst heq
      exact vrSplitHeadToken_scale lam hlam u1 a tau r2 ht1 ht2
    have hDec : ∀ (u1 : VerifiedRun cg W Locus) (u2 : VerifiedRun (scaleCoreGraph lam cg) W Locus) (tau : Rat),
        u2 = scaleVerifiedRun cg lam hlam u1 →
        vrDecaySingleLifNode adp2 cfg u2 v (lam * theta) gamma tau tickDt =
        scaleVerifiedRun cg lam hlam (vrDecaySingleLifNode adp1 cfg u1 v theta gamma tau tickDt) := by
      intro u1 u2 tau heq; subst heq
      exact vrDecaySingleLifNode_scale adp1 adp2 cfg lam hlam hdim u1 v theta gamma tau tickDt
    have hFire : ∀ (u1 : VerifiedRun cg W Locus) (u2 : VerifiedRun (scaleCoreGraph lam cg) W Locus) (rem : Rat),
        u2 = scaleVerifiedRun cg lam hlam u1 →
        (let r := vrFireWhileReady adp2 v (lam * theta) rem u2 fuel'; (r.1, min r.2 fuel')) =
        (let r := vrFireWhileReady adp1 v theta rem u1 fuel'; (scaleVerifiedRun cg lam hlam r.1, min r.2 fuel')) := by
      intro u1 u2 rem heq; subst heq
      simp only [vrFireWhileReady_scale adp1 adp2 lam hlam hdim]
    suffices hbody : ∀ (vrPre1 : VerifiedRun cg W Locus) (vrPre2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
        (hpre1 : vrPre1.run.pendingTokens = tC :: tsC)
        (hpre2 : vrPre2.run.pendingTokens = scaleToken lam tC :: tsC.map (scaleToken lam)),
        vrPre2 = scaleVerifiedRun cg lam hlam vrPre1 →
        (let aPre := vrPre2.run.nodeAcc v
         let availDecay := clampNonneg (tickDt - vrPre2.run.nodeDecayedDt v)
         if (scaleToken lam tC).isContinuous && decide (lam * theta > 0) && decide (aPre < lam * theta) &&
            decide ((scaleToken lam tC).remDt > 0) && decide ((scaleToken lam tC).amount > 0) then
           let nextRemOpt := findNextLifRemDt v (scaleToken lam tC).measureId (scaleToken lam tC).remDt (scaleToken lam tC :: tsC.map (scaleToken lam))
           let rNext : Rat := nextRemOpt.getD 0
           let winDt : Rat := clampNonneg ((scaleToken lam tC).remDt - rNext)
           let winAmt : Rat := if nextRemOpt.isSome then (scaleToken lam tC).amount * (winDt / (scaleToken lam tC).effSpan) else (scaleToken lam tC).amount
           let effWinDecay := fmin winDt availDecay
           let aWin := if decide (effWinDecay > 0) && decide (gamma > 0)
                       then fclamp (cfg.decayModel.eval gamma effWinDecay).1 0 1 else 1
           let bWin := if decide (gamma > 0)
                       then fclamp (cfg.decayModel.eval gamma winDt).2 0 1 else 1
           let aEnd := aWin * aPre + bWin * winAmt
           if aEnd ≥ lam * theta then
             let tau0 := bisectLifCrossing cfg.decayModel effWinDecay (lam * theta) gamma aPre winAmt winDt
             let remAfter := clampNonneg ((scaleToken lam tC).remDt - tau0)
             let amt1 := (scaleToken lam tC).amount * (tau0 / (scaleToken lam tC).effSpan)
             let vrSp := vrSplitHeadToken vrPre2 amt1 tau0 remAfter ⟨scaleToken lam tC, tsC.map (scaleToken lam), hpre2⟩
             let vrDec := vrDecaySingleLifNode adp2 cfg vrSp v (lam * theta) gamma tau0 tickDt
             have hdec : vrDec.run.pendingTokens =
                 splitHeadTokenFirst (scaleToken lam tC) amt1 tau0 :: splitHeadTokenTail (scaleToken lam tC) (tsC.map (scaleToken lam)) amt1 remAfter :=
               (vrDecaySingleLifNode_pendingTokens adp2 cfg vrSp v (lam * theta) gamma tau0 tickDt).trans
                 (vrSplitHeadToken_pendingTokens vrPre2 amt1 tau0 remAfter (scaleToken lam tC) (tsC.map (scaleToken lam)) hpre2)
             let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec gamma ⟨_, _, hdec, hmC2⟩
             let fireRes := vrFireWhileReady adp2 v (lam * theta) remAfter vrAcc fuel'
             (fireRes.1, min fireRes.2 fuel')
           else if nextRemOpt.isSome then
             let vrSp := vrSplitHeadToken vrPre2 winAmt winDt rNext ⟨scaleToken lam tC, tsC.map (scaleToken lam), hpre2⟩
             let vrDec := vrDecaySingleLifNode adp2 cfg vrSp v (lam * theta) gamma winDt tickDt
             have hdec : vrDec.run.pendingTokens =
                 splitHeadTokenFirst (scaleToken lam tC) winAmt winDt :: splitHeadTokenTail (scaleToken lam tC) (tsC.map (scaleToken lam)) winAmt rNext :=
               (vrDecaySingleLifNode_pendingTokens adp2 cfg vrSp v (lam * theta) gamma winDt tickDt).trans
                 (vrSplitHeadToken_pendingTokens vrPre2 winAmt winDt rNext (scaleToken lam tC) (tsC.map (scaleToken lam)) hpre2)
             let vrAcc := vrAccumulateLifWindow adp2 cfg.decayModel (scaleToken lam tC) vrDec gamma ⟨_, _, hdec, hmC2⟩
             let fireRes := vrFireWhileReady adp2 v (lam * theta) rNext vrAcc fuel'
             (fireRes.1, min fireRes.2 fuel')
           else
             let vrDec := vrDecaySingleLifNode adp2 cfg vrPre2 v (lam * theta) gamma (scaleToken lam tC).remDt tickDt
             have hdec : vrDec.run.pendingTokens = scaleToken lam tC :: tsC.map (scaleToken lam) :=
               (vrDecaySingleLifNode_pendingTokens adp2 cfg vrPre2 v (lam * theta) gamma (scaleToken lam tC).remDt tickDt).trans hpre2
             let vrAcc := vrAccumulateLifWindow adp2 cfg.decayModel (scaleToken lam tC) vrDec gamma ⟨scaleToken lam tC, tsC.map (scaleToken lam), hdec, hmC2⟩
             let fireRes := vrFireWhileReady adp2 v (lam * theta) (clampNonneg ((scaleToken lam tC).remDt - (scaleToken lam tC).effSpan)) vrAcc fuel'
             (fireRes.1, min fireRes.2 fuel')
         else
           let vr1 := vrAccumulateHeadToNode adp2 cfg.decayModel vrPre2 gamma ⟨scaleToken lam tC, tsC.map (scaleToken lam), hpre2, hmC2⟩
           let fireRes := vrFireWhileReady adp2 v (lam * theta) (scaleToken lam tC).remDt vr1 fuel'
           (fireRes.1, min fireRes.2 fuel')) =
        (let r :=
          (let aPre := vrPre1.run.nodeAcc v
           let availDecay := clampNonneg (tickDt - vrPre1.run.nodeDecayedDt v)
           if tC.isContinuous && decide (theta > 0) && decide (aPre < theta) &&
              decide (tC.remDt > 0) && decide (tC.amount > 0) then
             let nextRemOpt := findNextLifRemDt v tC.measureId tC.remDt (tC :: tsC)
             let rNext : Rat := nextRemOpt.getD 0
             let winDt : Rat := clampNonneg (tC.remDt - rNext)
             let winAmt : Rat := if nextRemOpt.isSome then tC.amount * (winDt / tC.effSpan) else tC.amount
             let effWinDecay := fmin winDt availDecay
             let aWin := if decide (effWinDecay > 0) && decide (gamma > 0)
                         then fclamp (cfg.decayModel.eval gamma effWinDecay).1 0 1 else 1
             let bWin := if decide (gamma > 0)
                         then fclamp (cfg.decayModel.eval gamma winDt).2 0 1 else 1
             let aEnd := aWin * aPre + bWin * winAmt
             if aEnd ≥ theta then
               let tau0 := bisectLifCrossing cfg.decayModel effWinDecay theta gamma aPre winAmt winDt
               let remAfter := clampNonneg (tC.remDt - tau0)
               let amt1 := tC.amount * (tau0 / tC.effSpan)
               let vrSp := vrSplitHeadToken vrPre1 amt1 tau0 remAfter ⟨tC, tsC, hpre1⟩
               let vrDec := vrDecaySingleLifNode adp1 cfg vrSp v theta gamma tau0 tickDt
               have hdec : vrDec.run.pendingTokens =
                   splitHeadTokenFirst tC amt1 tau0 :: splitHeadTokenTail tC tsC amt1 remAfter :=
                 (vrDecaySingleLifNode_pendingTokens adp1 cfg vrSp v theta gamma tau0 tickDt).trans
                   (vrSplitHeadToken_pendingTokens vrPre1 amt1 tau0 remAfter tC tsC hpre1)
               let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec gamma ⟨_, _, hdec, hmC1⟩
               let fireRes := vrFireWhileReady adp1 v theta remAfter vrAcc fuel'
               (fireRes.1, min fireRes.2 fuel')
             else if nextRemOpt.isSome then
               let vrSp := vrSplitHeadToken vrPre1 winAmt winDt rNext ⟨tC, tsC, hpre1⟩
               let vrDec := vrDecaySingleLifNode adp1 cfg vrSp v theta gamma winDt tickDt
               have hdec : vrDec.run.pendingTokens =
                   splitHeadTokenFirst tC winAmt winDt :: splitHeadTokenTail tC tsC winAmt rNext :=
                 (vrDecaySingleLifNode_pendingTokens adp1 cfg vrSp v theta gamma winDt tickDt).trans
                   (vrSplitHeadToken_pendingTokens vrPre1 winAmt winDt rNext tC tsC hpre1)
               let vrAcc := vrAccumulateLifWindow adp1 cfg.decayModel tC vrDec gamma ⟨_, _, hdec, hmC1⟩
               let fireRes := vrFireWhileReady adp1 v theta rNext vrAcc fuel'
               (fireRes.1, min fireRes.2 fuel')
             else
               let vrDec := vrDecaySingleLifNode adp1 cfg vrPre1 v theta gamma tC.remDt tickDt
               have hdec : vrDec.run.pendingTokens = tC :: tsC :=
                 (vrDecaySingleLifNode_pendingTokens adp1 cfg vrPre1 v theta gamma tC.remDt tickDt).trans hpre1
               let vrAcc := vrAccumulateLifWindow adp1 cfg.decayModel tC vrDec gamma ⟨tC, tsC, hdec, hmC1⟩
               let fireRes := vrFireWhileReady adp1 v theta (clampNonneg (tC.remDt - tC.effSpan)) vrAcc fuel'
               (fireRes.1, min fireRes.2 fuel')
           else
             let vr1 := vrAccumulateHeadToNode adp1 cfg.decayModel vrPre1 gamma ⟨tC, tsC, hpre1, hmC1⟩
             let fireRes := vrFireWhileReady adp1 v theta tC.remDt vr1 fuel'
             (fireRes.1, min fireRes.2 fuel'))
         (scaleVerifiedRun cg lam hlam r.1, r.2)) by
      exact hbody _ _
        ((vrDecaySingleLifNode_pendingTokens adp1 cfg vrC v theta gamma _ tickDt).trans hC1)
        ((vrDecaySingleLifNode_pendingTokens adp2 cfg (scaleVerifiedRun cg lam hlam vrC) v (lam * theta) gamma _ tickDt).trans hC2)
        (vrDecaySingleLifNode_scale adp1 adp2 cfg lam hlam hdim vrC v theta gamma _ tickDt)
    intro vrPre1 vrPre2 hpre1 hpre2 hpreEq; subst hpreEq
    have hcont :
        ((scaleToken lam tC).isContinuous && decide (lam * theta > 0) &&
         decide ((scaleVerifiedRun cg lam hlam vrPre1).run.nodeAcc v < lam * theta) &&
         decide ((scaleToken lam tC).remDt > 0) && decide ((scaleToken lam tC).amount > 0)) =
        (tC.isContinuous && decide (theta > 0) && decide (vrPre1.run.nodeAcc v < theta) &&
         decide (tC.remDt > 0) && decide (tC.amount > 0)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      simp only [scaleToken, scaleVerifiedRun_run, scaleRunState, rat_mul_gt_zero_iff hlam, rat_mul_lt_mul_iff_left hlam]
    dsimp only
    by_cases hct : (tC.isContinuous && decide (theta > 0) && decide (vrPre1.run.nodeAcc v < theta) &&
                    decide (tC.remDt > 0) && decide (tC.amount > 0)) = true
    · rw [ite_eq_left hct, ite_eq_left (by rw [hcont]; exact hct)]
      have hnextOpt : findNextLifRemDt v (scaleToken lam tC).measureId (scaleToken lam tC).remDt (scaleToken lam tC :: tsC.map (scaleToken lam)) =
                      findNextLifRemDt v tC.measureId tC.remDt (tC :: tsC) := by
        change findNextLifRemDt v tC.measureId tC.remDt ((tC :: tsC).map (scaleToken lam)) = _
        exact findNextLifRemDt_scale lam v tC.measureId tC.remDt (tC :: tsC)
      let nextRemOpt := findNextLifRemDt v tC.measureId tC.remDt (tC :: tsC)
      let rNext := nextRemOpt.getD 0
      let winDt := clampNonneg (tC.remDt - rNext)
      let winAmt := if nextRemOpt.isSome then tC.amount * (winDt / tC.effSpan) else tC.amount
      let effWinDecay := fmin winDt (clampNonneg (tickDt - vrPre1.run.nodeDecayedDt v))
      let aWin := if decide (effWinDecay > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effWinDecay).1 0 1 else 1
      let bWin := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma winDt).2 0 1 else 1
      let winDt2 := clampNonneg ((scaleToken lam tC).remDt - rNext)
      let effWinDecay2 := fmin winDt2 (clampNonneg (tickDt - (scaleVerifiedRun cg lam hlam vrPre1).run.nodeDecayedDt v))
      let aWin2 := if decide (effWinDecay2 > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effWinDecay2).1 0 1 else 1
      let bWin2 := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma winDt2).2 0 1 else 1
      let winAmt2 := if nextRemOpt.isSome then (scaleToken lam tC).amount * (winDt2 / (scaleToken lam tC).effSpan) else (scaleToken lam tC).amount
      have haWin_eq : aWin2 = aWin := rfl
      have hbWin_eq : bWin2 = bWin := rfl
      have hwinAmt : winAmt2 = lam * winAmt := by
        change (if nextRemOpt.isSome then (lam * tC.amount) * (winDt / tC.effSpan) else lam * tC.amount) = _
        dsimp only [winAmt]; split
        · exact Rat.mul_assoc ..
        · rfl
      have haEnd : aWin * ((scaleVerifiedRun cg lam hlam vrPre1).run.nodeAcc v) + bWin * (lam * winAmt) =
                   lam * (aWin * vrPre1.run.nodeAcc v + bWin * winAmt) := by
        change aWin * (lam * vrPre1.run.nodeAcc v) + bWin * (lam * winAmt) = _
        rw [rat_mul_comm_left aWin, rat_mul_comm_left bWin, ← Rat.mul_add]
      simp only [hnextOpt]
      have hcross : (aWin2 * (scaleVerifiedRun cg lam hlam vrPre1).run.nodeAcc v + bWin2 * winAmt2 ≥ lam * theta) ↔
                    (aWin * vrPre1.run.nodeAcc v + bWin * winAmt ≥ theta) := by
        rw [haWin_eq, hbWin_eq, hwinAmt, haEnd, rat_mul_ge_mul_iff_left hlam]
      by_cases hcr : aWin * vrPre1.run.nodeAcc v + bWin * winAmt ≥ theta
      · rw [ite_eq_left hcr, ite_eq_left (hcross.mpr hcr)]
        have hbis : bisectLifCrossing cfg.decayModel effWinDecay2 (lam * theta) gamma
            ((scaleVerifiedRun cg lam hlam vrPre1).run.nodeAcc v) winAmt2 winDt2 =
            bisectLifCrossing cfg.decayModel effWinDecay theta gamma (vrPre1.run.nodeAcc v) winAmt winDt := by
          rw [hwinAmt]
          exact bisectLifCrossing_scale cfg.decayModel effWinDecay theta gamma (vrPre1.run.nodeAcc v) winAmt winDt lam hlam
        suffices htau : ∀ (tau1 tau2 : Rat), tau2 = tau1 →
            (let remAfter := clampNonneg ((scaleToken lam tC).remDt - tau2)
             let amt1 := (scaleToken lam tC).amount * (tau2 / (scaleToken lam tC).effSpan)
             let vrSp := vrSplitHeadToken (scaleVerifiedRun cg lam hlam vrPre1) amt1 tau2 remAfter ⟨scaleToken lam tC, tsC.map (scaleToken lam), hpre2⟩
             let vrDec := vrDecaySingleLifNode adp2 cfg vrSp v (lam * theta) gamma tau2 tickDt
             have hdec : vrDec.run.pendingTokens =
                 splitHeadTokenFirst (scaleToken lam tC) amt1 tau2 :: splitHeadTokenTail (scaleToken lam tC) (tsC.map (scaleToken lam)) amt1 remAfter :=
               (vrDecaySingleLifNode_pendingTokens adp2 cfg vrSp v (lam * theta) gamma tau2 tickDt).trans
                 (vrSplitHeadToken_pendingTokens (scaleVerifiedRun cg lam hlam vrPre1) amt1 tau2 remAfter (scaleToken lam tC) (tsC.map (scaleToken lam)) hpre2)
             let vrAcc := vrAccumulateHeadToNode adp2 cfg.decayModel vrDec gamma ⟨_, _, hdec, hmC2⟩
             let fireRes := vrFireWhileReady adp2 v (lam * theta) remAfter vrAcc fuel'
             (fireRes.1, min fireRes.2 fuel')) =
            (let remAfter := clampNonneg (tC.remDt - tau1)
             let amt1 := tC.amount * (tau1 / tC.effSpan)
             let vrSp := vrSplitHeadToken vrPre1 amt1 tau1 remAfter ⟨tC, tsC, hpre1⟩
             let vrDec := vrDecaySingleLifNode adp1 cfg vrSp v theta gamma tau1 tickDt
             have hdec : vrDec.run.pendingTokens =
                 splitHeadTokenFirst tC amt1 tau1 :: splitHeadTokenTail tC tsC amt1 remAfter :=
               (vrDecaySingleLifNode_pendingTokens adp1 cfg vrSp v theta gamma tau1 tickDt).trans
                 (vrSplitHeadToken_pendingTokens vrPre1 amt1 tau1 remAfter tC tsC hpre1)
             let vrAcc := vrAccumulateHeadToNode adp1 cfg.decayModel vrDec gamma ⟨_, _, hdec, hmC1⟩
             let fireRes := vrFireWhileReady adp1 v theta remAfter vrAcc fuel'
             (scaleVerifiedRun cg lam hlam fireRes.1, min fireRes.2 fuel')) by
          exact htau _ _ hbis
        intro tau1 tau2 hteq; subst hteq
        have hamt : (scaleToken lam tC).amount * (tau2 / (scaleToken lam tC).effSpan) =
                    lam * (tC.amount * (tau2 / tC.effSpan)) := by
          change (lam * tC.amount) * _ = _; exact Rat.mul_assoc ..
        dsimp only
        rw [hamt]
        exact hFire _ _ _ (hAcc _ _ _ _ (hDec _ _ _ (hSp _ _ _ _ _ _ _ rfl)))
      · rw [ite_eq_right hcr, ite_eq_right (mt hcross.mp hcr)]
        suffices hwa_body : ∀ (isS : Bool) (w1 w2 : Rat), w2 = lam * w1 →
            (if isS = true then
               let vrSp := vrSplitHeadToken (scaleVerifiedRun cg lam hlam vrPre1) w2 winDt2 rNext ⟨scaleToken lam tC, tsC.map (scaleToken lam), hpre2⟩
               let vrDec := vrDecaySingleLifNode adp2 cfg vrSp v (lam * theta) gamma winDt2 tickDt
               have hdec : vrDec.run.pendingTokens =
                   splitHeadTokenFirst (scaleToken lam tC) w2 winDt2 :: splitHeadTokenTail (scaleToken lam tC) (tsC.map (scaleToken lam)) w2 rNext :=
                 (vrDecaySingleLifNode_pendingTokens adp2 cfg vrSp v (lam * theta) gamma winDt2 tickDt).trans
                   (vrSplitHeadToken_pendingTokens (scaleVerifiedRun cg lam hlam vrPre1) w2 winDt2 rNext (scaleToken lam tC) (tsC.map (scaleToken lam)) hpre2)
               let vrAcc := vrAccumulateLifWindow adp2 cfg.decayModel (scaleToken lam tC) vrDec gamma ⟨_, _, hdec, hmC2⟩
               let fireRes := vrFireWhileReady adp2 v (lam * theta) rNext vrAcc fuel'
               (fireRes.1, min fireRes.2 fuel')
             else
               let vrDec := vrDecaySingleLifNode adp2 cfg (scaleVerifiedRun cg lam hlam vrPre1) v (lam * theta) gamma (scaleToken lam tC).remDt tickDt
               have hdec : vrDec.run.pendingTokens = scaleToken lam tC :: tsC.map (scaleToken lam) :=
                 (vrDecaySingleLifNode_pendingTokens adp2 cfg (scaleVerifiedRun cg lam hlam vrPre1) v (lam * theta) gamma (scaleToken lam tC).remDt tickDt).trans hpre2
               let vrAcc := vrAccumulateLifWindow adp2 cfg.decayModel (scaleToken lam tC) vrDec gamma ⟨scaleToken lam tC, tsC.map (scaleToken lam), hdec, hmC2⟩
               let fireRes := vrFireWhileReady adp2 v (lam * theta) (clampNonneg ((scaleToken lam tC).remDt - (scaleToken lam tC).effSpan)) vrAcc fuel'
               (fireRes.1, min fireRes.2 fuel')) =
            (let r :=
              (if isS = true then
                 let vrSp := vrSplitHeadToken vrPre1 w1 winDt rNext ⟨tC, tsC, hpre1⟩
                 let vrDec := vrDecaySingleLifNode adp1 cfg vrSp v theta gamma winDt tickDt
                 have hdec : vrDec.run.pendingTokens =
                     splitHeadTokenFirst tC w1 winDt :: splitHeadTokenTail tC tsC w1 rNext :=
                   (vrDecaySingleLifNode_pendingTokens adp1 cfg vrSp v theta gamma winDt tickDt).trans
                     (vrSplitHeadToken_pendingTokens vrPre1 w1 winDt rNext tC tsC hpre1)
                 let vrAcc := vrAccumulateLifWindow adp1 cfg.decayModel tC vrDec gamma ⟨_, _, hdec, hmC1⟩
                 let fireRes := vrFireWhileReady adp1 v theta rNext vrAcc fuel'
                 (fireRes.1, min fireRes.2 fuel')
               else
                 let vrDec := vrDecaySingleLifNode adp1 cfg vrPre1 v theta gamma tC.remDt tickDt
                 have hdec : vrDec.run.pendingTokens = tC :: tsC :=
                   (vrDecaySingleLifNode_pendingTokens adp1 cfg vrPre1 v theta gamma tC.remDt tickDt).trans hpre1
                 let vrAcc := vrAccumulateLifWindow adp1 cfg.decayModel tC vrDec gamma ⟨tC, tsC, hdec, hmC1⟩
                 let fireRes := vrFireWhileReady adp1 v theta (clampNonneg (tC.remDt - tC.effSpan)) vrAcc fuel'
                 (fireRes.1, min fireRes.2 fuel'))
             (scaleVerifiedRun cg lam hlam r.1, r.2)) by
          exact hwa_body nextRemOpt.isSome winAmt winAmt2 hwinAmt
        intro isS w1 w2 hw; subst hw
        cases isS with
        | true =>
          dsimp only [↓reduceIte]
          exact hFire _ _ _ (hWin _ _ _ _ (hDec _ _ _ (hSp _ _ _ _ _ _ _ rfl)))
        | false =>
          dsimp only [Bool.false_eq_true, ↓reduceIte]
          exact hFire _ _ _ (hWin _ _ _ _ (hDec _ _ _ rfl))
    · rw [ite_eq_right hct, ite_eq_right (by rw [hcont]; exact hct)]
      exact hFire _ _ _ (hAcc _ _ _ _ rfl)

private theorem vrResolvePendingStep_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (tickDt : Rat) (fuel' : Nat) (defOpt : Option (List Nat)) (vr : VerifiedRun cg W Locus) :
    vrResolvePendingStep clex adp2 cfg (scaleVerifiedRun cg lam hlam vr) tickDt fuel' defOpt =
    (vrResolvePendingStep clex adp1 cfg vr tickDt fuel' defOpt).map
      (scaleVerifiedRun cg lam hlam) (fun p => (scaleVerifiedRun cg lam hlam p.1, p.2)) := by
  unfold vrResolvePendingStep
  suffices hbody : ∀ (vrP1 : VerifiedRun cg W Locus) (vrP2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
      vrP2 = scaleVerifiedRun cg lam hlam vrP1 →
      (match h : vrP2.run.pendingTokens with
       | [] => Sum.inl vrP2
       | t :: ts =>
         if isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt vrP2.run t then Sum.inl vrP2
         else
           let v := t.targetNode
           let nd := (scaleCoreGraph lam cg).nodes v
           if hne : t.measureId ≠ nd.measure then
             match clex.routes t.measureId nd.measure with
             | some route => Sum.inr (vrConvertHeadAlong adp2 vrP2 route.edges (fmin t.remDt tickDt), fuel')
             | none => Sum.inr (vrDropHeadUnhandled adp2 vrP2 t ts h (t.terminalDt (fmin t.remDt tickDt)) none, fuel')
           else
             have hmeq : t.measureId = ((scaleCoreGraph lam cg).nodes v).measure := Classical.byContradiction hne
             let qEps := clampNonneg cfg.quantumEpsilon
             match (scaleCoreGraph lam cg).nodes v with
             | .router _ => Sum.inr (vrRouteHeadInternal adp2 vrP2 (fmin t.remDt tickDt) qEps ⟨t, ts, h⟩, fuel')
             | .lif _ theta gamma =>
               let vrC := vrCoalesceWithHead (scaleCoreGraph lam cg) vrP2 t ts h
               let tC := (coalesceHeadTokens (scaleCoreGraph lam cg) t ts).1
               let tsC := (coalesceHeadTokens (scaleCoreGraph lam cg) t ts).2
               have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens (scaleCoreGraph lam cg) vrP2 t ts h
               have hmeta := coalesceHeadTokens_meta (scaleCoreGraph lam cg) t ts
               have hmC : tC.measureId = ((scaleCoreGraph lam cg).nodes tC.targetNode).measure := by rw [hmeta.1, hmeta.2]; exact hmeq
               match cfg.stepMode with
               | .fixed =>
                 let vr1 := vrAccumulateHeadToNode adp2 cfg.decayModel vrC gamma ⟨tC, tsC, hC, hmC⟩
                 let fireRes := vrFireWhileReady adp2 v theta tC.remDt vr1 fuel'
                 Sum.inr (fireRes.1, min fireRes.2 fuel')
               | .exactSubstep =>
                 Sum.inr (vrResolveLifExactStep adp2 cfg vrC v theta gamma tickDt tC tsC hC hmC fuel')
             | .worldOut _ conceptId params topoB =>
               let vrC := vrCoalesceWithHead (scaleCoreGraph lam cg) vrP2 t ts h
               let tC := (coalesceHeadTokens (scaleCoreGraph lam cg) t ts).1
               let tsC := (coalesceHeadTokens (scaleCoreGraph lam cg) t ts).2
               have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens (scaleCoreGraph lam cg) vrP2 t ts h
               if tC.blockedAt v then Sum.inr (vrDropBlockedOutHead adp2 vrC tC tsC hC tickDt, fuel')
               else if decide (tC.zeroHops ≥ nCV) && decide (qEps > 0) && decide (tC.amount < qEps * tC.refScale) then
                 let pKey := if tC.isContinuous then some (.routerSpill v.val tC.streamKey) else none
                 Sum.inr (vrDropHeadUnhandled adp2 vrC tC tsC hC (tC.terminalDt (fmin tC.remDt tickDt)) pKey, fuel')
               else
                 Sum.inr (vrFeedHeadToOutCh adp2 vrC ⟨tC, tsC, hC⟩ conceptId params topoB tickDt, fuel')
             : Sum (VerifiedRun (scaleCoreGraph lam cg) W Locus) (VerifiedRun (scaleCoreGraph lam cg) W Locus × Nat)) =
      Sum.map (scaleVerifiedRun cg lam hlam) (fun p => (scaleVerifiedRun cg lam hlam p.1, p.2))
      (match h : vrP1.run.pendingTokens with
       | [] => Sum.inl vrP1
       | t :: ts =>
         if isCascadeTokenDeferred cg cfg defOpt vrP1.run t then Sum.inl vrP1
         else
           let v := t.targetNode
           let nd := cg.nodes v
           if hne : t.measureId ≠ nd.measure then
             match clex.routes t.measureId nd.measure with
             | some route => Sum.inr (vrConvertHeadAlong adp1 vrP1 route.edges (fmin t.remDt tickDt), fuel')
             | none => Sum.inr (vrDropHeadUnhandled adp1 vrP1 t ts h (t.terminalDt (fmin t.remDt tickDt)) none, fuel')
           else
             have hmeq : t.measureId = (cg.nodes v).measure := Classical.byContradiction hne
             let qEps := clampNonneg cfg.quantumEpsilon
             match cg.nodes v with
             | .router _ => Sum.inr (vrRouteHeadInternal adp1 vrP1 (fmin t.remDt tickDt) qEps ⟨t, ts, h⟩, fuel')
             | .lif _ theta gamma =>
               let vrC := vrCoalesceWithHead cg vrP1 t ts h
               let tC := (coalesceHeadTokens cg t ts).1
               let tsC := (coalesceHeadTokens cg t ts).2
               have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens cg vrP1 t ts h
               have hmeta := coalesceHeadTokens_meta cg t ts
               have hmC : tC.measureId = (cg.nodes tC.targetNode).measure := by rw [hmeta.1, hmeta.2]; exact hmeq
               match cfg.stepMode with
               | .fixed =>
                 let vr1 := vrAccumulateHeadToNode adp1 cfg.decayModel vrC gamma ⟨tC, tsC, hC, hmC⟩
                 let fireRes := vrFireWhileReady adp1 v theta tC.remDt vr1 fuel'
                 Sum.inr (fireRes.1, min fireRes.2 fuel')
               | .exactSubstep =>
                 Sum.inr (vrResolveLifExactStep adp1 cfg vrC v theta gamma tickDt tC tsC hC hmC fuel')
             | .worldOut _ conceptId params topoB =>
               let vrC := vrCoalesceWithHead cg vrP1 t ts h
               let tC := (coalesceHeadTokens cg t ts).1
               let tsC := (coalesceHeadTokens cg t ts).2
               have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens cg vrP1 t ts h
               if tC.blockedAt v then Sum.inr (vrDropBlockedOutHead adp1 vrC tC tsC hC tickDt, fuel')
               else if decide (tC.zeroHops ≥ nCV) && decide (qEps > 0) && decide (tC.amount < qEps * tC.refScale) then
                 let pKey := if tC.isContinuous then some (.routerSpill v.val tC.streamKey) else none
                 Sum.inr (vrDropHeadUnhandled adp1 vrC tC tsC hC (tC.terminalDt (fmin tC.remDt tickDt)) pKey, fuel')
               else
                 Sum.inr (vrFeedHeadToOutCh adp1 vrC ⟨tC, tsC, hC⟩ conceptId params topoB tickDt, fuel')) by
    exact hbody _ _ (vrPromoteCascadeReady_scale lam hlam cfg defOpt tickDt vr)
  intro vrP1 vrP2 hp; subst hp
  rcases vrP1 with ⟨w, r, inv⟩; cases r
  rename_i ctx rid st io il stg nid na nl ndd nca nzr ib ic oc uc pt led
  cases pt with
  | nil => rfl
  | cons t ts =>
    let vr0 : VerifiedRun cg W Locus :=
      ⟨w, ⟨ctx, rid, st, io, il, stg, nid, na, nl, ndd, nca, nzr, ib, ic, oc, uc, t :: ts, led⟩, inv⟩
    have hdef : isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt (scaleVerifiedRun cg lam hlam vr0).run (scaleToken lam t) =
                isCascadeTokenDeferred cg cfg defOpt vr0.run t :=
      isCascadeTokenDeferred_scale lam hlam cg cfg defOpt vr0.run t
    change (if isCascadeTokenDeferred (scaleCoreGraph lam cg) cfg defOpt (scaleVerifiedRun cg lam hlam vr0).run (scaleToken lam t) = true then Sum.inl (scaleVerifiedRun cg lam hlam vr0) else _) =
           Sum.map (scaleVerifiedRun cg lam hlam) (fun (p : VerifiedRun cg W Locus × Nat) => (scaleVerifiedRun cg lam hlam p.1, p.2))
             (if isCascadeTokenDeferred cg cfg defOpt vr0.run t = true then Sum.inl vr0 else _)
    by_cases hd : isCascadeTokenDeferred cg cfg defOpt vr0.run t = true
    · rw [ite_eq_left hd, ite_eq_left (by rw [hdef]; exact hd)]; rfl
    · rw [ite_eq_right hd, ite_eq_right (by rw [hdef]; exact hd)]
      have hmeas : ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure = (cg.nodes t.targetNode).measure :=
        scaleCoreNode_measure lam (cg.nodes t.targetNode)
      by_cases hne : t.measureId ≠ (cg.nodes t.targetNode).measure
      · have hne2 : (scaleToken lam t).measureId ≠ ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure := by
          change t.measureId ≠ _; rw [hmeas]; exact hne
        rw [dite_eq_left hne, dite_eq_left hne2]
        rw [hmeas, show (scaleToken lam t).measureId = t.measureId from rfl]
        cases clex.routes t.measureId (cg.nodes t.targetNode).measure with
        | some route =>
          simp only [Sum.map_inr, scaleToken, vrConvertHeadAlong_scale adp1 adp2 lam hlam hdim]
        | none =>
          simp only [Sum.map_inr]
          exact congrArg (fun x => Sum.inr (x, fuel')) (vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vr0 t ts rfl rfl (t.terminalDt (fmin t.remDt tickDt)) none)
      · have hne2 : ¬ ((scaleToken lam t).measureId ≠ ((scaleCoreGraph lam cg).nodes (scaleToken lam t).targetNode).measure) := by
          change ¬ (t.measureId ≠ _); rw [hmeas]; exact hne
        rw [dite_eq_right hne, dite_eq_right hne2]
        suffices hnode : ∀ (nd : CoreNode nM nC)
            (hndEq : cg.nodes t.targetNode = nd)
            (hmeq1 : t.measureId = nd.measure)
            (hmeq2 : (scaleToken lam t).measureId = (scaleCoreNode lam nd).measure),
            (let qEps := clampNonneg cfg.quantumEpsilon
             match scaleCoreNode lam nd with
             | .router _ => Sum.inr (vrRouteHeadInternal adp2 (scaleVerifiedRun cg lam hlam vr0) (fmin (scaleToken lam t).remDt tickDt) qEps ⟨scaleToken lam t, ts.map (scaleToken lam), rfl⟩, fuel')
             | .lif _ theta gamma =>
               let vrC := vrCoalesceWithHead (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr0) (scaleToken lam t) (ts.map (scaleToken lam)) rfl
               let tC := (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1
               let tsC := (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).2
               have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr0) (scaleToken lam t) (ts.map (scaleToken lam)) rfl
               have hmeta := coalesceHeadTokens_meta (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))
               have hmC : tC.measureId = ((scaleCoreGraph lam cg).nodes tC.targetNode).measure := by rw [hmeta.1, hmeta.2]; change (scaleToken lam t).measureId = (scaleCoreNode lam (cg.nodes t.targetNode)).measure; rw [hndEq]; exact hmeq2
               match cfg.stepMode with
               | .fixed =>
                 let vr1 := vrAccumulateHeadToNode adp2 cfg.decayModel vrC gamma ⟨tC, tsC, hC, hmC⟩
                 let fireRes := vrFireWhileReady adp2 (scaleToken lam t).targetNode theta tC.remDt vr1 fuel'
                 Sum.inr (fireRes.1, min fireRes.2 fuel')
               | .exactSubstep =>
                 Sum.inr (vrResolveLifExactStep adp2 cfg vrC (scaleToken lam t).targetNode theta gamma tickDt tC tsC hC hmC fuel')
             | .worldOut _ conceptId params topoB =>
               let vrC := vrCoalesceWithHead (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr0) (scaleToken lam t) (ts.map (scaleToken lam)) rfl
               let tC := (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).1
               let tsC := (coalesceHeadTokens (scaleCoreGraph lam cg) (scaleToken lam t) (ts.map (scaleToken lam))).2
               have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr0) (scaleToken lam t) (ts.map (scaleToken lam)) rfl
               if tC.blockedAt (scaleToken lam t).targetNode then Sum.inr (vrDropBlockedOutHead adp2 vrC tC tsC hC tickDt, fuel')
               else if decide (tC.zeroHops ≥ nCV) && decide (qEps > 0) && decide (tC.amount < qEps * tC.refScale) then
                 let pKey := if tC.isContinuous then some (.routerSpill (scaleToken lam t).targetNode.val tC.streamKey) else none
                 Sum.inr (vrDropHeadUnhandled adp2 vrC tC tsC hC (tC.terminalDt (fmin tC.remDt tickDt)) pKey, fuel')
               else
                 Sum.inr (vrFeedHeadToOutCh adp2 vrC ⟨tC, tsC, hC⟩ conceptId params topoB tickDt, fuel')
             : Sum (VerifiedRun (scaleCoreGraph lam cg) W Locus) (VerifiedRun (scaleCoreGraph lam cg) W Locus × Nat)) =
            Sum.map (scaleVerifiedRun cg lam hlam) (fun (p : VerifiedRun cg W Locus × Nat) => (scaleVerifiedRun cg lam hlam p.1, p.2))
            (let qEps := clampNonneg cfg.quantumEpsilon
             match nd with
             | .router _ => Sum.inr (vrRouteHeadInternal adp1 vr0 (fmin t.remDt tickDt) qEps ⟨t, ts, rfl⟩, fuel')
             | .lif _ theta gamma =>
               let vrC := vrCoalesceWithHead cg vr0 t ts rfl
               let tC := (coalesceHeadTokens cg t ts).1
               let tsC := (coalesceHeadTokens cg t ts).2
               have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens cg vr0 t ts rfl
               have hmeta := coalesceHeadTokens_meta cg t ts
               have hmC : tC.measureId = (cg.nodes tC.targetNode).measure := by rw [hmeta.1, hmeta.2, hndEq]; exact hmeq1
               match cfg.stepMode with
               | .fixed =>
                 let vr1 := vrAccumulateHeadToNode adp1 cfg.decayModel vrC gamma ⟨tC, tsC, hC, hmC⟩
                 let fireRes := vrFireWhileReady adp1 t.targetNode theta tC.remDt vr1 fuel'
                 Sum.inr (fireRes.1, min fireRes.2 fuel')
               | .exactSubstep =>
                 Sum.inr (vrResolveLifExactStep adp1 cfg vrC t.targetNode theta gamma tickDt tC tsC hC hmC fuel')
             | .worldOut _ conceptId params topoB =>
               let vrC := vrCoalesceWithHead cg vr0 t ts rfl
               let tC := (coalesceHeadTokens cg t ts).1
               let tsC := (coalesceHeadTokens cg t ts).2
               have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens cg vr0 t ts rfl
               if tC.blockedAt t.targetNode then Sum.inr (vrDropBlockedOutHead adp1 vrC tC tsC hC tickDt, fuel')
               else if decide (tC.zeroHops ≥ nCV) && decide (qEps > 0) && decide (tC.amount < qEps * tC.refScale) then
                 let pKey := if tC.isContinuous then some (.routerSpill t.targetNode.val tC.streamKey) else none
                 Sum.inr (vrDropHeadUnhandled adp1 vrC tC tsC hC (tC.terminalDt (fmin tC.remDt tickDt)) pKey, fuel')
               else
                 Sum.inr (vrFeedHeadToOutCh adp1 vrC ⟨tC, tsC, hC⟩ conceptId params topoB tickDt, fuel')) by
          exact hnode (cg.nodes t.targetNode) rfl (Classical.byContradiction hne) (Classical.byContradiction hne2)
        intro nd hndEq hmeq1 hmeq2
        cases nd with
        | router m0 =>
          simp only [scaleCoreNode, Sum.map_inr]
          exact congrArg (fun x => Sum.inr (x, fuel')) (vrRouteHeadInternal_scale adp1 adp2 lam hlam hdim vr0 (fmin t.remDt tickDt) (clampNonneg cfg.quantumEpsilon) ⟨t, ts, rfl⟩ ⟨scaleToken lam t, ts.map (scaleToken lam), rfl⟩)
        | lif m0 theta gamma =>
          simp only [scaleCoreNode]
          have hco := vrCoalesceWithHead_scale lam hlam vr0 t ts rfl rfl
          have hct := coalesceHeadTokens_scale (cg := cg) lam hlam t ts
          suffices hlif : ∀ (vrC1 : VerifiedRun cg W Locus) (vrC2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
              (t1 : Token nM nCV Locus) (ts1 : List (Token nM nCV Locus))
              (t2 : Token nM nCV Locus) (ts2 : List (Token nM nCV Locus))
              (hC1 : vrC1.run.pendingTokens = t1 :: ts1) (hC2 : vrC2.run.pendingTokens = t2 :: ts2)
              (hmC1 : t1.measureId = (cg.nodes t1.targetNode).measure)
              (hmC2 : t2.measureId = ((scaleCoreGraph lam cg).nodes t2.targetNode).measure),
              vrC2 = scaleVerifiedRun cg lam hlam vrC1 → t2 = scaleToken lam t1 → ts2 = ts1.map (scaleToken lam) →
              (match cfg.stepMode with
               | .fixed =>
                 let vr1 := vrAccumulateHeadToNode adp2 cfg.decayModel vrC2 gamma ⟨t2, ts2, hC2, hmC2⟩
                 let fireRes := vrFireWhileReady adp2 t.targetNode (lam * theta) t2.remDt vr1 fuel'
                 Sum.inr (fireRes.1, min fireRes.2 fuel')
               | .exactSubstep =>
                 Sum.inr (vrResolveLifExactStep adp2 cfg vrC2 t.targetNode (lam * theta) gamma tickDt t2 ts2 hC2 hmC2 fuel')) =
              Sum.map (scaleVerifiedRun cg lam hlam) (fun p => (scaleVerifiedRun cg lam hlam p.1, p.2))
              (match cfg.stepMode with
               | .fixed =>
                 let vr1 := vrAccumulateHeadToNode adp1 cfg.decayModel vrC1 gamma ⟨t1, ts1, hC1, hmC1⟩
                 let fireRes := vrFireWhileReady adp1 t.targetNode theta t1.remDt vr1 fuel'
                 Sum.inr (fireRes.1, min fireRes.2 fuel')
               | .exactSubstep =>
                 Sum.inr (vrResolveLifExactStep adp1 cfg vrC1 t.targetNode theta gamma tickDt t1 ts1 hC1 hmC1 fuel')) by
            exact hlif _ _ _ _ _ _ _ _ _ _ hco (congrArg Prod.fst hct) (congrArg Prod.snd hct)
          intro vrC1 vrC2 t1 ts1 t2 ts2 hC1 hC2 hmC1 hmC2 hCeq ht2 hts2
          subst hCeq ht2 hts2
          cases cfg.stepMode with
          | fixed =>
            simp only [Sum.map_inr, scaleToken, vrAccumulateHeadToNode_scale adp1 adp2 cfg.decayModel lam hlam hdim vrC1 gamma ⟨t1, ts1, hC1, hmC1⟩ ⟨scaleToken lam t1, ts1.map (scaleToken lam), hC2, hmC2⟩,
                       vrFireWhileReady_scale adp1 adp2 lam hlam hdim]
          | exactSubstep =>
            simp only [Sum.map_inr]
            exact congrArg Sum.inr (vrResolveLifExactStep_scale adp1 adp2 cfg lam hlam hdim vrC1 t.targetNode theta gamma tickDt t1 ts1 hC1 hC2 hmC1 hmC2 fuel')
        | worldOut m0 conceptId params topoB =>
          simp only [scaleCoreNode]
          have hco := vrCoalesceWithHead_scale lam hlam vr0 t ts rfl rfl
          have hct := coalesceHeadTokens_scale (cg := cg) lam hlam t ts
          suffices hout : ∀ (vrC1 : VerifiedRun cg W Locus) (vrC2 : VerifiedRun (scaleCoreGraph lam cg) W Locus)
              (t1 : Token nM nCV Locus) (ts1 : List (Token nM nCV Locus))
              (t2 : Token nM nCV Locus) (ts2 : List (Token nM nCV Locus))
              (hC1 : vrC1.run.pendingTokens = t1 :: ts1) (hC2 : vrC2.run.pendingTokens = t2 :: ts2),
              vrC2 = scaleVerifiedRun cg lam hlam vrC1 → t2 = scaleToken lam t1 → ts2 = ts1.map (scaleToken lam) →
              (if t2.blockedAt t.targetNode then Sum.inr (vrDropBlockedOutHead adp2 vrC2 t2 ts2 hC2 tickDt, fuel')
               else if decide (t2.zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) && decide (t2.amount < clampNonneg cfg.quantumEpsilon * t2.refScale) then
                 let pKey := if t2.isContinuous then some (.routerSpill t.targetNode.val t2.streamKey) else none
                 Sum.inr (vrDropHeadUnhandled adp2 vrC2 t2 ts2 hC2 (t2.terminalDt (fmin t2.remDt tickDt)) pKey, fuel')
               else
                 Sum.inr (vrFeedHeadToOutCh adp2 vrC2 ⟨t2, ts2, hC2⟩ conceptId params (topoB.scale lam) tickDt, fuel')) =
              Sum.map (scaleVerifiedRun cg lam hlam) (fun p => (scaleVerifiedRun cg lam hlam p.1, p.2))
              (if t1.blockedAt t.targetNode then Sum.inr (vrDropBlockedOutHead adp1 vrC1 t1 ts1 hC1 tickDt, fuel')
               else if decide (t1.zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) && decide (t1.amount < clampNonneg cfg.quantumEpsilon * t1.refScale) then
                 let pKey := if t1.isContinuous then some (.routerSpill t.targetNode.val t1.streamKey) else none
                 Sum.inr (vrDropHeadUnhandled adp1 vrC1 t1 ts1 hC1 (t1.terminalDt (fmin t1.remDt tickDt)) pKey, fuel')
               else
                 Sum.inr (vrFeedHeadToOutCh adp1 vrC1 ⟨t1, ts1, hC1⟩ conceptId params topoB tickDt, fuel')) by
            exact hout _ _ _ _ _ _ _ _ hco (congrArg Prod.fst hct) (congrArg Prod.snd hct)
          intro vrC1 vrC2 t1 ts1 t2 ts2 hC1 hC2 hCeq ht2 hts2
          subst hCeq ht2 hts2
          have hblk : (scaleToken lam t1).blockedAt t.targetNode = t1.blockedAt t.targetNode := rfl
          by_cases hbl : t1.blockedAt t.targetNode = true
          · rw [ite_eq_left hbl, ite_eq_left (by rw [hblk]; exact hbl)]
            unfold vrDropBlockedOutHead
            simp only [Sum.map_inr]
            exact congrArg (fun x => Sum.inr (x, fuel')) (vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vrC1 t1 ts1 hC1 hC2 (t1.terminalDt (clampNonneg (fmin t1.remDt tickDt))) (if t1.isContinuous then some (.restSpill t1.targetNode.val t1.streamKey) else none))
          · rw [ite_eq_right hbl, ite_eq_right (by rw [hblk]; exact hbl)]
            have htiny :
                (decide ((scaleToken lam t1).zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) &&
                 decide ((scaleToken lam t1).amount < clampNonneg cfg.quantumEpsilon * (scaleToken lam t1).refScale)) =
                (decide (t1.zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) &&
                 decide (t1.amount < clampNonneg cfg.quantumEpsilon * t1.refScale)) := by
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              simp only [scaleToken, rat_mul_comm_left, rat_mul_lt_mul_iff_left hlam]
            by_cases htn : (decide (t1.zeroHops ≥ nCV) && decide (clampNonneg cfg.quantumEpsilon > 0) &&
                            decide (t1.amount < clampNonneg cfg.quantumEpsilon * t1.refScale)) = true
            · rw [ite_eq_left htn, ite_eq_left (by rw [htiny]; exact htn)]
              simp only [Sum.map_inr]
              exact congrArg (fun x => Sum.inr (x, fuel')) (vrDropHeadUnhandled_scale adp1 adp2 lam hlam hdim vrC1 t1 ts1 hC1 hC2 (t1.terminalDt (fmin t1.remDt tickDt)) (if t1.isContinuous then some (.routerSpill t.targetNode.val t1.streamKey) else none))
            · rw [ite_eq_right htn, ite_eq_right (by rw [htiny]; exact htn)]
              simp only [Sum.map_inr]
              rw [vrFeedHeadToOutCh_scale adp1 adp2 lam hlam hdim vrC1 ⟨t1, ts1, hC1⟩ ⟨scaleToken lam t1, ts1.map (scaleToken lam), hC2⟩ conceptId params topoB tickDt]

private theorem vrResolveCascadeStep_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam)
    (tickDt : Rat) (fuel' : Nat) (defOpt : Option (List Nat)) (vr : VerifiedRun cg W Locus) :
    vrResolveCascadeStep clex adp2 cfg (scaleVerifiedRun cg lam hlam vr) tickDt fuel' defOpt =
    (vrResolveCascadeStep clex adp1 cfg vr tickDt fuel' defOpt).map
      (scaleVerifiedRun cg lam hlam) (fun p => (scaleVerifiedRun cg lam hlam p.1, p.2)) := by
  unfold vrResolveCascadeStep
  have hfind : firstReadyLif (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr).run = firstReadyLif cg vr.run := by
    unfold firstReadyLif; congr 1; funext v; dsimp only [scaleVerifiedRun, scaleCoreGraph, scaleRunState]
    cases cg.nodes v with
    | router _ | worldOut _ _ _ _ => rfl
    | lif _ th _ =>
      simp only [scaleCoreNode]
      exact decide_eq_decide.mpr ⟨fun hh => ⟨(rat_mul_gt_zero_iff hlam).mp hh.1, (rat_mul_ge_mul_iff_left hlam).mp hh.2⟩,
                                  fun hh => ⟨(rat_mul_gt_zero_iff hlam).mpr hh.1, (rat_mul_ge_mul_iff_left hlam).mpr hh.2⟩⟩
  rw [hfind]
  cases firstReadyLif cg vr.run with
  | none => exact vrResolvePendingStep_scale clex adp1 adp2 cfg lam hlam hdim tickDt fuel' defOpt vr
  | some v =>
    have hnd_sc : (scaleCoreGraph lam cg).nodes v = scaleCoreNode lam (cg.nodes v) := rfl
    cases hnd : cg.nodes v with
    | router _ | worldOut _ _ _ _ => simp only [hnd_sc, hnd, scaleCoreNode, Sum.map_inl]
    | lif m0 th gm =>
      simp only [hnd_sc, hnd, scaleCoreNode]
      have hcond : (lam * th > 0 ∧ (scaleVerifiedRun cg lam hlam vr).run.nodeAcc v ≥ lam * th) ↔
                   (th > 0 ∧ vr.run.nodeAcc v ≥ th) := by
        change (lam * th > 0 ∧ lam * vr.run.nodeAcc v ≥ lam * th) ↔ _
        rw [rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]
      by_cases hc : th > 0 ∧ vr.run.nodeAcc v ≥ th
      · rw [dite_eq_left hc, dite_eq_left (hcond.mpr hc)]
        simp only [Sum.map_inr, coreOutEdges_scale]
        have hloc : ((scaleVerifiedRun cg lam hlam vr).run.nodeLocus v).getD (scaleVerifiedRun cg lam hlam vr).run.initLocus =
                    (vr.run.nodeLocus v).getD vr.run.initLocus := rfl
        rw [hloc, vrFireFromNode_scale adp1 adp2 lam hlam hdim vr v th tickDt _ _ ⟨Rat.le_of_lt hc.1, hc.2⟩]
      · rw [dite_eq_right hc, dite_eq_right (mt hcond.mp hc)]; rfl

private theorem vrResolveCascade_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam) (tickDt : Rat)
    (defOpt : Option (List Nat)) (fuel : Nat) (vr : VerifiedRun cg W Locus) :
    vrResolveCascade clex adp2 cfg (scaleVerifiedRun cg lam hlam vr) tickDt fuel defOpt =
    let r := vrResolveCascade clex adp1 cfg vr tickDt fuel defOpt
    (scaleVerifiedRun cg lam hlam r.1, r.2) := by
  induction fuel using Nat.strongRecOn generalizing vr with
  | ind fuel ih =>
    cases fuel with
    | zero => unfold vrResolveCascade; rfl
    | succ fuel' =>
      conv => lhs; unfold vrResolveCascade
      conv => rhs; unfold vrResolveCascade
      rw [vrResolveCascadeStep_scale clex adp1 adp2 cfg lam hlam hdim tickDt fuel' defOpt vr]
      cases vrResolveCascadeStep clex adp1 cfg vr tickDt fuel' defOpt with
      | inl d => rfl
      | inr p => exact ih (min p.2 fuel') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) p.1

private theorem vrEnsureInEntriesOpened_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus) :
    vrEnsureInEntriesOpened adp2 (scaleVerifiedRun cg lam hlam vr) =
    scaleVerifiedRun cg lam hlam (vrEnsureInEntriesOpened adp1 vr) := by
  unfold vrEnsureInEntriesOpened
  by_cases hio : vr.run.inEntriesOpened = true
  · rw [ite_eq_left hio, ite_eq_left (show (scaleVerifiedRun cg lam hlam vr).run.inEntriesOpened = true from hio)]
  · rw [ite_eq_right hio, ite_eq_right (show ¬ ((scaleVerifiedRun cg lam hlam vr).run.inEntriesOpened = true) from hio)]
    rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
    rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
    dsimp only [AdapterScalePair] at hdim
    have hfold := foldl_worldListNat_scale (scaleInEntry lam) (scaleInCh lam)
      (openAutoInStep ⟨o1, s1, c1, m1, d1⟩ vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.initLocus)
      (openAutoInStep ⟨o2, s2, c2, m2, d2⟩ vr.run.contextId vr.run.runId vr.run.sourceTag vr.run.initLocus)
      (fun wA chsA nidA p => by
        dsimp only [openAutoInStep, scaleInEntry]
        have hop := hdim.2.1 wA
          { channel := mkCh vr.run.contextId vr.run.runId nidA, direction := .inp, measureId := p.measure, conceptId := none
          , params := [], topologyBandwidth := p.topoB, locus := vr.run.initLocus, sourceTag := vr.run.sourceTag }
        cases h1 : o1 wA
          { channel := mkCh vr.run.contextId vr.run.runId nidA, direction := .inp, measureId := p.measure, conceptId := none
          , params := [], topologyBandwidth := p.topoB, locus := vr.run.initLocus, sourceTag := vr.run.sourceTag } with
        | mk w1raw rep =>
          simp only [h1] at hop; rw [hop]; dsimp only
          have hdiag : ∀ b0 : Rat,
              (if lam * b0 < 0 then d2 w1raw { code := .bandwidthClamped, channel := some (mkCh vr.run.contextId vr.run.runId nidA), reported := lam * b0, clamped := 0 } else w1raw) =
              (if b0 < 0 then d1 w1raw { code := .bandwidthClamped, channel := some (mkCh vr.run.contextId vr.run.runId nidA), reported := b0, clamped := 0 } else w1raw) := fun b0 => by
            simp only [rat_mul_lt_zero_iff hlam]
            split
            · simpa [Rat.mul_zero] using (hdim.2.2.2.2 w1raw { code := .bandwidthClamped, channel := some (mkCh vr.run.contextId vr.run.runId nidA), reported := b0, clamped := 0 }).1 (Or.inl rfl)
            · rfl
          cases rep.effectiveB with
          | infinite =>
            simp only [bwScale_inf, clampBandwidth, hdim.2.2.2.1, List.map_append, List.map_singleton, scaleInCh, bwScale_inf]; rfl
          | finite b0 =>
            simp only [bwScale_finite, hdiag, clampBandwidth, rat_clampNonneg_mul_left hlam,
                       Bandwidth.finite.injEq, rat_mul_eq_zero_iff hlam, hdim.2.2.2.1,
                       List.map_append, List.map_singleton, scaleInCh, bwScale_finite])
      cg.inEntries vr.world [] vr.run.nextChannelId
    simp only [List.map_nil] at hfold
    apply VerifiedRun.ext <;> simp only [scaleVerifiedRun, scaleRunState, scaleCoreGraph, hfold]

private theorem vrWakeInChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus) :
    vrWakeInChannels adp2 (scaleVerifiedRun cg lam hlam vr) =
    scaleVerifiedRun cg lam hlam (vrWakeInChannels adp1 vr) := by
  unfold vrWakeInChannels
  have hids :
      ((scaleVerifiedRun cg lam hlam vr).run.inChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)) =
      (vr.run.inChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)) :=
    list_filterMap_map_eq (scaleInCh lam) _ _ (fun _ => rfl) vr.run.inChannels
  rw [hids]
  apply scale_foldl_vr lam hlam (wakeInChOne adp1) (wakeInChOne adp2)
  intro cur cid
  rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
  rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
  dsimp only [AdapterScalePair] at hdim
  unfold wakeInChOne
  have hfind :
      ((scaleVerifiedRun cg lam hlam cur).run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))) =
      (cur.run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))).map (scaleInCh lam) :=
    list_find?_map_eq (scaleInCh lam) (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))
      (fun c => decide (c.channelId = cid ∧ (!c.closed) = true)) (fun _ => rfl) cur.run.inChannels
  rw [hfind]
  cases cur.run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true)) with
  | none => rfl
  | some ch =>
    dsimp only [Option.map_some, scaleInCh]
    have hst := hdim.2.2.1 cur.world
      { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId
      , conceptId := none, params := [], dTau := 0, budget := .finite 0, locus := ch.locus, sourceTag := cur.run.sourceTag }
    dsimp only [bwScale_finite] at hst; rw [Rat.mul_zero] at hst
    suffices hstep : ∀ (res1 res2 : W × StepReply Locus),
        res2 = (res1.1, { res1.2 with amount := lam * res1.2.amount }) →
        (let w1 := if res2.2.amount ≠ 0 then d2 res2.1 { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := res2.2.amount, clamped := 0 } else res2.1
         let loc1 := res2.2.newLocus.getD ch.locus
         let w2 := if res2.2.shouldClose then c2 w1 { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag } else w1
         w2) =
        (let w1 := if res1.2.amount ≠ 0 then d1 res1.1 { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := res1.2.amount, clamped := 0 } else res1.1
         let loc1 := res1.2.newLocus.getD ch.locus
         let w2 := if res1.2.shouldClose then c1 w1 { channel := mkCh cur.run.contextId cur.run.runId ch.channelId, direction := .inp, measureId := ch.measureId, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag } else w1
         w2) ∧
        (let loc1 := res2.2.newLocus.getD ch.locus
         let isCl := res2.2.shouldClose
         { (scaleVerifiedRun cg lam hlam cur).run with inChannels := (scaleVerifiedRun cg lam hlam cur).run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }) =
        scaleRunState lam
        (let loc1 := res1.2.newLocus.getD ch.locus
         let isCl := res1.2.shouldClose
         { cur.run with inChannels := cur.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }) by
      have hp := hstep _ _ hst
      apply VerifiedRun.ext
      · exact hp.1
      · exact hp.2
    intro res1 res2 hres; rcases res1 with ⟨w1raw, rep⟩; subst hres
    dsimp only
    constructor
    · have hw1 :
          (if lam * rep.amount ≠ 0 then d2 w1raw { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := lam * rep.amount, clamped := 0 } else w1raw) =
          (if rep.amount ≠ 0 then d1 w1raw { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := rep.amount, clamped := 0 } else w1raw) := by
        simp only [ne_eq, rat_mul_eq_zero_iff hlam]
        split
        · simpa [Rat.mul_zero] using (hdim.2.2.2.2 w1raw { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId ch.channelId), reported := rep.amount, clamped := 0 }).1 (Or.inr (Or.inl rfl))
        · rfl
      rw [hw1, hdim.2.2.2.1]
    · dsimp only [scaleVerifiedRun, scaleRunState]
      congr 1; rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
      dsimp only [Function.comp, scaleInCh]; by_cases hc : c.channelId = cid <;> simp [hc]

private theorem vrStepInChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dTau : Rat) (vr : VerifiedRun cg W Locus) :
    vrStepInChannels adp2 (scaleVerifiedRun cg lam hlam vr) dTau =
    scaleVerifiedRun cg lam hlam (vrStepInChannels adp1 vr dTau) := by
  unfold vrStepInChannels
  have hids :
      ((scaleVerifiedRun cg lam hlam vr).run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none)) =
      (vr.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none)) :=
    list_filterMap_map_eq (scaleInCh lam) _ _ (fun _ => rfl) vr.run.inChannels
  rw [hids]
  apply scale_foldl_vr lam hlam (stepInChOne adp1 (clampNonneg dTau)) (stepInChOne adp2 (clampNonneg dTau))
  intro cur cid
  rcases adp1 with ⟨o1, s1, c1, m1, d1⟩
  rcases adp2 with ⟨o2, s2, c2, m2, d2⟩
  dsimp only [AdapterScalePair] at hdim
  unfold stepInChOne
  have hfind :
      ((scaleVerifiedRun cg lam hlam cur).run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))) =
      (cur.run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))).map (scaleInCh lam) :=
    list_find?_map_eq (scaleInCh lam) (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))
      (fun c => decide (c.channelId = cid ∧ (!c.closed) = true)) (fun _ => rfl) cur.run.inChannels
  rw [hfind]
  cases cur.run.inChannels.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true)) with
  | none => rfl
  | some ch =>
    cases ch with
    | mk chId tn mid effB loc cl wk =>
      dsimp only [Option.map_some, scaleInCh]
      have hcur_eq : ∀ (w1' : W) (loc1 : Locus) (isCl : Bool) (inv1 inv2),
          ({ world := if isCl = true then c2 w1' { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag } else w1'
           , run := { (scaleVerifiedRun cg lam hlam cur).run with inChannels := (scaleVerifiedRun cg lam hlam cur).run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }
           , inv := inv2 } : VerifiedRun (scaleCoreGraph lam cg) W Locus) =
          scaleVerifiedRun cg lam hlam
            { world := if isCl = true then c1 w1' { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag } else w1'
            , run := { cur.run with inChannels := cur.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }
            , inv := inv1 } := by
        intro w1' loc1 isCl inv1 inv2
        apply VerifiedRun.ext
        · dsimp only [scaleVerifiedRun]; rw [hdim.2.2.2.1]
        · simp only [scaleVerifiedRun, scaleRunState]
          congr 1; rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
          dsimp only [Function.comp, scaleInCh]; by_cases hc : c.channelId = cid <;> simp [hc]
      have hstep_res : ∀ (w1' : W) (sup1 : Rat) (loc1 : Locus) (isCl isCont1 isCont2 : Bool) (inv1 inv2),
          isCont2 = isCont1 →
          (let vr2' : VerifiedRun (scaleCoreGraph lam cg) W Locus :=
             { world := if isCl = true then c2 w1' { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag } else w1'
             , run := { (scaleVerifiedRun cg lam hlam cur).run with inChannels := (scaleVerifiedRun cg lam hlam cur).run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }
             , inv := inv2 }
           if hsup : lam * sup1 > 0 then vrInflow vr2' tn mid (lam * sup1) loc1 isCont2 (.inCh chId) (clampNonneg dTau) (Rat.le_of_lt hsup) else vr2') =
          scaleVerifiedRun cg lam hlam
            (let vr1' : VerifiedRun cg W Locus :=
               { world := if isCl = true then c1 w1' { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag } else w1'
               , run := { cur.run with inChannels := cur.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isCl, woken := false } else c) }
               , inv := inv1 }
             if hsup : sup1 > 0 then vrInflow vr1' tn mid sup1 loc1 isCont1 (.inCh chId) (clampNonneg dTau) (Rat.le_of_lt hsup) else vr1') := by
        intro w1' sup1 loc1 isCl isCont1 isCont2 inv1 inv2 hcont; subst hcont
        dsimp only
        rw [hcur_eq w1' loc1 isCl inv1 inv2]
        by_cases hsup : sup1 > 0
        · rw [dite_eq_left hsup, dite_eq_left ((rat_mul_gt_zero_iff hlam).mpr hsup)]
          exact vrInflow_scale lam hlam _ _ _ _ _ _ _ _ _ _
        · rw [dite_eq_right hsup, dite_eq_right (mt (rat_mul_gt_zero_iff hlam).mp hsup)]
      suffices hquad : ∀ (q1 q2 : W × Rat × Locus × Bool),
          q2 = (q1.1, lam * q1.2.1, q1.2.2.1, q1.2.2.2) →
          (let w1 := q2.1; let supplied := q2.2.1; let loc1 := q2.2.2.1; let isClosing := q2.2.2.2
           let w2 := if isClosing then c2 w1 { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag } else w1
           let r2 : RunState nM nC nCV Locus := { (scaleVerifiedRun cg lam hlam cur).run with inChannels := (scaleVerifiedRun cg lam hlam cur).run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isClosing, woken := false } else c) }
           let cur2 : VerifiedRun (scaleCoreGraph lam cg) W Locus :=
             { world := w2, run := r2
             , inv := ⟨(scaleVerifiedRun cg lam hlam cur).inv.1, (scaleVerifiedRun cg lam hlam cur).inv.2.1, (scaleVerifiedRun cg lam hlam cur).inv.2.2.1,
                       channelIdInv_of_same_ids (scaleVerifiedRun cg lam hlam cur).run r2 rfl
                         (by dsimp only [r2]; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl)
                         rfl rfl (scaleVerifiedRun cg lam hlam cur).inv.2.2.2⟩ }
           let isCont : Bool := match effB.scale lam with | .finite b => decide (b > 0) | .infinite => !isClosing
           if hsup : supplied > 0 then vrInflow cur2 tn mid supplied loc1 isCont (.inCh chId) (clampNonneg dTau) (Rat.le_of_lt hsup) else cur2) =
          scaleVerifiedRun cg lam hlam
          (let w1 := q1.1; let supplied := q1.2.1; let loc1 := q1.2.2.1; let isClosing := q1.2.2.2
           let w2 := if isClosing then c1 w1 { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid, conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := cur.run.sourceTag } else w1
           let r2 : RunState nM nC nCV Locus := { cur.run with inChannels := cur.run.inChannels.map (fun c => if c.channelId = cid then { c with locus := loc1, closed := isClosing, woken := false } else c) }
           let cur2 : VerifiedRun cg W Locus :=
             { world := w2, run := r2
             , inv := ⟨cur.inv.1, cur.inv.2.1, cur.inv.2.2.1,
                       channelIdInv_of_same_ids cur.run r2 rfl
                         (by dsimp only [r2]; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl)
                         rfl rfl cur.inv.2.2.2⟩ }
           let isCont : Bool := match effB with | .finite b => decide (b > 0) | .infinite => !isClosing
           if hsup : supplied > 0 then vrInflow cur2 tn mid supplied loc1 isCont (.inCh chId) (clampNonneg dTau) (Rat.le_of_lt hsup) else cur2) by
        apply hquad _ _
        cases effB with
        | infinite =>
          dsimp only [bwScale_inf]
          have hs := hdim.2.2.1 cur.world
            { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite, locus := loc, sourceTag := cur.run.sourceTag }
          dsimp only [bwScale_inf] at hs
          cases h1 : s1 cur.world
            { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid
            , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .infinite, locus := loc, sourceTag := cur.run.sourceTag } with
          | mk w1raw rep =>
            simp only [h1] at hs; dsimp only [scaleVerifiedRun_world, scaleVerifiedRun_run, scaleRunState]
            simp only [hs, Prod.mk.injEq, rat_clampNonneg_mul_left hlam, and_true, rat_mul_lt_zero_iff hlam]; split
            · simpa [Rat.mul_zero] using (hdim.2.2.2.2 w1raw { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId chId), reported := rep.amount, clamped := 0 }).1 (Or.inr (Or.inl rfl))
            · rfl
        | finite b =>
          dsimp only [bwScale_finite]
          have hbd : (lam * b * clampNonneg dTau > 0) ↔ (b * clampNonneg dTau > 0) := by
            rw [Rat.mul_assoc, rat_mul_gt_zero_iff hlam]
          by_cases hpos : b * clampNonneg dTau > 0
          · rw [ite_eq_left hpos, ite_eq_left (hbd.mpr hpos)]
            have hs := hdim.2.2.1 cur.world
              { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid
              , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau), locus := loc, sourceTag := cur.run.sourceTag }
            dsimp only [bwScale_finite] at hs
            cases h1 : s1 cur.world
              { channel := mkCh cur.run.contextId cur.run.runId chId, direction := .inp, measureId := mid
              , conceptId := none, params := [], dTau := clampNonneg dTau, budget := .finite (b * clampNonneg dTau), locus := loc, sourceTag := cur.run.sourceTag } with
            | mk w1raw rep =>
              simp only [h1] at hs; dsimp only [scaleVerifiedRun_world, scaleVerifiedRun_run, scaleRunState]
              simp only [Rat.mul_assoc, hs, Prod.mk.injEq, rat_fclamp_zero_mul_left hlam, and_true,
                         rat_mul_lt_zero_iff hlam, rat_mul_lt_mul_iff_left hlam]; split
              · exact (hdim.2.2.2.2 w1raw { code := .suppliedClamped, channel := some (mkCh cur.run.contextId cur.run.runId chId), reported := rep.amount, clamped := fclamp rep.amount 0 (b * clampNonneg dTau) }).1 (Or.inr (Or.inl rfl))
              · rfl
          · rw [ite_eq_right hpos, ite_eq_right (mt hbd.mp hpos)]
            simp only [scaleVerifiedRun_world, Rat.mul_zero]
      intro q1 q2 hq; rcases q1 with ⟨w1', sup1, loc1, isCl⟩; subst hq
      have hisCont : (match effB.scale lam with | .finite b => decide (b > 0) | .infinite => !isCl) =
                     (match effB with | .finite b => decide (b > 0) | .infinite => !isCl) := by
        cases effB with
        | infinite => rfl
        | finite b => exact decide_rat_mul_gt_zero hlam
      exact hstep_res w1' sup1 loc1 isCl _ _ _ _ hisCont

private theorem upstreamLiveFor_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (v : Fin nCV) :
    upstreamLiveFor (scaleCoreGraph lam cg) (scaleRunState lam r) v = upstreamLiveFor cg r v := by
  unfold upstreamLiveFor
  dsimp only [scaleRunState]
  have h1 := list_any_map_eq (scaleInCh lam) (fun c => !c.closed && coreReach (scaleCoreGraph lam cg) c.targetNode v)
    (fun c => !c.closed && coreReach cg c.targetNode v) (fun _ => rfl) r.inChannels
  have h2 := list_any_map_eq (scaleIntBuf lam) (fun b => decide (b.q > 0) && coreReach (scaleCoreGraph lam cg) b.targetNode v)
    (fun b => decide (b.q > 0) && coreReach cg b.targetNode v) (fun b => by
      cases b; apply Bool.eq_iff_iff.mpr
      simp only [scaleIntBuf, Bool.and_eq_true, decide_eq_true_eq, coreReach_scaleCoreGraph, rat_mul_gt_zero_iff hlam]) r.intBufs
  have h3 := list_any_map_eq (scaleToken lam) (fun t => coreReach (scaleCoreGraph lam cg) t.targetNode v)
    (fun t => coreReach cg t.targetNode v) (fun _ => rfl) r.pendingTokens
  have hedges (u : Fin nCV) :
      ((scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = u ∧ 0 < ce.weight) && coreReach (scaleCoreGraph lam cg) ce.toNode v)) =
      (cg.edges.any (fun ce => decide (ce.fromNode = u ∧ 0 < ce.weight) && coreReach cg ce.toNode v)) :=
    list_any_map_eq (scaleCoreEdge lam) _ _ (fun _ => rfl) cg.edges
  have h4 := list_any_map_eq (scaleOutCh lam)
    (fun c => !c.closed && decide (c.q > 0) && (scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = c.nodeId ∧ 0 < ce.weight) && coreReach (scaleCoreGraph lam cg) ce.toNode v))
    (fun c => !c.closed && decide (c.q > 0) && cg.edges.any (fun ce => decide (ce.fromNode = c.nodeId ∧ 0 < ce.weight) && coreReach cg ce.toNode v))
    (fun c => by
      have h1c : (!(scaleOutCh lam c).closed && decide ((scaleOutCh lam c).q > 0)) = (!c.closed && decide (c.q > 0)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        simp only [scaleOutCh, rat_mul_gt_zero_iff hlam]
      have h2c : (scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = (scaleOutCh lam c).nodeId ∧ 0 < ce.weight) && coreReach (scaleCoreGraph lam cg) ce.toNode v) =
                 cg.edges.any (fun ce => decide (ce.fromNode = c.nodeId ∧ 0 < ce.weight) && coreReach cg ce.toNode v) := by
        change (scaleCoreGraph lam cg).edges.any (fun ce => decide (ce.fromNode = c.nodeId ∧ 0 < ce.weight) && coreReach (scaleCoreGraph lam cg) ce.toNode v) = _
        exact hedges c.nodeId
      rw [h1c, h2c]) r.outChannels
  rw [h1, h2, h3, h4]
  congr 1
  apply list_any_congr; intro u _
  rw [coreReach_scaleCoreGraph]
  change (decide (u ≠ v) && (match scaleCoreNode lam (cg.nodes u) with | .lif _ theta _ => decide (theta > 0 ∧ lam * r.nodeAcc u ≥ theta) | _ => false) && coreReach cg u v) = _
  cases cg.nodes u with
  | router _ | worldOut _ _ _ _ => rfl
  | lif _ th _ =>
    dsimp only [scaleCoreNode]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, rat_mul_gt_zero_iff hlam, rat_mul_ge_mul_iff_left hlam]

private theorem decayVisit_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dTau : Rat) (ou : Bool)
    (vr : VerifiedRun cg W Locus) (v : Fin nCV) :
    decayVisit adp2 cfg dTau ou (scaleVerifiedRun cg lam hlam vr) v =
    scaleVerifiedRun cg lam hlam (decayVisit adp1 cfg dTau ou vr v) := by
  unfold decayVisit
  have hnd_sc : (scaleCoreGraph lam cg).nodes v = scaleCoreNode lam (cg.nodes v) := rfl
  by_cases hdt : (if ou = true then clampNonneg (dTau - vr.run.nodeDecayedDt v) else dTau) ≤ 0
  · rw [ite_eq_left hdt, ite_eq_left (show (if ou = true then clampNonneg (dTau - (scaleVerifiedRun cg lam hlam vr).run.nodeDecayedDt v) else dTau) ≤ 0 from hdt)]
    cases hnd : cg.nodes v with
    | router _ | worldOut _ _ _ _ => simp only [hnd_sc, hnd, scaleCoreNode]
    | lif m0 th gm =>
      simp only [hnd_sc, hnd, scaleCoreNode]
      have hcond :
          (gm > 0 ∧ (scaleVerifiedRun cg lam hlam vr).run.nodeAcc v > 0 ∧
           (scaleVerifiedRun cg lam hlam vr).run.nodeAcc v < lam * th ∧
           (!upstreamLiveFor (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr).run v) = true ∧
           clampNonneg cfg.quantumEpsilon > 0 ∧
           (scaleVerifiedRun cg lam hlam vr).run.nodeAcc v < clampNonneg cfg.quantumEpsilon * (lam * th)) ↔
          (gm > 0 ∧ vr.run.nodeAcc v > 0 ∧ vr.run.nodeAcc v < th ∧
           (!upstreamLiveFor cg vr.run v) = true ∧
           clampNonneg cfg.quantumEpsilon > 0 ∧
           vr.run.nodeAcc v < clampNonneg cfg.quantumEpsilon * th) := by
        change (gm > 0 ∧ lam * vr.run.nodeAcc v > 0 ∧ lam * vr.run.nodeAcc v < lam * th ∧
                (!upstreamLiveFor (scaleCoreGraph lam cg) (scaleRunState lam vr.run) v) = true ∧
                clampNonneg cfg.quantumEpsilon > 0 ∧
                lam * vr.run.nodeAcc v < clampNonneg cfg.quantumEpsilon * (lam * th)) ↔ _
        rw [upstreamLiveFor_scale lam hlam, rat_mul_comm_left, rat_mul_gt_zero_iff hlam, rat_mul_lt_mul_iff_left hlam, rat_mul_lt_mul_iff_left hlam]
      by_cases hc : gm > 0 ∧ vr.run.nodeAcc v > 0 ∧ vr.run.nodeAcc v < th ∧
                    (!upstreamLiveFor cg vr.run v) = true ∧ clampNonneg cfg.quantumEpsilon > 0 ∧
                    vr.run.nodeAcc v < clampNonneg cfg.quantumEpsilon * th
      · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        exact vrLeakNode_scale adp1 adp2 lam hlam hdim vr v (vr.run.nodeAcc v) 0 true
      · rw [ite_eq_right hc, ite_eq_right (mt hcond.mp hc)]
  · rw [ite_eq_right hdt, ite_eq_right (show ¬ ((if ou = true then clampNonneg (dTau - (scaleVerifiedRun cg lam hlam vr).run.nodeDecayedDt v) else dTau) ≤ 0) from hdt)]
    cases hnd : cg.nodes v with
    | router _ | worldOut _ _ _ _ => simp only [hnd_sc, hnd, scaleCoreNode]
    | lif m0 th gm =>
      simp only [hnd_sc, hnd, scaleCoreNode]
      have hcond :
          (gm > 0 ∧ (scaleVerifiedRun cg lam hlam vr).run.nodeAcc v > 0 ∧ (scaleVerifiedRun cg lam hlam vr).run.nodeAcc v < lam * th) ↔
          (gm > 0 ∧ vr.run.nodeAcc v > 0 ∧ vr.run.nodeAcc v < th) := by
        change (gm > 0 ∧ lam * vr.run.nodeAcc v > 0 ∧ lam * vr.run.nodeAcc v < lam * th) ↔ _
        rw [rat_mul_gt_zero_iff hlam, rat_mul_lt_mul_iff_left hlam]
      by_cases hc : gm > 0 ∧ vr.run.nodeAcc v > 0 ∧ vr.run.nodeAcc v < th
      · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        let dtEff := if ou = true then clampNonneg (dTau - vr.run.nodeDecayedDt v) else dTau
        suffices hleak : ∀ (d1 d2 : Rat), d2 = lam * d1 →
            vrSetNodeDecayedDt (vrLeakNode adp2 (scaleVerifiedRun cg lam hlam vr) v d2 dtEff true)
              (fun u => if u = v then dTau else (vrLeakNode adp2 (scaleVerifiedRun cg lam hlam vr) v d2 dtEff true).run.nodeDecayedDt u) =
            scaleVerifiedRun cg lam hlam
              (vrSetNodeDecayedDt (vrLeakNode adp1 vr v d1 dtEff true)
                (fun u => if u = v then dTau else (vrLeakNode adp1 vr v d1 dtEff true).run.nodeDecayedDt u)) by
          apply hleak _ _
          change (if (!upstreamLiveFor (scaleCoreGraph lam cg) (scaleRunState lam vr.run) v) = true ∧
                     clampNonneg cfg.quantumEpsilon > 0 ∧
                     lam * vr.run.nodeAcc v - (1 - fclamp (cfg.decayModel.eval gm dtEff).1 0 1) * (lam * vr.run.nodeAcc v) < clampNonneg cfg.quantumEpsilon * (lam * th)
                  then lam * vr.run.nodeAcc v
                  else (1 - fclamp (cfg.decayModel.eval gm dtEff).1 0 1) * (lam * vr.run.nodeAcc v)) = _
          simp only [upstreamLiveFor_scale lam hlam, rat_mul_comm_left, ← rat_mul_sub, rat_mul_lt_mul_iff_left hlam]
          split <;> rfl
        intro d1 d2 hd; subst hd
        rw [vrLeakNode_scale adp1 adp2 lam hlam hdim]
        apply VerifiedRun.ext <;> rfl
      · rw [ite_eq_right hc, ite_eq_right (mt hcond.mp hc)]

private theorem vrDecayAllNodes_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dTau : Rat) (ou : Bool) (vr : VerifiedRun cg W Locus) :
    vrDecayAllNodes adp2 cfg (scaleVerifiedRun cg lam hlam vr) dTau ou =
    scaleVerifiedRun cg lam hlam (vrDecayAllNodes adp1 cfg vr dTau ou) := by
  unfold vrDecayAllNodes
  by_cases hdt : dTau ≤ 0
  · rw [ite_eq_left hdt, ite_eq_left hdt]
  · rw [ite_eq_right hdt, ite_eq_right hdt]
    exact scale_foldl_vr lam hlam _ _ (decayVisit_scale adp1 adp2 cfg lam hlam hdim dTau ou) (List.finRange nCV) vr

private theorem pickNextStage2Item_scale {nM nC nCV : Nat} {Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (se : List Nat) :
    pickNextStage2Item (scaleCoreGraph lam cg) (scaleRunState lam r) se =
    pickNextStage2Item cg r se := by
  have hcand : stage2Candidates (scaleCoreGraph lam cg) (scaleRunState lam r) se = stage2Candidates cg r se := by
    unfold stage2Candidates
    dsimp only [scaleRunState]
    have hfind (eid : Nat) :
        (scaleCoreGraph lam cg).edges.find? (fun ce => decide (ce.edgeId = eid)) =
        (cg.edges.find? (fun ce => decide (ce.edgeId = eid))).map (scaleCoreEdge lam) :=
      list_find?_map_eq (scaleCoreEdge lam) _ _ (fun _ => rfl) cg.edges
    congr 1
    · exact list_filterMap_map_eq (scaleIntBuf lam) _ _ (fun b => by
        have hc : (!se.contains (scaleIntBuf lam b).edgeId && decide ((scaleIntBuf lam b).q > 0) && decide ((scaleIntBuf lam b).availDt > 0)) =
                  (!se.contains b.edgeId && decide (b.q > 0) && decide (b.availDt > 0)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          simp only [scaleIntBuf, rat_mul_gt_zero_iff hlam]
        rw [hc, show (scaleIntBuf lam b).edgeId = b.edgeId from rfl, hfind]
        cases cg.edges.find? (fun ce => decide (ce.edgeId = b.edgeId)) <;> rfl) r.intBufs
    · exact list_filterMap_map_eq (scaleOutCh lam) _ _ (fun c => by
        have hc1 : (!(scaleOutCh lam c).closed && !(scaleOutCh lam c).steppedThisTick && decide ((scaleOutCh lam c).q > 0)) =
                   (!c.closed && !c.steppedThisTick && decide (c.q > 0)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          simp only [scaleOutCh, rat_mul_gt_zero_iff hlam]
        have hc2 : decide ((scaleOutCh lam c).effB = .infinite) = decide (c.effB = .infinite) := by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; simp only [scaleOutCh, bandwidth_scale_eq_inf_iff]
        have hc3 : (decide ((scaleOutCh lam c).availDt > 0) && decide ((scaleOutCh lam c).effB ≠ .finite 0)) =
                   (decide (c.availDt > 0) && decide (c.effB ≠ .finite 0)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          simp only [scaleOutCh, ne_eq, bandwidth_scale_eq_zero_iff hlam]
        rw [hc1, hc2, hc3, show (scaleOutCh lam c).nodeId = c.nodeId from rfl,
            show (scaleOutCh lam c).channelId = c.channelId from rfl, coreNodeStage2Rank_scale]) r.outChannels
  unfold pickNextStage2Item
  rw [hcand]

private theorem vrRunStage2Wave_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig)
    (lam : Rat) (hlam : (0 : Rat) < lam) (hdim : AdapterScalePair adp1 adp2 lam) (tickDt : Rat)
    (wf : Nat) (vr : VerifiedRun cg W Locus) (se : List Nat) (fl : Nat) :
    vrRunStage2Wave clex adp2 cfg (scaleVerifiedRun cg lam hlam vr) tickDt se fl wf =
    let r := vrRunStage2Wave clex adp1 cfg vr tickDt se fl wf
    (scaleVerifiedRun cg lam hlam r.1, r.2) := by
  induction wf generalizing vr se fl with
  | zero => rfl
  | succ wf ih =>
    unfold vrRunStage2Wave
    by_cases hfl : fl = 0
    · rw [ite_eq_left hfl, ite_eq_left hfl]
    · rw [ite_eq_right hfl, ite_eq_right hfl]
      rw [show pickNextStage2Item (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr).run se = pickNextStage2Item cg vr.run se from
        pickNextStage2Item_scale lam hlam cg vr.run se]
      cases pickNextStage2Item cg vr.run se with
      | none => rfl
      | some choice =>
        cases choice with
        | intBuf eid =>
          dsimp only
          by_cases hdt : tickDt ≤ 0
          · rw [ite_eq_left hdt, ite_eq_left hdt]
          · rw [ite_eq_right hdt, ite_eq_right hdt]
            simp only [vrStepOneIntBuf_scale adp1 adp2 lam hlam hdim, vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim]
            exact ih _ _ _
        | outCh cid =>
          dsimp only
          have hfind :
              ((scaleVerifiedRun cg lam hlam vr).run.outChannels.find? (fun c => decide (c.channelId = cid) && !c.closed)) =
              (vr.run.outChannels.find? (fun c => decide (c.channelId = cid) && !c.closed)).map (scaleOutCh lam) :=
            list_find?_map_eq (scaleOutCh lam) (fun c => decide (c.channelId = cid) && !c.closed)
              (fun c => decide (c.channelId = cid) && !c.closed) (fun _ => rfl) vr.run.outChannels
          rw [hfind]
          cases vr.run.outChannels.find? (fun c => decide (c.channelId = cid) && !c.closed) with
          | none =>
            dsimp only [Option.map_none]
            simp only [vrSettleOutChAt_scale adp1 adp2 lam hlam hdim, vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim]
            exact ih _ _ _
          | some ch =>
            dsimp only [Option.map_some, scaleOutCh]
            simp only [vrSettleOutChAt_scale adp1 adp2 lam hlam hdim, vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim]
            exact ih _ _ _

private theorem vrFlushPersistentUnhandled_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus) :
    vrFlushPersistentUnhandled adp2 (scaleVerifiedRun cg lam hlam vr) =
    scaleVerifiedRun cg lam hlam (vrFlushPersistentUnhandled adp1 vr) := by
  unfold vrFlushPersistentUnhandled; dsimp only [scaleVerifiedRun, scaleRunState]
  have hf := foldl_worldList_scale (scaleUnhandledCh lam)
    (flushUnhandledStep adp1 vr.run.contextId vr.run.runId vr.run.sourceTag)
    (flushUnhandledStep adp2 vr.run.contextId vr.run.runId vr.run.sourceTag)
    (fun wA accA u => by
      dsimp only [flushUnhandledStep, scaleUnhandledCh]
      rw [decide_rat_mul_gt_zero hlam]
      cases (!u.closed && decide (u.pendingAmt > (0 : Rat))) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_singleton, scaleUnhandledCh]
      | true =>
        simp only [↓reduceIte]
        have hst := hdim.2.2.1 wA
          { channel := mkCh vr.run.contextId vr.run.runId u.channelId, direction := .out, measureId := u.measureId
          , conceptId := none, params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
          , locus := u.locus, sourceTag := vr.run.sourceTag }
        dsimp only [bwScale_finite] at hst
        cases h1 : adp1.stepChannel wA
          { channel := mkCh vr.run.contextId vr.run.runId u.channelId, direction := .out, measureId := u.measureId
          , conceptId := none, params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
          , locus := u.locus, sourceTag := vr.run.sourceTag } with
        | mk w1 rep =>
          simp only [h1] at hst
          change ((adp2.stepChannel wA _).1, _) = ((adp1.stepChannel wA _).1, _)
          rw [hst, h1]; simp only [List.map_append, List.map_singleton, scaleUnhandledCh, Rat.mul_zero])
    vr.run.unhandledChs vr.world []
  simp only [List.map_nil] at hf
  apply VerifiedRun.ext <;> simp only [hf]

private theorem vrEmitMaxActDiag_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (se : List Nat) (ff : Nat) (vr : VerifiedRun cg W Locus) :
    vrEmitMaxActDiag adp2 cfg se ff (scaleVerifiedRun cg lam hlam vr) =
    let r := vrEmitMaxActDiag adp1 cfg se ff vr
    (scaleVerifiedRun cg lam hlam r.1, r.2) := by
  have hunf : hasUnfinishedWork (scaleCoreGraph lam cg) (scaleRunState lam vr.run) se = hasUnfinishedWork cg vr.run se := by
    unfold hasUnfinishedWork
    rw [hasReadyLifNode_scale lam hlam]
    dsimp only [scaleRunState]
    rw [pending_isEmpty_scale, List.any_map, List.any_map]
    congr 1
    · congr 1
      apply list_any_congr; intro b _
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      simp only [scaleIntBuf, rat_mul_gt_zero_iff hlam]
    · apply list_any_congr; intro c _
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      simp only [scaleOutCh, rat_mul_gt_zero_iff hlam, bandwidth_scale_eq_inf_iff, ne_eq, bandwidth_scale_eq_zero_iff hlam]
  unfold vrEmitMaxActDiag
  by_cases hc : (decide (ff = 0) && hasUnfinishedWork cg vr.run se) = true
  · have hc2 : (decide (ff = 0) && hasUnfinishedWork (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr).run se) = true := by
      change (decide (ff = 0) && hasUnfinishedWork (scaleCoreGraph lam cg) (scaleRunState lam vr.run) se) = true
      rw [hunf]; exact hc
    rw [ite_eq_left hc, ite_eq_left hc2]
    refine Prod.ext (VerifiedRun.ext ?_ rfl) rfl
    exact (hdim.2.2.2.2 vr.world { code := .activationLimitHit, channel := none, reported := cfg.maxActivationsPerStep, clamped := cfg.maxActivationsPerStep }).2 (Or.inl rfl)
  · have hc2 : ¬ ((decide (ff = 0) && hasUnfinishedWork (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr).run se) = true) := by
      change ¬ ((decide (ff = 0) && hasUnfinishedWork (scaleCoreGraph lam cg) (scaleRunState lam vr.run) se) = true)
      rw [hunf]; exact hc
    rw [ite_eq_right hc, ite_eq_right hc2]

private theorem vrCloseDrainedChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dt : Rat) (hl : Bool) (vr : VerifiedRun cg W Locus) :
    vrCloseDrainedChannels adp2 (scaleVerifiedRun cg lam hlam vr) dt hl =
    scaleVerifiedRun cg lam hlam (vrCloseDrainedChannels adp1 vr dt hl) := by
  unfold vrCloseDrainedChannels
  have htrunc :
      (hl || !(scaleVerifiedRun cg lam hlam vr).run.pendingTokens.isEmpty ||
       hasReadyLifNode (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr).run) =
      (hl || !vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run) := by
    dsimp only [scaleVerifiedRun]; rw [hasReadyLifNode_scale lam hlam]; dsimp only [scaleRunState]; rw [pending_isEmpty_scale]
  have hcan :
      ((scaleVerifiedRun cg lam hlam vr).run.inChannels.any (fun c => !c.closed) ||
       (scaleVerifiedRun cg lam hlam vr).run.intBufs.any (fun b => decide (b.q > 0)) ||
       (scaleVerifiedRun cg lam hlam vr).run.outChannels.any (fun c => !c.closed && decide (c.q > 0)) ||
       (hl || !(scaleVerifiedRun cg lam hlam vr).run.pendingTokens.isEmpty ||
        hasReadyLifNode (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr).run)) =
      (vr.run.inChannels.any (fun c => !c.closed) ||
       vr.run.intBufs.any (fun b => decide (b.q > 0)) ||
       vr.run.outChannels.any (fun c => !c.closed && decide (c.q > 0)) ||
       (hl || !vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run)) := by
    rw [htrunc]; dsimp only [scaleVerifiedRun, scaleRunState]
    rw [anyIn_open_scale, anyIntBuf_pos_scale lam hlam, anyOutCh_pos_scale lam hlam]
  have hids :
      ((scaleVerifiedRun cg lam hlam vr).run.outChannels.filterMap (fun c =>
        if (!c.closed) = true ∧ c.q = 0 ∧
           (!( (scaleVerifiedRun cg lam hlam vr).run.inChannels.any (fun c => !c.closed) ||
               (scaleVerifiedRun cg lam hlam vr).run.intBufs.any (fun b => decide (b.q > 0)) ||
               (scaleVerifiedRun cg lam hlam vr).run.outChannels.any (fun c => !c.closed && decide (c.q > 0)) ||
               (hl || !(scaleVerifiedRun cg lam hlam vr).run.pendingTokens.isEmpty ||
                hasReadyLifNode (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr).run)) ||
            (decide (dt > 0) && !c.fedThisTick &&
             !(hl || !(scaleVerifiedRun cg lam hlam vr).run.pendingTokens.isEmpty ||
               hasReadyLifNode (scaleCoreGraph lam cg) (scaleVerifiedRun cg lam hlam vr).run))) = true
        then some c.channelId else none)) =
      (vr.run.outChannels.filterMap (fun c =>
        if (!c.closed) = true ∧ c.q = 0 ∧
           (!( vr.run.inChannels.any (fun c => !c.closed) ||
               vr.run.intBufs.any (fun b => decide (b.q > 0)) ||
               vr.run.outChannels.any (fun c => !c.closed && decide (c.q > 0)) ||
               (hl || !vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run)) ||
            (decide (dt > 0) && !c.fedThisTick &&
             !(hl || !vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run))) = true
        then some c.channelId else none)) := by
    rw [hcan, htrunc]
    exact list_filterMap_map_eq (scaleOutCh lam) _ _ (fun c => by
      cases c; simp only [scaleOutCh, rat_mul_eq_zero_iff hlam]) vr.run.outChannels
  have hfold1 : ∀ (ids : List Nat) (a : VerifiedRun cg W Locus),
      ids.foldl (fun cur cid => vrSettleOutChAt adp2 cur cid 0 true) (scaleVerifiedRun cg lam hlam a) =
      scaleVerifiedRun cg lam hlam (ids.foldl (fun cur cid => vrSettleOutChAt adp1 cur cid 0 true) a) :=
    fun ids a => scale_foldl_vr lam hlam _ _ (fun cur cid => vrSettleOutChAt_scale adp1 adp2 lam hlam hdim cur cid 0 true false 0) ids a
  suffices htail : ∀ (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
      vr2 = scaleVerifiedRun cg lam hlam vr1 →
      (let hasOpenIn1 := vr2.run.inChannels.any (fun c => !c.closed)
       let hasOpenOut1 := vr2.run.outChannels.any (fun c => !c.closed)
       let hasIntBuf1 := vr2.run.intBufs.any (fun b => b.q > 0)
       let hasPending1 := !vr2.run.pendingTokens.isEmpty
       let hasReadyLif1 := hasReadyLifNode (scaleCoreGraph lam cg) vr2.run
       let truncated1 := hl || hasPending1 || hasReadyLif1
       let hasLeaking1 := (List.finRange nCV).any (fun v =>
         match (scaleCoreGraph lam cg).nodes v with
         | .lif _ _ gamma => decide (gamma > 0 ∧ vr2.run.nodeAcc v > 0)
         | _ => false)
       let anyActiveSource := hasOpenIn1 || hasOpenOut1 || hasIntBuf1 || truncated1 || hasLeaking1
       let closeStep := closeUnhandledStep adp2 vr2.run.contextId vr2.run.runId vr2.run.sourceTag anyActiveSource (decide (dt > 0)) truncated1
       let res := vr2.run.unhandledChs.foldl closeStep (vr2.world, [])
       res.1) =
      (let hasOpenIn1 := vr1.run.inChannels.any (fun c => !c.closed)
       let hasOpenOut1 := vr1.run.outChannels.any (fun c => !c.closed)
       let hasIntBuf1 := vr1.run.intBufs.any (fun b => b.q > 0)
       let hasPending1 := !vr1.run.pendingTokens.isEmpty
       let hasReadyLif1 := hasReadyLifNode cg vr1.run
       let truncated1 := hl || hasPending1 || hasReadyLif1
       let hasLeaking1 := (List.finRange nCV).any (fun v =>
         match cg.nodes v with
         | .lif _ _ gamma => decide (gamma > 0 ∧ vr1.run.nodeAcc v > 0)
         | _ => false)
       let anyActiveSource := hasOpenIn1 || hasOpenOut1 || hasIntBuf1 || truncated1 || hasLeaking1
       let closeStep := closeUnhandledStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag anyActiveSource (decide (dt > 0)) truncated1
       let res := vr1.run.unhandledChs.foldl closeStep (vr1.world, [])
       res.1) ∧
      (let hasOpenIn1 := vr2.run.inChannels.any (fun c => !c.closed)
       let hasOpenOut1 := vr2.run.outChannels.any (fun c => !c.closed)
       let hasIntBuf1 := vr2.run.intBufs.any (fun b => b.q > 0)
       let hasPending1 := !vr2.run.pendingTokens.isEmpty
       let hasReadyLif1 := hasReadyLifNode (scaleCoreGraph lam cg) vr2.run
       let truncated1 := hl || hasPending1 || hasReadyLif1
       let hasLeaking1 := (List.finRange nCV).any (fun v =>
         match (scaleCoreGraph lam cg).nodes v with
         | .lif _ _ gamma => decide (gamma > 0 ∧ vr2.run.nodeAcc v > 0)
         | _ => false)
       let anyActiveSource := hasOpenIn1 || hasOpenOut1 || hasIntBuf1 || truncated1 || hasLeaking1
       let closeStep := closeUnhandledStep adp2 vr2.run.contextId vr2.run.runId vr2.run.sourceTag anyActiveSource (decide (dt > 0)) truncated1
       let res := vr2.run.unhandledChs.foldl closeStep (vr2.world, [])
       ({ vr2.run with unhandledChs := res.2 } : RunState nM nC nCV Locus)) =
      scaleRunState lam
      (let hasOpenIn1 := vr1.run.inChannels.any (fun c => !c.closed)
       let hasOpenOut1 := vr1.run.outChannels.any (fun c => !c.closed)
       let hasIntBuf1 := vr1.run.intBufs.any (fun b => b.q > 0)
       let hasPending1 := !vr1.run.pendingTokens.isEmpty
       let hasReadyLif1 := hasReadyLifNode cg vr1.run
       let truncated1 := hl || hasPending1 || hasReadyLif1
       let hasLeaking1 := (List.finRange nCV).any (fun v =>
         match cg.nodes v with
         | .lif _ _ gamma => decide (gamma > 0 ∧ vr1.run.nodeAcc v > 0)
         | _ => false)
       let anyActiveSource := hasOpenIn1 || hasOpenOut1 || hasIntBuf1 || truncated1 || hasLeaking1
       let closeStep := closeUnhandledStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag anyActiveSource (decide (dt > 0)) truncated1
       let res := vr1.run.unhandledChs.foldl closeStep (vr1.world, [])
       { vr1.run with unhandledChs := res.2 }) by
    apply VerifiedRun.ext
    · exact (htail _ _ (by rw [hids, hfold1])).1
    · exact (htail _ _ (by rw [hids, hfold1])).2
  intro vr1 vr2 hveq; subst hveq
  dsimp only [scaleVerifiedRun]
  rw [hasReadyLifNode_scale lam hlam]
  dsimp only [scaleRunState]
  rw [anyIn_open_scale, anyOut_open_scale, anyIntBuf_pos_scale lam hlam, pending_isEmpty_scale]
  suffices hfold : ∀ (s1 s2 : Bool), s2 = s1 →
      (let res2 := (vr1.run.unhandledChs.map (scaleUnhandledCh lam)).foldl
         (closeUnhandledStep adp2 vr1.run.contextId vr1.run.runId vr1.run.sourceTag s2 (decide (dt > 0)) (hl || !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run))
         (vr1.world, [])
       let res1 := vr1.run.unhandledChs.foldl
         (closeUnhandledStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag s1 (decide (dt > 0)) (hl || !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run))
         (vr1.world, [])
       res2.1 = res1.1 ∧
       ({ scaleRunState lam vr1.run with unhandledChs := res2.2 } : RunState nM nC nCV Locus) =
       scaleRunState lam { vr1.run with unhandledChs := res1.2 }) by
    apply hfold _ _
    congr 1; apply list_any_congr; intro v _
    dsimp only [scaleCoreGraph]; cases cg.nodes v with
    | router _ | worldOut _ _ _ _ => rfl
    | lif _ _ gm =>
      simp only [scaleCoreNode]
      exact decide_eq_decide.mpr ⟨fun h => ⟨h.1, (rat_mul_gt_zero_iff hlam).mp h.2⟩,
                                  fun h => ⟨h.1, (rat_mul_gt_zero_iff hlam).mpr h.2⟩⟩
  intro s1 s2 hs; subst hs
  have hfc := foldl_worldList_scale (scaleUnhandledCh lam)
    (closeUnhandledStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag s2 (decide (dt > 0)) (hl || !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run))
    (closeUnhandledStep adp2 vr1.run.contextId vr1.run.runId vr1.run.sourceTag s2 (decide (dt > 0)) (hl || !vr1.run.pendingTokens.isEmpty || hasReadyLifNode cg vr1.run))
    (fun wA accA u => by
      dsimp only [closeUnhandledStep, scaleUnhandledCh]
      split <;> simp only [hdim.2.2.2.1, List.map_append, List.map_singleton, scaleUnhandledCh])
    vr1.run.unhandledChs vr1.world []
  simp only [List.map_nil] at hfc
  dsimp only; rw [hfc]; exact ⟨rfl, rfl⟩

private theorem vrCheckTerminationAndFlush_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (vr : VerifiedRun cg W Locus) :
    vrCheckTerminationAndFlush adp2 (scaleVerifiedRun cg lam hlam vr) =
    scaleVerifiedRun cg lam hlam (vrCheckTerminationAndFlush adp1 vr) := by
  unfold vrCheckTerminationAndFlush
  dsimp only
  split <;> split
  · rfl
  · rename_i h1 h2; exfalso; apply h2
    rw [← h1]; dsimp only [scaleVerifiedRun]; rw [hasReadyLifNode_scale lam hlam]
    dsimp only [scaleRunState]; rw [anyIn_open_scale, anyOut_open_scale, anyUnh_open_scale, anyIntBuf_pos_scale lam hlam, pending_isEmpty_scale]
    congr 1; apply list_any_congr; intro v _
    dsimp only [scaleCoreGraph]; cases cg.nodes v with
    | router _ | worldOut _ _ _ _ => rfl
    | lif _ _ gm =>
      simp only [scaleCoreNode]
      exact decide_eq_decide.mpr ⟨fun h => ⟨h.1, (rat_mul_gt_zero_iff hlam).mpr h.2⟩,
                                  fun h => ⟨h.1, (rat_mul_gt_zero_iff hlam).mp h.2⟩⟩
  · rename_i h1 h2; exfalso; apply h1
    rw [← h2]; dsimp only [scaleVerifiedRun]; rw [hasReadyLifNode_scale lam hlam]
    dsimp only [scaleRunState]; rw [anyIn_open_scale, anyOut_open_scale, anyUnh_open_scale, anyIntBuf_pos_scale lam hlam, pending_isEmpty_scale]
    congr 1; apply list_any_congr; intro v _
    dsimp only [scaleCoreGraph]; cases cg.nodes v with
    | router _ | worldOut _ _ _ _ => rfl
    | lif _ _ gm =>
      simp only [scaleCoreNode]
      exact decide_eq_decide.mpr ⟨fun h => ⟨h.1, (rat_mul_gt_zero_iff hlam).mp h.2⟩,
                                  fun h => ⟨h.1, (rat_mul_gt_zero_iff hlam).mpr h.2⟩⟩
  · have hfold := scale_foldl_vr lam hlam
      (fun cur v => if cur.run.nodeAcc v > 0 then vrLeakNode adp1 cur v (cur.run.nodeAcc v) 0 false else cur)
      (fun cur v => if cur.run.nodeAcc v > 0 then vrLeakNode adp2 cur v (cur.run.nodeAcc v) 0 false else cur)
      (fun cur v => by
        by_cases ha : cur.run.nodeAcc v > 0
        · rw [ite_eq_left ha, ite_eq_left (show (scaleVerifiedRun cg lam hlam cur).run.nodeAcc v > 0 from (rat_mul_gt_zero_iff hlam).mpr ha)]
          exact vrLeakNode_scale adp1 adp2 lam hlam hdim cur v (cur.run.nodeAcc v) 0 false
        · rw [ite_eq_right ha, ite_eq_right (show ¬ ((scaleVerifiedRun cg lam hlam cur).run.nodeAcc v > 0) from mt (rat_mul_gt_zero_iff hlam).mp ha)])
      (List.finRange nCV) vr
    apply VerifiedRun.ext
    · dsimp only [scaleVerifiedRun]; exact congrArg VerifiedRun.world hfold
    · have hr := congrArg VerifiedRun.run hfold
      dsimp only [scaleVerifiedRun] at hr ⊢
      rw [hr]; rfl

private theorem vrResetTickFlags_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (lam : Rat) (hlam : (0 : Rat) < lam) (dt : Rat) (vr : VerifiedRun cg W Locus) :
    vrResetTickFlags (scaleVerifiedRun cg lam hlam vr) dt =
    scaleVerifiedRun cg lam hlam (vrResetTickFlags vr dt) := by
  apply VerifiedRun.ext
  · rfl
  · simp only [vrResetTickFlags, scaleVerifiedRun, scaleRunState]
    congr 1
    · rw [List.map_map, List.map_map]; apply List.map_congr_left; intro b _
      dsimp only [Function.comp, scaleIntBuf]
      simp only [List.map_nil, decide_eq_true_eq, rat_mul_gt_zero_iff hlam]
    · rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
      dsimp only [Function.comp, scaleOutCh]
      simp only [List.map_nil, Bool.and_eq_true, decide_eq_true_eq, rat_mul_gt_zero_iff hlam]
    · rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
      dsimp only [Function.comp, scaleUnhandledCh]
      simp only [Rat.mul_zero]
    · rw [List.map_map, List.map_map]; rfl

private theorem vrWakeOutChannels_scale {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp1 adp2 : Adapter nM nC W Locus) (lam : Rat) (hlam : (0 : Rat) < lam)
    (hdim : AdapterScalePair adp1 adp2 lam) (dt : Rat) (vr : VerifiedRun cg W Locus) :
    vrWakeOutChannels adp2 (scaleVerifiedRun cg lam hlam vr) dt =
    scaleVerifiedRun cg lam hlam (vrWakeOutChannels adp1 vr dt) := by
  unfold vrWakeOutChannels
  have hids :
      ((scaleVerifiedRun cg lam hlam vr).run.outChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)) =
      (vr.run.outChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)) :=
    list_filterMap_map_eq (scaleOutCh lam) _ _ (fun _ => rfl) vr.run.outChannels
  rw [hids]
  exact scale_foldl_vr lam hlam _ _ (fun cur cid => vrSettleOutChAt_scale adp1 adp2 lam hlam hdim cur cid 0 false true dt) _ vr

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
  unfold wakeChannelCore
  by_cases hc : (decide (vr1.run.status ≠ .active) || decide (ch.contextId ≠ vr1.run.contextId) || decide (ch.runId ≠ vr1.run.runId)) = true
  · rw [ite_eq_left hc, ite_eq_left (by rw [hcond]; exact hc)]; exact ⟨hw, hr⟩
  · rw [ite_eq_right hc, ite_eq_right (by rw [hcond]; exact hc)]
    refine ⟨hw, ?_⟩
    dsimp only; rw [hr]; simp only [scaleRunState]
    congr 1
    · rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
      dsimp only [Function.comp, scaleInCh]; by_cases h : c.channelId = ch.slotId ∧ c.closed = false <;> simp [h]
    · rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
      dsimp only [Function.comp, scaleOutCh]; by_cases h : c.channelId = ch.slotId ∧ c.closed = false <;> simp [h]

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
  unfold cancelRunCore; rw [hst_eq]
  split
  · exact ⟨hw, hr⟩
  · dsimp only; rw [hw, hr]; dsimp only [scaleRunState]
    have h1 := foldl_worldList_scale (scaleInCh lam)
      (cancelInStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (cancelInStep adp2 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (fun _ _ c => by dsimp only [cancelInStep, scaleInCh]; cases hcl : c.closed <;> simp [hcl, hdim.2.2.2.1, List.map_append, scaleInCh])
      vr1.run.inChannels vr1.world []
    have h2 := foldl_worldList_scale (scaleOutCh lam)
      (cancelOutStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (cancelOutStep adp2 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (fun _ _ c => by dsimp only [cancelOutStep, scaleOutCh]; cases hcl : c.closed <;> simp [hcl, hdim.2.2.2.1, List.map_append, scaleOutCh])
      vr1.run.outChannels (vr1.run.inChannels.foldl (cancelInStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag) (vr1.world, [])).1 []
    have h3 := foldl_worldList_scale (scaleUnhandledCh lam)
      (cancelUnhandledStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (cancelUnhandledStep adp2 vr1.run.contextId vr1.run.runId vr1.run.sourceTag)
      (fun _ _ u => by dsimp only [cancelUnhandledStep, scaleUnhandledCh]; cases hcl : u.closed <;> simp [hcl, hdim.2.2.2.1, List.map_append, scaleUnhandledCh])
      vr1.run.unhandledChs (vr1.run.outChannels.foldl (cancelOutStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag) ((vr1.run.inChannels.foldl (cancelInStep adp1 vr1.run.contextId vr1.run.runId vr1.run.sourceTag) (vr1.world, [])).1, [])).1 []
    simp only [List.map_nil] at h1 h2 h3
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
  have hvr := verifiedRun_eq_scale lam hlam hw hr; subst hvr
  suffices h : stepRunCore clex (scaleCoreGraph lam cg) adp2 cfg (scaleVerifiedRun cg lam hlam vr1) dTau =
      scaleVerifiedRun cg lam hlam (stepRunCore clex cg adp1 cfg vr1 dTau) by
    rw [h]; exact ⟨rfl, rfl⟩
  unfold stepRunCore
  by_cases hst : vr1.run.status ≠ .active
  · rw [ite_eq_left hst, ite_eq_left (show (scaleVerifiedRun cg lam hlam vr1).run.status ≠ .active from hst)]
  · rw [ite_eq_right hst, ite_eq_right (show ¬ ((scaleVerifiedRun cg lam hlam vr1).run.status ≠ .active) from hst)]
    dsimp only [letIn]
    have hs0 : stepRunStage0 clex adp2 cfg (scaleVerifiedRun cg lam hlam vr1) (clampNonneg dTau) =
        let p := stepRunStage0 clex adp1 cfg vr1 (clampNonneg dTau)
        (scaleVerifiedRun cg lam hlam p.1, p.2) := by
      unfold stepRunStage0
      simp only [vrEnsureInEntriesOpened_scale adp1 adp2 lam hlam hdim,
                 vrResetTickFlags_scale lam hlam,
                 vrWakeInChannels_scale adp1 adp2 lam hlam hdim,
                 vrWakeOutChannels_scale adp1 adp2 lam hlam hdim]
      exact vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim _ _ _ _
    have hs1 : ∀ (p0 : VerifiedRun cg W Locus × Nat),
        stepRunStage1 clex adp2 cfg (scaleVerifiedRun cg lam hlam p0.1, p0.2) (clampNonneg dTau) =
        let p := stepRunStage1 clex adp1 cfg p0 (clampNonneg dTau)
        (scaleVerifiedRun cg lam hlam p.1, p.2) := fun p0 => by
      unfold stepRunStage1
      cases cfg.stepMode with
      | fixed =>
        simp only [vrStepInChannels_scale adp1 adp2 lam hlam hdim,
                   vrDecayAllNodes_scale adp1 adp2 cfg lam hlam hdim]
        exact vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim _ _ _ _
      | exactSubstep =>
        simp only [vrStepInChannels_scale adp1 adp2 lam hlam hdim]
        exact vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim _ _ _ _
    have hs2 : ∀ (p1 : VerifiedRun cg W Locus × Nat),
        stepRunStage2 clex adp2 cfg (scaleVerifiedRun cg lam hlam p1.1, p1.2) (clampNonneg dTau) =
        let p := stepRunStage2 clex adp1 cfg p1 (clampNonneg dTau)
        (scaleVerifiedRun cg lam hlam p.1, p.2) := fun p1 => by
      unfold stepRunStage2
      have hwf : ((scaleVerifiedRun cg lam hlam p1.1).run.intBufs.length + (scaleCoreGraph lam cg).edges.length + p1.2 + 16) =
                 (p1.1.run.intBufs.length + cg.edges.length + p1.2 + 16) := by
        simp only [scaleCoreGraph, scaleVerifiedRun, scaleRunState, List.length_map]
      cases cfg.stepMode with
      | fixed =>
        simp only [hwf, vrRunStage2Wave_scale clex adp1 adp2 cfg lam hlam hdim,
                   vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim,
                   vrFlushPersistentUnhandled_scale adp1 adp2 lam hlam hdim,
                   vrEmitMaxActDiag_scale adp1 adp2 cfg lam hlam hdim]
      | exactSubstep =>
        simp only [hwf, vrRunStage2Wave_scale clex adp1 adp2 cfg lam hlam hdim,
                   vrResolveCascade_scale clex adp1 adp2 cfg lam hlam hdim,
                   vrDecayAllNodes_scale adp1 adp2 cfg lam hlam hdim,
                   vrFlushPersistentUnhandled_scale adp1 adp2 lam hlam hdim,
                   vrEmitMaxActDiag_scale adp1 adp2 cfg lam hlam hdim]
    rw [hs0, hs1, hs2, vrCloseDrainedChannels_scale adp1 adp2 lam hlam hdim,
        vrCheckTerminationAndFlush_scale adp1 adp2 lam hlam hdim]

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
