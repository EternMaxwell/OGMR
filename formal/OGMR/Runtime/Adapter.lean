import OGMR.Theory.Boundary
import OGMR.Theory.Bridge
import OGMR.Spec.Attr

/-!
  # OGMR.Adapter — Layer 2: World-Adapter Coupling Contract & First-Class `ChannelHandle` (v0.9.0)

  Formalizes the **Adapter Layer** of OGMR's 3-layer architecture (`Core-Engine` / `Adapter` / `API`):
  1. **First-Class `ChannelHandle` (`OgmrChannel` in C11)**:
     - Arena-owned by its `OgmrRun` (`runId`) until `ogmrRunRelease`;
     - `ChannelHandle.getRun` (`ogmrChannelGetRun`) resolves the owning `Run` in `O(1)`;
     - Distinct concurrent `OgmrRun`s (`r1 ≠ r2`) have strictly disjoint `ChannelHandle`s (`channel_disjoint_across_runs`).
  2. **Pure-Callback VTable (`openChannel` / `stepChannel` / `closeChannel` / `mergeLoci` / `onDiagnostic`)**:
     - Zero `(instanceId, nodeId)` graph topology leakage (100% Graph-Adapter orthogonality);
     - `openChannel` authoritatively returns `effectiveB : Bandwidth Rat`;
     - `stepChannel` unifies measure transfer across all `B_eff ∈ [0, ∞]`.
  3. **Algebraic Adapter Laws (Layer-2 Formal Contracts)**:
     - Core's firewall guarantees conservation & safety against **arbitrary/adversarial** `Adapter` functions;
     - Well-behaved Adapters satisfying `SymmetricMergeLoci`, `ScaleInvariantMergeLoci`, and
       `DimensionallySoundUnbound` (unbound `concept.measure = none` is dimensionless/1-homogeneous)
       unlock whole-graph edge-order invariance and multi-measure unit-rescaling homogeneity (`M1`, `M3`).
-/

namespace OGMR

inductive ApiStatus where
  | ok
  | invalidArgument
  | invalidState
  | validationFailed
  | alreadyExists
  | reentrantCall
  | notFound
  | outOfMemory
  deriving DecidableEq, Repr

/-- First-class opaque boundary channel identity (`none` / null sentinel denotes absence, with no
independent reference count). Every boundary channel is allocated inside its owning `Run` arena and
remains memory-valid until `Run.Release`. `GetRun` resolves the owning Run in $O(1)$, and handles
belonging to distinct concurrent Runs never collide even when local slot indices match. -/
@[ogmr_spec interfaceModel 10 "First-Class Arena-Owned Channel Handles"]
structure ChannelHandle where
  runId  : Nat := 1
  slotId : Nat
  deriving DecidableEq, Repr

/-- `O(1)` owning-Run projection (`ogmrChannelGetRun` in C11). -/
def ChannelHandle.getRun (ch : ChannelHandle) : Nat := ch.runId

theorem channelHandle_disjoint_across_runs (c1 c2 : ChannelHandle)
    (hrun : c1.getRun ≠ c2.getRun) : c1 ≠ c2 := by
  intro heq
  rw [heq] at hrun
  exact hrun rfl

inductive ChannelDirection where
  | inp
  | out
  deriving DecidableEq, Repr

inductive CloseReason where
  | depleted
  | byWorld
  | cancelled
  deriving DecidableEq, Repr

structure ChannelOpenInfo (nM nC : Nat) (Locus : Type) where
  channel           : ChannelHandle
  direction         : ChannelDirection
  measureId         : Fin nM
  conceptId         : Option (Fin nC) -- none = auto-IN or terminal unhandled OUT(NONE) sink
  params            : List Rat
  topologyBandwidth : Bandwidth Rat   -- T2: Core-derived transitive topological bottleneck in (0, ∞]
  locus             : Locus
  sourceTag         : Nat := 0
  deriving Repr

structure ChannelStepInfo (nM nC : Nat) (Locus : Type) where
  channel   : ChannelHandle
  direction : ChannelDirection
  measureId : Fin nM
  conceptId : Option (Fin nC)
  params    : List Rat := []          -- Clamped concept params ([] for IN and OUT(NONE))
  dTau      : Rat
  budget    : Bandwidth Rat           -- .infinite on unlimited IN; .finite cap otherwise
  locus     : Locus
  sourceTag : Nat := 0
  deriving Repr

def ChannelStepInfo.finiteBudget {nM nC : Nat} {Locus : Type}
    (info : ChannelStepInfo nM nC Locus) : Rat :=
  match info.budget with
  | .finite b => b
  | .infinite => 0

structure ChannelCloseInfo (nM nC : Nat) (Locus : Type) where
  channel   : ChannelHandle
  direction : ChannelDirection
  measureId : Fin nM
  conceptId : Option (Fin nC)
  reason    : CloseReason
  params    : List Rat := []          -- Clamped concept params ([] for IN and OUT(NONE))
  locus     : Locus
  sourceTag : Nat := 0
  deriving Repr

structure MatchReport (Locus : Type) where
  hitLocus : Locus
  gain     : Rat
  deriving Repr

/-- Mirrors B-Pure `double openChannel(...)` return (`effectiveB`) + scoped `OgmrOpenContext` (`SetLocus`, `Close`). -/
structure OpenReply (Locus : Type) where
  effectiveB  : Bandwidth Rat := .infinite
  newLocus    : Option Locus := none
  shouldClose : Bool := false
  deriving Repr

/-- Mirrors `double stepChannel(...)` return (`amount`) + scoped `OgmrStepContext` (`SetLocus`, `AddMatch`, `Close`). -/
structure StepReply (Locus : Type) where
  amount      : Rat := 0
  newLocus    : Option Locus := none
  matchList   : List (MatchReport Locus) := []
  shouldClose : Bool := false
  deriving Repr

/-- Mirrors `OgmrDiagnosticCode` in `ogmr.h` v0.9.0 (`1 .. 5`) 1:1. -/
inductive DiagnosticCode where
  | bandwidthClamped
  | suppliedClamped
  | consumedClamped
  | matchGainClamped
  | activationLimitHit
  deriving DecidableEq, Repr

structure Diagnostic where
  code    : DiagnosticCode
  channel : Option ChannelHandle := none -- none = NULL (e.g. ACTIVATION_LIMIT_HIT)
  deriving DecidableEq, Repr

/-- C11 default `mergeLoci == NULL` fallback: selects the locus with maximum weight
    (ties broken deterministically in favor of the first maximum-weight entry). -/
def maxWeightLocus {Locus : Type} (fallback : Locus) : List (Locus × Rat) → Locus
  | [] => fallback
  | (loc0, w0) :: rest =>
    (rest.foldl (fun (best : Locus × Rat) cur =>
      if best.2 < cur.2 then cur else best) (loc0, w0)).1

theorem maxWeightLocus_mem_and_max {Locus : Type} (fallback : Locus)
    (p0 : Locus × Rat) (ps : List (Locus × Rat)) :
    ∃ wBest, (maxWeightLocus fallback (p0 :: ps), wBest) ∈ (p0 :: ps) ∧
      ∀ p ∈ (p0 :: ps), p.2 ≤ wBest := by
  unfold maxWeightLocus
  have hgen : ∀ (xs : List (Locus × Rat)) (best : Locus × Rat),
      best ∈ (p0 :: ps) →
      (∀ q ∈ (p0 :: ps), q ∈ xs ∨ q.2 ≤ best.2) →
      -- Even simpler direct invariant on `seen`!
      True := fun _ _ _ _ => trivial
  have hfold : ∀ (xs : List (Locus × Rat)) (seen : List (Locus × Rat)) (best : Locus × Rat),
      best ∈ seen →
      (∀ q ∈ seen, q.2 ≤ best.2) →
      let res := xs.foldl (fun (b : Locus × Rat) cur => if b.2 < cur.2 then cur else b) best
      res ∈ (seen ++ xs) ∧ ∀ q ∈ (seen ++ xs), q.2 ≤ res.2 := by
    intro xs
    induction xs with
    | nil =>
      intro seen best hbm hmax
      simp only [List.foldl_nil, List.append_nil]
      exact ⟨hbm, hmax⟩
    | cons cur rest ih =>
      intro seen best hbm hmax
      simp only [List.foldl_cons]
      have h_assoc : seen ++ (cur :: rest) = (seen ++ [cur]) ++ rest := by simp
      rw [h_assoc]
      by_cases hlt : best.2 < cur.2
      · simp only [hlt, ↓reduceIte]
        apply ih (seen ++ [cur]) cur
        · exact List.mem_append_right _ (List.Mem.head _)
        · intro q hq
          rw [List.mem_append, List.mem_singleton] at hq
          cases hq with
          | inl hs => exact Rat.le_trans (hmax q hs) (Rat.le_of_lt hlt)
          | inr hc => rw [hc]; exact Rat.le_refl
      · simp only [hlt, ↓reduceIte]
        have hge : cur.2 ≤ best.2 := Rat.not_lt.mp hlt
        apply ih (seen ++ [cur]) best
        · exact List.mem_append_left _ hbm
        · intro q hq
          rw [List.mem_append, List.mem_singleton] at hq
          cases hq with
          | inl hs => exact hmax q hs
          | inr hc => rw [hc]; exact hge
  have hres := hfold ps [p0] p0 (List.Mem.head _) (fun q hq => by
    simp only [List.mem_singleton] at hq; rw [hq]; exact Rat.le_refl)
  simp only [List.singleton_append] at hres
  let final := ps.foldl (fun (b : Locus × Rat) cur => if b.2 < cur.2 then cur else b) p0
  exact ⟨final.2, by simpa [final] using hres.1, by simpa [final] using hres.2⟩

/-- Conceptual boundary interface coupling the pure OGMR Core to an arbitrary Target World $W$
and context space `Locus` ($x$). The Core never exposes graph topology, pattern instance IDs,
or node IDs to the Adapter; every world interaction is determined solely by
`(direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`.

- **Irreversible Transfers**: permanent world effects (e.g., energy expenditure, damage, impulse)
  occur during `stepChannel` proportional to absorbed measure.
- **Paired Reversible Modulations**: ongoing state effects (e.g., barriers, buffs, fields) apply
  their modulation on `openChannel` / `stepChannel` and cleanly revert it upon guaranteed `closeChannel`
  delivery (whether closed by `DEPLETED`, `BY_WORLD`, or `CANCELLED`).
- **Irrefusable Terminal Dissipation**: channels with `conceptId = none` (`OUT(NONE)`) represent
  unhandled measure returning to the environment (heat, waste, overflow, refunds); the Adapter
  observes and realizes the effect according to `locus`, but cannot refuse or delay delivery. -/
@[ogmr_spec runtimeAdapter 20 "Conceptual World-Adapter Boundary and Graph Orthogonality"]
structure Adapter (nM nC : Nat) (W Locus : Type) where
  openChannel  : W → ChannelOpenInfo nM nC Locus → W × OpenReply Locus
  stepChannel  : W → ChannelStepInfo nM nC Locus → W × StepReply Locus
  closeChannel : W → ChannelCloseInfo nM nC Locus → W
  mergeLoci    : W → List (Locus × Rat) → W × Locus
  onDiagnostic : W → Diagnostic → W := fun w _ => w

/-! ## Layer-2 Formal Adapter Contract Predicates -/

/-- When multiple measure streams merge into a shared scalar pool (a thresholded `.lif` accumulator,
a finite-bandwidth internal pipe, or an active continuous `OUT` channel), the Core invokes the
Adapter's $N$-ary barycenter operator `mergeLoci` with raw positive scalar measure weights
$\{(x_i, w_i)\}_{i=1}^N$.

Well-behaved Adapters should satisfy two convex-space laws:
1. **Permutation Symmetry (`SymmetricMergeLoci`)**: the merged locus is invariant under any
   reordering of incoming branches;
2. **Positive 1-Homogeneity (`ScaleInvariantMergeLoci`)**: scaling all weights by any $\lambda > 0$
   leaves the merged locus unchanged.

When no custom `mergeLoci` callback is provided, the Core uses `maxWeightLocus` (selecting the
branch with maximum weight, breaking ties deterministically), which is itself provably invariant
under positive weight scaling. -/
@[ogmr_spec runtimeAdapter 30 "Convex Context Locus Space and Barycenter Laws"]
def SymmetricMergeLoci {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) : Prop :=
  ∀ (w : W) (xs ys : List (Locus × Rat)), List.Perm xs ys → adp.mergeLoci w xs = adp.mergeLoci w ys

/-- Barycenter positive 1-homogeneity: scaling all weights by `λ > 0` leaves the merged `Locus` invariant. -/
def ScaleInvariantMergeLoci {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) : Prop :=
  ∀ (w : W) (lam : Rat), (0 : Rat) < lam → ∀ (xs : List (Locus × Rat)),
    adp.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp.mergeLoci w xs

private def scaleBwAdapter (lam : Rat) : Bandwidth Rat → Bandwidth Rat
  | .infinite => .infinite
  | .finite b => .finite (lam * b)

/-- Concepts that do not bind a specific measure (`measure = none`) may be instantiated on nodes
carrying arbitrary user-defined measures and units. To preserve physical consistency across unit
rescalings ($m \mapsto \lambda m$, $\lambda > 0$), any Adapter implementing an unbound concept MUST
treat it as a **dimensionless / positively 1-homogeneous operator**:

- `openChannel` returns effective bandwidth $0$, $+\infty$, or a multiple of `topologyBandwidth`
  that scales linearly with $\lambda$;
- `stepChannel` returns consumption $0$ or a fraction of `budget` that scales linearly with $\lambda$;
- `matchList` gains and locus/close decisions remain invariant under $\lambda$-scaling. -/
@[ogmr_spec runtimeAdapter 40 "Dimensional Soundness of Unbound Concepts"]
def DimensionallySoundUnbound {nM nC : Nat} {W Locus : Type}
    (concepts : Fin nC → Option (Fin nM)) (adp : Adapter nM nC W Locus) : Prop :=
  ∀ (c : Fin nC), concepts c = none → ∀ (lam : Rat), (0 : Rat) < lam →
    (∀ (w : W) (info : ChannelOpenInfo nM nC Locus), info.conceptId = some c →
      let (w1, r1) := adp.openChannel w info
      let (w2, r2) := adp.openChannel w { info with topologyBandwidth := scaleBwAdapter lam info.topologyBandwidth }
      w2 = w1 ∧ r2.effectiveB = scaleBwAdapter lam r1.effectiveB ∧
      r2.newLocus = r1.newLocus ∧ r2.shouldClose = r1.shouldClose) ∧
    (∀ (w : W) (info : ChannelStepInfo nM nC Locus), info.conceptId = some c →
      let (w1, r1) := adp.stepChannel w info
      let (w2, r2) := adp.stepChannel w { info with budget := scaleBwAdapter lam info.budget }
      w2 = w1 ∧ r2.amount = lam * r1.amount ∧
      r2.newLocus = r1.newLocus ∧
      r2.matchList.map (fun m => (m.hitLocus, m.gain)) = r1.matchList.map (fun m => (m.hitLocus, m.gain)) ∧
      r2.shouldClose = r1.shouldClose)

theorem maxWeightLocus_scale_invariant {Locus : Type} (fallback : Locus)
    (lam : Rat) (hlam : (0 : Rat) < lam) (xs : List (Locus × Rat)) :
    maxWeightLocus fallback (xs.map (fun p => (p.1, lam * p.2))) = maxWeightLocus fallback xs := by
  cases xs with
  | nil => rfl
  | cons p0 ps =>
    simp only [List.map_cons, maxWeightLocus]
    have hfold : ∀ (rest : List (Locus × Rat)) (best : Locus × Rat),
        (rest.map (fun p => (p.1, lam * p.2))).foldl
          (fun (b : Locus × Rat) cur => if b.2 < cur.2 then cur else b) (best.1, lam * best.2) =
        (let r := rest.foldl (fun (b : Locus × Rat) cur => if b.2 < cur.2 then cur else b) best
         (r.1, lam * r.2)) := by
      intro rest; induction rest with
      | nil => intro _; rfl
      | cons cur rs ih =>
        intro best; simp only [List.map_cons, List.foldl_cons]
        have hlt_iff : (lam * best.2 < lam * cur.2) ↔ (best.2 < cur.2) := by
          constructor
          · intro h
            by_cases hbc : best.2 < cur.2
            · exact hbc
            · have hle : cur.2 ≤ best.2 := Rat.not_lt.mp hbc
              have hmle : lam * cur.2 ≤ lam * best.2 :=
                mul_le_mul_of_nonneg_left (α := Rat) hle (Rat.le_of_lt hlam)
              exact False.elim (Rat.not_lt.mpr hmle h)
          · intro h
            have hdiff : (0 : Rat) < cur.2 - best.2 := by
              have hle : (0 : Rat) ≤ cur.2 - best.2 := sub_nonneg_of_le (α := Rat) (Rat.le_of_lt h)
              exact Rat.lt_iff_le_and_ne.mpr ⟨hle, fun heq => by
                have : cur.2 = best.2 := by
                  have h1 := congrArg (· + best.2) heq.symm
                  simp only [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
                  exact h1
                exact Rat.ne_of_lt h this.symm⟩
            have hprod := OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt hlam, Rat.ne_of_lt hlam⟩ ⟨Rat.le_of_lt hdiff, Rat.ne_of_lt hdiff⟩
            have hpos : (0 : Rat) < lam * (cur.2 - best.2) := Rat.lt_iff_le_and_ne.mpr hprod
            have hexp : lam * (cur.2 - best.2) = lam * cur.2 - lam * best.2 := by
              rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
            rw [hexp] at hpos
            by_cases hm : lam * best.2 < lam * cur.2
            · exact hm
            · have hle : lam * cur.2 ≤ lam * best.2 := Rat.not_lt.mp hm
              have hnonpos : lam * cur.2 - lam * best.2 ≤ 0 := by
                have h2 : lam * cur.2 + -(lam * best.2) ≤ lam * best.2 + -(lam * best.2) :=
                  add_le_add (α := Rat) hle (Rat.le_refl (a := -(lam * best.2)))
                rw [Rat.add_neg_cancel] at h2
                rwa [Rat.sub_eq_add_neg]
              exact False.elim (Rat.not_lt.mpr hnonpos hpos)
        by_cases h : best.2 < cur.2
        · have hm : lam * best.2 < lam * cur.2 := hlt_iff.mpr h
          simp only [h, hm, ↓reduceIte]
          exact ih cur
        · have hm : ¬ (lam * best.2 < lam * cur.2) := fun hh => h (hlt_iff.mp hh)
          simp only [h, hm, ↓reduceIte]
          exact ih best
    rw [hfold ps p0]


/-! ## Continuous World Adapter Semigroup Coupling -/

section ContinuousWorldCoupling
open scoped FieldOps
variable {α : Type} [F : LinearOrderedField α]

private theorem zipWith_add_map_mul (gains : List α) (r₁ r₂ : α) :
    List.zipWith (· ⊞ ·) (gains.map (fun g => g ⊠ r₁)) (gains.map (fun g => g ⊠ r₂)) =
    gains.map (fun g => g ⊠ (r₁ ⊞ r₂)) := by
  induction gains with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih, F.mul_add]


/-! ## 3. P1 Continuous Adapter + Core 3-Exit Substep Invariance (ARBITRARY `gains : List α`!) -/

/-- Under Option P1 (`closing = false` seals `q_after`), coupling ANY rate-homogeneous continuous
    Adapter (`consumed = c_ratio * budget`, **ARBITRARY** `gains : List α`!) to an open
    Skorokhod channel (`Q0 ≥ 0`, continuous inflow `I ≥ 0`, finite bandwidth `b ≥ 0`) across ANY
    step split `dt₁ + dt₂` produces:
    1. IDENTICAL cumulative `FLOW`,
    2. IDENTICAL cumulative `consumed`,
    3. IDENTICAL per-target `MATCH` vector (`List.zipWith (·+·)`) AND total `sumList mu_matches`,
    4. IDENTICAL cumulative `REST`,
    5. IDENTICAL final buffer `q_next`! -/
theorem theorem_continuous_adapter_substep_invariance
    (Q0 I b dt₁ dt₂ w_flow c_ratio : α) (gains : List α)
    (hQ0 : 𝟘 ≼ Q0) (hI : 𝟘 ≼ I) (hb : 𝟘 ≼ b) (h1 : 𝟘 ≼ dt₁) (h2 : 𝟘 ≼ dt₂) :
    let Q1in := Q0 ⊞ (I ⊠ dt₁)
    let dq1  := sliceQty Q1in dt₁ (.finite b)
    let c1   := c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq1)
    let out1 := channelStep Q1in dt₁ w_flow c1 gains (.finite b) false
    let Q2in := out1.q_next ⊞ (I ⊠ dt₂)
    let dq2  := sliceQty Q2in dt₂ (.finite b)
    let c2   := c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq2)
    let out2 := channelStep Q2in dt₂ w_flow c2 gains (.finite b) false
    let QTin := Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))
    let dqT  := sliceQty QTin (dt₁ ⊞ dt₂) (.finite b)
    let cT   := c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dqT)
    let outT := channelStep QTin (dt₁ ⊞ dt₂) w_flow cT gains (.finite b) false
    (out1.mu_flow ⊞ out2.mu_flow = outT.mu_flow) ∧
    (c1 ⊞ c2 = cT) ∧
    (List.zipWith (· ⊞ ·) out1.mu_matches out2.mu_matches = outT.mu_matches) ∧
    (sumList out1.mu_matches ⊞ sumList out2.mu_matches = sumList outT.mu_matches) ∧
    (out1.mu_rest ⊞ out2.mu_rest = outT.mu_rest) ∧
    (out2.q_next = outT.q_next) := by
  have hsk := (OGMR.Theory.bridge_skorokhod_refill_then_slice_exact Q0 I b dt₁ dt₂ hQ0 hI hb h1 h2).2.2
  rcases hsk with ⟨hdq_sum, hq_eq⟩
  have hq1_eq : (channelStep (Q0 ⊞ (I ⊠ dt₁)) dt₁ w_flow
                  (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)))
                  gains (.finite b) false).q_next =
                (Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b) := by
    simp only [channelStep, Bool.false_eq_true, ↓reduceIte]
  have hr_factor : ∀ (x : α), ((𝟙 ⊟ w_flow) ⊠ x) ⊟ (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ x)) =
                              (𝟙 ⊟ c_ratio) ⊠ ((𝟙 ⊟ w_flow) ⊠ x) := fun x => by
    rw [sub_mul (𝟙 : α) c_ratio ((𝟙 ⊟ w_flow) ⊠ x), F.one_mul]
  let dq1 := sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)
  let q1  := (Q0 ⊞ (I ⊠ dt₁)) ⊟ dq1
  let dq2 := sliceQty (q1 ⊞ (I ⊠ dt₂)) dt₂ (.finite b)
  let dqT := sliceQty (Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) (dt₁ ⊞ dt₂) (.finite b)
  have hr_sum :
      (((𝟙 ⊟ w_flow) ⊠ dq1) ⊟ (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq1))) ⊞
      (((𝟙 ⊟ w_flow) ⊠ dq2) ⊟ (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq2))) =
      (((𝟙 ⊟ w_flow) ⊠ dqT) ⊟ (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dqT))) := by
    rw [hr_factor, hr_factor, hr_factor, ← F.mul_add, ← F.mul_add, hdq_sum]
  dsimp only
  rw [hq1_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [channelStep]; rw [← F.mul_add, hdq_sum]
  · rw [← F.mul_add, ← F.mul_add, hdq_sum]
  · simp only [channelStep, Bool.false_eq_true, ↓reduceIte]
    rw [zipWith_add_map_mul, hr_sum]
  · simp only [channelStep, Bool.false_eq_true, ↓reduceIte]
    rw [sumList_map_mul, sumList_map_mul, sumList_map_mul, ← F.mul_add, hr_sum]
  · simp only [channelStep, Bool.false_eq_true, ↓reduceIte]
    rw [← F.mul_add, hr_sum]
  · simp only [channelStep, Bool.false_eq_true, ↓reduceIte]
    exact hq_eq

/-! ## 4. Coupled Continuous World Adapter ⋈ Channel ⋈ Core Semigroup Theorem -/

/-- Abstract Continuous World Adapter over ANY world state space `W` and field `α`:
    evolves `W` via a continuous 2-parameter semigroup flow `stepW dt consumed w`
    (representing coupled physical time evolution + absorbed measure integral) while
    reporting stationary continuous consumption fraction `c_ratio ∈ [0, 1]` and
    arbitrary match gains `gains` (`∑ gains ≤ 1`). -/
structure ContinuousWorldAdapter (W α : Type) [LinearOrderedField α] where
  stepW     : α → α → W → W
  stepW_add : ∀ dt₁ dt₂ c₁ c₂ w,
    𝟘 ≼ dt₁ → 𝟘 ≼ dt₂ → 𝟘 ≼ c₁ → 𝟘 ≼ c₂ →
    stepW (dt₁ ⊞ dt₂) (c₁ ⊞ c₂) w = stepW dt₂ c₂ (stepW dt₁ c₁ w)
  c_ratio   : α
  gains     : List α
  hc0       : 𝟘 ≼ c_ratio
  hc1       : c_ratio ≼ 𝟙
  hg0       : ∀ g ∈ gains, 𝟘 ≼ g
  hG1       : sumList gains ≼ 𝟙

/-- One coupled open-channel tick (`Refill → P1 ChannelStep → ContinuousWorldAdapter.stepW`). -/
def coupledContinuousStep {W : Type} (adp : ContinuousWorldAdapter W α)
    (I b w_flow : α) (dt : α) (st : W × α) : W × ChannelStepOut α × α :=
  let (w, q0) := st
  let qIn := q0 ⊞ (I ⊠ dt)
  let dq := sliceQty qIn dt (.finite b)
  let c := adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq)
  let out := channelStep qIn dt w_flow c adp.gains (.finite b) false
  let w' := adp.stepW dt c w
  (w', out, c)

/-- When an arbitrary continuous Target World $W$ evolves via a two-parameter semigroup flow
$\text{step}_W(\Delta\tau_1 + \Delta\tau_2, c_1 + c_2, w) = \text{step}_W(\Delta\tau_2, c_2, \text{step}_W(\Delta\tau_1, c_1, w))$
coupled to an open bandwidth-sealed channel with stationary consumption fraction $c_{\text{ratio}} \in [0, 1]$
and arbitrary normalized match gains, splitting any interval $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$
yields:

1. Identical final world state ($w_2 = w_T$) and identical final channel buffer ($q_2 = q_T$);
2. Identical cumulative `FLOW`, consumed measure, per-target `MATCH` vector, and `REST`;
3. Strict per-substep bandwidth compliance ($\le b \cdot \Delta\tau_i$) and exact open-system conservation. -/
@[ogmr_spec runtimeAdapter 50 "Coupled Continuous World Semigroup Invariance"]
theorem theorem_coupled_continuous_system_invariance {W : Type}
    (adp : ContinuousWorldAdapter W α)
    (w0 : W) (Q0 I b w_flow dt₁ dt₂ : α)
    (hQ0 : 𝟘 ≼ Q0) (hI : 𝟘 ≼ I) (hb : 𝟘 ≼ b)
    (_hw0 : 𝟘 ≼ w_flow) (hw1 : w_flow ≼ 𝟙)
    (h1 : 𝟘 ≼ dt₁) (h2 : 𝟘 ≼ dt₂) :
    let r1 := coupledContinuousStep adp I b w_flow dt₁ (w0, Q0)
    let r2 := coupledContinuousStep adp I b w_flow dt₂ (r1.1, r1.2.1.q_next)
    let rT := coupledContinuousStep adp I b w_flow (dt₁ ⊞ dt₂) (w0, Q0)
    (r2.1 = rT.1) ∧
    (r2.2.1.q_next = rT.2.1.q_next) ∧
    (r1.2.1.mu_flow ⊞ r2.2.1.mu_flow = rT.2.1.mu_flow) ∧
    (r1.2.2 ⊞ r2.2.2 = rT.2.2) ∧
    (List.zipWith (· ⊞ ·) r1.2.1.mu_matches r2.2.1.mu_matches = rT.2.1.mu_matches) ∧
    (r1.2.1.mu_rest ⊞ r2.2.1.mu_rest = rT.2.1.mu_rest) ∧
    ((((r1.2.1.mu_flow ⊞ r1.2.2) ⊞ sumList r1.2.1.mu_matches) ⊞ r1.2.1.mu_rest) ≼ b ⊠ dt₁) ∧
    ((((r2.2.1.mu_flow ⊞ r2.2.2) ⊞ sumList r2.2.1.mu_matches) ⊞ r2.2.1.mu_rest) ≼ b ⊠ dt₂) ∧
    ((((rT.2.1.mu_flow ⊞ rT.2.2) ⊞ sumList rT.2.1.mu_matches) ⊞ rT.2.1.mu_rest) ⊞ rT.2.1.q_next =
      Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) := by
  have hinv := theorem_continuous_adapter_substep_invariance Q0 I b dt₁ dt₂ w_flow adp.c_ratio adp.gains hQ0 hI hb h1 h2
  dsimp only at hinv
  rcases hinv with ⟨hflow, hc_sum, hmatch_zip, _hmatch_sum, hrest, hq_eq⟩
  have h1mw : 𝟘 ≼ 𝟙 ⊟ w_flow := sub_nonneg_of_le hw1
  have hQ1in0 : 𝟘 ≼ Q0 ⊞ (I ⊠ dt₁) := by
    have := add_le_add hQ0 (F.mul_nonneg hI h1)
    rwa [F.zero_add] at this
  have hdq1_0 : 𝟘 ≼ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b) :=
    le_fmin hQ1in0 (F.mul_nonneg hb h1)
  have hc1_0 : 𝟘 ≼ adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)) :=
    F.mul_nonneg adp.hc0 (F.mul_nonneg h1mw hdq1_0)
  have hq1_0 : 𝟘 ≼ (Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b) :=
    sub_nonneg_of_le (fmin_le_left (Q0 ⊞ (I ⊠ dt₁)) (b ⊠ dt₁))
  have hq1_eq : (channelStep (Q0 ⊞ (I ⊠ dt₁)) dt₁ w_flow
                  (adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)))
                  adp.gains (.finite b) false).q_next =
                (Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b) := by
    simp only [channelStep, Bool.false_eq_true, ↓reduceIte]
  have hQ2in0 : 𝟘 ≼ ((Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)) ⊞ (I ⊠ dt₂) := by
    have := add_le_add hq1_0 (F.mul_nonneg hI h2)
    rwa [F.zero_add] at this
  have hdq2_0 : 𝟘 ≼ sliceQty (((Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)) ⊞ (I ⊠ dt₂)) dt₂ (.finite b) :=
    le_fmin hQ2in0 (F.mul_nonneg hb h2)
  have hc2_0 : 𝟘 ≼ adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠
      sliceQty (((Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)) ⊞ (I ⊠ dt₂)) dt₂ (.finite b)) :=
    F.mul_nonneg adp.hc0 (F.mul_nonneg h1mw hdq2_0)
  dsimp only [coupledContinuousStep]
  refine ⟨?_, hq_eq, hflow, hc_sum, hmatch_zip, hrest, ?_, ?_, ?_⟩
  · rw [← hc_sum]
    have hstep := adp.stepW_add dt₁ dt₂
      (adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)))
      (adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty ((channelStep (Q0 ⊞ (I ⊠ dt₁)) dt₁ w_flow
        (adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)))
        adp.gains (.finite b) false).q_next ⊞ (I ⊠ dt₂)) dt₂ (.finite b)))
      w0 h1 h2 hc1_0 (by rw [hq1_eq]; exact hc2_0)
    exact hstep.symm
  · exact (theorem1_open_bandwidth_cap (Q0 ⊞ (I ⊠ dt₁)) dt₁ w_flow _ b adp.gains).2.1
  · exact (theorem1_open_bandwidth_cap _ dt₂ w_flow _ b adp.gains).2.1
  · exact theorem1_conservation (Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) (dt₁ ⊞ dt₂) w_flow _ adp.gains (.finite b) false


end ContinuousWorldCoupling

end OGMR
