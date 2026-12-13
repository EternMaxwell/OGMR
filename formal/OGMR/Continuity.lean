import OGMR.Field
import OGMR.Channel
import OGMR.SpecAttr

/-!
  # OGMR.Continuity — Continuous Channel, Continuous World Adapter & LIF Semigroup Theorems (P1)

  Proves that under Option P1 (Core-Enforced Bandwidth-Sealed `q_after`), the coupled
  **Continuous Inflow ⋈ Continuous Channel ⋈ Continuous World Adapter ⋈ Continuous Core**
  system is strictly time-step-invariant (`dTau = dt₁ + dt₂`) with ZERO trust placed in the Adapter:

  1. `theorem_skorokhod_substep_invariance`:
     Exact isolated Skorokhod channel semigroup (`dq₁ + dq₂ = dq_T`, `q₂ = q_T`).
  2. `theorem_open_queue_semigroup_invariance`:
     Exact open-system Refill-Then-Slice Skorokhod queue semigroup for **ALL** `Q₀ ≥ 0`,
     **ALL** constant inflow rates `I ≥ 0`, **ALL** finite bandwidths `b ≥ 0`, and **ALL** splits `dt₁ + dt₂`
     (both saturated `I ≥ b` AND draining `I < b`!).
  3. `theorem_continuous_adapter_substep_invariance`:
     Under P1, for **ARBITRARY** `gains : List α` (`G ∈ [0, 1]`, any number of continuous `MATCH` branches!),
     **ALL** `Q₀ ≥ 0`, `I ≥ 0`, `b ≥ 0`, `w_flow`, `c_ratio`, splitting `dt₁ + dt₂` produces
     **IDENTICAL** cumulative `FLOW`, `consumed`, **per-target `MATCH` vector** (`zipWith (·+·)`),
     `sumList mu_matches`, `REST`, and final buffer `q_next`!
  4. `theorem_coupled_continuous_system_invariance`:
     Abstract **ContinuousWorldAdapter** coupling an arbitrary continuous world state `W`
     (with 2-parameter semigroup flow `stepW (dt₁ + dt₂) (c₁ + c₂) w = stepW dt₂ c₂ (stepW dt₁ c₁ w)`)
     to an open Skorokhod channel + P1 Core: proves IDENTICAL final world state `w₂ = w_T`,
     IDENTICAL final buffer `q₂ = q_T`, IDENTICAL cumulative outputs, STRICT per-substep bandwidth
     caps `≤ b * dt`, and EXACT total open-system conservation!
  5. `theorem_collision_step_discretization_bound`:
     On a discrete collision close step (`closing = true, g = 1`), `0 ≤ P - q_after ≤ (1 - w_flow) * b * dt` (`O(dt) → 0`).
  6. `theorem_lif_semigroup_invariance` & `theorem_lif_n2_substep_conservation`:
     Exact continuous LIF ODE semigroup invariance and N2 exact event-splitting conservation.
-/

namespace OGMR.Continuity
open OGMR
open scoped FieldOps

section ContinuousTheorems

variable {α : Type} [F : LinearOrderedField α]

/-! ## Helper: Exact List Zip-Add Distribution for `gains.map (· * r)` -/

private theorem zipWith_add_map_mul (gains : List α) (r₁ r₂ : α) :
    List.zipWith (· ⊞ ·) (gains.map (fun g => g ⊠ r₁)) (gains.map (fun g => g ⊠ r₂)) =
    gains.map (fun g => g ⊠ (r₁ ⊞ r₂)) := by
  induction gains with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih, F.mul_add]

private theorem sub_sub_eq_sub_add (x y z : α) : (x ⊟ y) ⊟ z = x ⊟ (y ⊞ z) := by
  have hadd : ((x ⊟ y) ⊟ z) ⊞ (y ⊞ z) = (x ⊟ (y ⊞ z)) ⊞ (y ⊞ z) := by
    rw [sub_add_cancel, F.add_comm y z, ← F.add_assoc, sub_add_cancel, sub_add_cancel]
  rw [F.add_comm _ (y ⊞ z), F.add_comm (x ⊟ (y ⊞ z)) (y ⊞ z)] at hadd
  exact add_left_cancel hadd

/-! ## 1. Isolated Skorokhod Continuous Channel Substep Invariance (`dt₁ + dt₂`) -/

theorem theorem_skorokhod_substep_invariance (Q b dt₁ dt₂ : α)
    (_hQ : 𝟘 ≼ Q) (hb : 𝟘 ≼ b) (_h1 : 𝟘 ≼ dt₁) (h2 : 𝟘 ≼ dt₂) :
    let dq1 := sliceQty Q dt₁ (.finite b)
    let q1  := Q ⊟ dq1
    let dq2 := sliceQty q1 dt₂ (.finite b)
    let q2  := q1 ⊟ dq2
    let dqTot := sliceQty Q (dt₁ ⊞ dt₂) (.finite b)
    (dq1 ⊞ dq2 = dqTot) ∧ (q2 = Q ⊟ dqTot) := by
  dsimp only [sliceQty]
  have hbd2 : 𝟘 ≼ b ⊠ dt₂ := F.mul_nonneg hb h2
  have hsum : b ⊠ (dt₁ ⊞ dt₂) = (b ⊠ dt₁) ⊞ (b ⊠ dt₂) := F.mul_add b dt₁ dt₂
  have hmain : fmin Q (b ⊠ dt₁) ⊞ fmin (Q ⊟ fmin Q (b ⊠ dt₁)) (b ⊠ dt₂) = fmin Q (b ⊠ (dt₁ ⊞ dt₂)) := by
    cases F.le_total Q (b ⊠ dt₁) with
    | inl hQle1 =>
      have hQleTot : Q ≼ b ⊠ (dt₁ ⊞ dt₂) := by
        rw [hsum]
        have := add_le_add hQle1 hbd2
        rwa [add_zero] at this
      rw [fmin_eq_left hQle1, sub_self, fmin_eq_left hbd2, add_zero, fmin_eq_left hQleTot]
    | inr h1leQ =>
      rw [fmin_eq_right h1leQ]
      cases F.le_total (Q ⊟ (b ⊠ dt₁)) (b ⊠ dt₂) with
      | inl hremLe2 =>
        have hQleTot : Q ≼ b ⊠ (dt₁ ⊞ dt₂) := by
          rw [hsum]
          have := add_le_add_right (b ⊠ dt₁) hremLe2
          rwa [sub_add_cancel, F.add_comm (b ⊠ dt₂)] at this
        rw [fmin_eq_left hremLe2, F.add_comm (b ⊠ dt₁), sub_add_cancel, fmin_eq_left hQleTot]
      | inr h2leRem =>
        have hTotLeQ : b ⊠ (dt₁ ⊞ dt₂) ≼ Q := by
          rw [hsum]
          have := add_le_add_right (b ⊠ dt₁) h2leRem
          rwa [sub_add_cancel, F.add_comm (b ⊠ dt₂)] at this
        rw [fmin_eq_right h2leRem, fmin_eq_right hTotLeQ, hsum]
  refine ⟨hmain, ?_⟩
  rw [sub_sub_eq_sub_add, hmain]

/-! ## 2. Open-System Refill-Then-Slice Skorokhod Queue Semigroup (ALL `Q₀, I, b ≥ 0`) -/

/-- For every continuously fed finite-bandwidth Skorokhod pipe (arbitrary initial buffer $Q_0 \ge 0$,
constant inflow rate $I \ge 0$, finite bandwidth $b \ge 0$, covering both saturated $I \ge b$ and
draining $I < b$ regimes), executing **Refill-Then-Slice** ($Q_{\text{in}} = Q + I \cdot \Delta\tau$,
$\Delta q = \min(Q_{\text{in}}, b \cdot \Delta\tau)$, $q' = Q_{\text{in}} - \Delta q$) across any
two-part subdivision $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ yields the **exact** same cumulative
emitted measure ($\Delta q_1 + \Delta q_2 = \Delta q_T$) and final buffer ($q_2 = q_T$) as a single
step of duration $\Delta\tau_1 + \Delta\tau_2$. -/
@[ogmr_spec coreDynamics 10 "Skorokhod Finite-Bandwidth Queue Semigroup"]
theorem theorem_open_queue_semigroup_invariance (Q0 I b dt₁ dt₂ : α)
    (hQ0 : 𝟘 ≼ Q0) (_hI : 𝟘 ≼ I) (_hb : 𝟘 ≼ b) (h1 : 𝟘 ≼ dt₁) (h2 : 𝟘 ≼ dt₂) :
    let Q1in  := Q0 ⊞ (I ⊠ dt₁)
    let dq1   := sliceQty Q1in dt₁ (.finite b)
    let q1    := Q1in ⊟ dq1
    let Q2in  := q1 ⊞ (I ⊠ dt₂)
    let dq2   := sliceQty Q2in dt₂ (.finite b)
    let q2    := Q2in ⊟ dq2
    let QTin  := Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))
    let dqTot := sliceQty QTin (dt₁ ⊞ dt₂) (.finite b)
    let qTot  := QTin ⊟ dqTot
    (dq1 ⊞ dq2 = dqTot) ∧ (q2 = qTot) := by
  dsimp only [sliceQty]
  have hI_sum : I ⊠ (dt₁ ⊞ dt₂) = (I ⊠ dt₁) ⊞ (I ⊠ dt₂) := F.mul_add I dt₁ dt₂
  have hb_sum : b ⊠ (dt₁ ⊞ dt₂) = (b ⊠ dt₁) ⊞ (b ⊠ dt₂) := F.mul_add b dt₁ dt₂
  have hmain :
      fmin (Q0 ⊞ (I ⊠ dt₁)) (b ⊠ dt₁) ⊞
      fmin (((Q0 ⊞ (I ⊠ dt₁)) ⊟ fmin (Q0 ⊞ (I ⊠ dt₁)) (b ⊠ dt₁)) ⊞ (I ⊠ dt₂)) (b ⊠ dt₂) =
      fmin (Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) (b ⊠ (dt₁ ⊞ dt₂)) := by
    cases F.le_total (Q0 ⊞ (I ⊠ dt₁)) (b ⊠ dt₁) with
    | inl h1le =>
      rw [fmin_eq_left h1le, sub_self, F.zero_add]
      -- Case 1: Q0 + I*dt₁ ≤ b*dt₁. Split on whether dt₁ = 0 or 0 < dt₁.
      cases LinearOrderedField.decEq dt₁ 𝟘 with
      | isTrue hdt1_0 =>
        subst hdt1_0
        rw [mul_zero, mul_zero, add_zero] at h1le
        have hQ0_0 : Q0 = 𝟘 := F.le_antisymm h1le hQ0
        rw [hQ0_0, mul_zero, add_zero, F.zero_add, F.zero_add, F.zero_add]
      | isFalse hdt1_ne =>
        have hdt1_pos : 𝟘 ≺ dt₁ := ⟨h1, fun he => hdt1_ne he.symm⟩
        have hI_le_bdt1 : I ⊠ dt₁ ≼ b ⊠ dt₁ := by
          have h0 : (𝟘 ⊞ (I ⊠ dt₁)) ≼ (Q0 ⊞ (I ⊠ dt₁)) := add_le_add_right (I ⊠ dt₁) hQ0
          rw [F.zero_add] at h0
          exact F.le_trans h0 h1le
        have hI_le_b : I ≼ b := le_of_mul_le_mul_right hI_le_bdt1 hdt1_pos
        have h2le : I ⊠ dt₂ ≼ b ⊠ dt₂ := mul_le_mul_of_nonneg_right hI_le_b h2
        have hTotle : Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂)) ≼ b ⊠ (dt₁ ⊞ dt₂) := by
          rw [hI_sum, hb_sum, ← F.add_assoc]
          exact add_le_add h1le h2le
        rw [fmin_eq_left h2le, fmin_eq_left hTotle, hI_sum, F.add_assoc]
    | inr h1ge =>
      rw [fmin_eq_right h1ge]
      have hrecomb : (b ⊠ dt₁) ⊞ (((Q0 ⊞ (I ⊠ dt₁)) ⊟ (b ⊠ dt₁)) ⊞ (I ⊠ dt₂)) =
                     Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂)) := by
        rw [← F.add_assoc, F.add_comm (b ⊠ dt₁), sub_add_cancel, hI_sum, F.add_assoc]
      cases F.le_total (((Q0 ⊞ (I ⊠ dt₁)) ⊟ (b ⊠ dt₁)) ⊞ (I ⊠ dt₂)) (b ⊠ dt₂) with
      | inl h2le =>
        have hTotle : Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂)) ≼ b ⊠ (dt₁ ⊞ dt₂) := by
          rw [← hrecomb, hb_sum]
          exact F.add_le_add_left (b ⊠ dt₁) h2le
        rw [fmin_eq_left h2le, fmin_eq_left hTotle, hrecomb]
      | inr h2ge =>
        have hTotge : b ⊠ (dt₁ ⊞ dt₂) ≼ Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂)) := by
          rw [← hrecomb, hb_sum]
          exact F.add_le_add_left (b ⊠ dt₁) h2ge
        rw [fmin_eq_right h2ge, fmin_eq_right hTotge, hb_sum]
  refine ⟨hmain, ?_⟩
  -- Prove q2 = QTin - dqTot from (dq1 + dq2) + q2 = QTin = dqTot + qTot!
  let dq1 := fmin (Q0 ⊞ (I ⊠ dt₁)) (b ⊠ dt₁)
  let q1  := (Q0 ⊞ (I ⊠ dt₁)) ⊟ dq1
  let dq2 := fmin (q1 ⊞ (I ⊠ dt₂)) (b ⊠ dt₂)
  let q2  := (q1 ⊞ (I ⊠ dt₂)) ⊟ dq2
  let dqT := fmin (Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) (b ⊠ (dt₁ ⊞ dt₂))
  change q2 = (Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) ⊟ dqT
  have hbal : (dq1 ⊞ dq2) ⊞ q2 = dqT ⊞ ((Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) ⊟ dqT) := by
    rw [F.add_comm dqT, sub_add_cancel]
    calc (dq1 ⊞ dq2) ⊞ q2
        = dq1 ⊞ (dq2 ⊞ q2) := F.add_assoc dq1 dq2 q2
      _ = dq1 ⊞ (q1 ⊞ (I ⊠ dt₂)) := by rw [F.add_comm dq2 q2, sub_add_cancel]
      _ = (dq1 ⊞ q1) ⊞ (I ⊠ dt₂) := (F.add_assoc dq1 q1 (I ⊠ dt₂)).symm
      _ = (Q0 ⊞ (I ⊠ dt₁)) ⊞ (I ⊠ dt₂) := by rw [F.add_comm dq1 q1, sub_add_cancel]
      _ = Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂)) := by rw [hI_sum, F.add_assoc]
  rw [hmain] at hbal
  exact add_left_cancel hbal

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
  have hsk := theorem_open_queue_semigroup_invariance Q0 I b dt₁ dt₂ hQ0 hI hb h1 h2
  dsimp only at hsk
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
@[ogmr_spec worldAdapter 40 "Coupled Continuous World Semigroup Invariance"]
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

/-! ## 5. Exact `O(dt)` Collision-Step Discretization Bound (Example 2A Convergence) -/

/-- When an open finite-bandwidth channel closes mid-flight upon an external collision event
(`closing = true`, $g = 1$), the excess measure released into the collision pool $P = r_{\text{slice}} + q_{\text{after}}$
above the instantaneous remaining buffer $q_{\text{after}}$ satisfies:

$$0 \le P - q_{\text{after}} \le (1 - W_{\text{flow}}) \cdot b \cdot \Delta\tau$$

guaranteeing $O(\Delta\tau) \to 0$ convergence to the continuous collision limit as $\Delta\tau \to 0$. -/
@[ogmr_spec couplingThreeExit 50 "Collision-Close Discretization Convergence"]
theorem theorem_collision_step_discretization_bound (Q b dt w_flow consumed : α)
    (_hQ : 𝟘 ≼ Q) (_hb : 𝟘 ≼ b) (_hdt : 𝟘 ≼ dt)
    (hw1 : w_flow ≼ 𝟙) (hc0 : 𝟘 ≼ consumed)
    (hcb : consumed ≼ (𝟙 ⊟ w_flow) ⊠ sliceQty Q dt (.finite b)) :
    let out := channelStep Q dt w_flow consumed [𝟙] (.finite b) true
    let P := out.r_slice ⊞ out.q_after
    (𝟘 ≼ P ⊟ out.q_after) ∧ (P ⊟ out.q_after ≼ (𝟙 ⊟ w_flow) ⊠ (b ⊠ dt)) := by
  dsimp only [channelStep]
  rw [add_sub_cancel]
  refine ⟨sub_nonneg_of_le hcb, ?_⟩
  have h1 : (((𝟙 ⊟ w_flow) ⊠ sliceQty Q dt (.finite b)) ⊟ consumed) ≼
            (𝟙 ⊟ w_flow) ⊠ sliceQty Q dt (.finite b) := by
    have hneg : ⊝consumed ≼ 𝟘 := by
      have h' := add_le_add_right (⊝consumed) hc0
      rwa [F.zero_add, F.add_neg_cancel] at h'
    have h' := F.add_le_add_left ((𝟙 ⊟ w_flow) ⊠ sliceQty Q dt (.finite b)) hneg
    rwa [add_zero, ← F.sub_eq_add_neg] at h'
  have h2 : sliceQty Q dt (.finite b) ≼ b ⊠ dt := fmin_le_right Q (b ⊠ dt)
  have h3 : (𝟙 ⊟ w_flow) ⊠ sliceQty Q dt (.finite b) ≼ (𝟙 ⊟ w_flow) ⊠ (b ⊠ dt) :=
    mul_le_mul_of_nonneg_left h2 (sub_nonneg_of_le hw1)
  exact F.le_trans h1 h3

/-! ## 6. Continuous LIF ODE Semigroup Invariance & N2 Exact Substep-Splitting Conservation -/

def lifNext (gamma I A alpha : α) : α :=
  (alpha ⊠ A) ⊞ (((𝟙 ⊟ alpha) ⊘ gamma) ⊠ I)

def lifLeak (gamma I A dt alpha : α) : α :=
  (A ⊞ (I ⊠ dt)) ⊟ lifNext gamma I A alpha

/-- Sub-threshold accumulator nodes with threshold $\Theta > 0$ and leak rate $\gamma \ge 0$ obey
the continuous Leaky Integrate-and-Fire (LIF) differential equation:

$$\frac{dA}{d\tau} = I - \gamma A, \qquad A(\Delta\tau) = \alpha(\gamma\Delta\tau)\,A(0) + \beta(\gamma\Delta\tau)\,I\,\Delta\tau$$

where $\alpha(x) = e^{-x}$ and $\beta(x) = \frac{1 - \alpha(x)}{x}$ (with $\alpha(0) = \beta(0) = 1$).
For any multiplicative decay factors $\alpha_1 \cdot \alpha_2 = \alpha_{1+2}$, the state update and
integrated leak satisfy exact semigroup invariance across $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$.
In `EXACT_SUBSTEP` mode, whenever continuous inflow causes $A(\tau)$ to cross $\Theta$ intra-step at
$\tau_0 \in [0, \Delta\tau]$, the engine splits the interval at $\tau_0$, emits the discrete pulse $\Theta$
with exact remaining duration $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$, and preserves exact
conservation across both sub-intervals. -/
@[ogmr_spec coreDynamics 30 "Continuous Leaky Integrate-and-Fire (LIF) Dynamics"]
theorem theorem_lif_semigroup_invariance (gamma I A0 dt₁ dt₂ a1 a2 : α) (_hgamma : gamma ≠ 𝟘) :
    let A1 := lifNext gamma I A0 a1
    let A2 := lifNext gamma I A1 a2
    let L1 := lifLeak gamma I A0 dt₁ a1
    let L2 := lifLeak gamma I A1 dt₂ a2
    let AT := lifNext gamma I A0 (a1 ⊠ a2)
    let LT := lifLeak gamma I A0 (dt₁ ⊞ dt₂) (a1 ⊠ a2)
    (A2 = AT) ∧ (L1 ⊞ L2 = LT) := by
  have hA : lifNext gamma I (lifNext gamma I A0 a1) a2 = lifNext gamma I A0 (a1 ⊠ a2) := by
    unfold lifNext fdiv
    rw [F.mul_add, ← F.mul_assoc a2 a1 A0, F.mul_comm a2 a1, F.add_assoc]
    congr 1
    calc a2 ⊠ (((𝟙 ⊟ a1) ⊠ LinearOrderedField.inv gamma) ⊠ I) ⊞ (((𝟙 ⊟ a2) ⊠ LinearOrderedField.inv gamma) ⊠ I)
        = ((a2 ⊠ (𝟙 ⊟ a1)) ⊠ LinearOrderedField.inv gamma) ⊠ I ⊞ (((𝟙 ⊟ a2) ⊠ LinearOrderedField.inv gamma) ⊠ I) := by
            rw [← F.mul_assoc a2, ← F.mul_assoc a2]
      _ = (((a2 ⊠ (𝟙 ⊟ a1)) ⊞ (𝟙 ⊟ a2)) ⊠ LinearOrderedField.inv gamma) ⊠ I := by
            rw [← add_mul, ← add_mul]
      _ = ((𝟙 ⊟ (a1 ⊠ a2)) ⊠ LinearOrderedField.inv gamma) ⊠ I := by
            congr 2
            rw [mul_sub, mul_one, F.mul_comm a2 a1]
            calc (a2 ⊟ (a1 ⊠ a2)) ⊞ (𝟙 ⊟ a2)
                = ((a2 ⊞ ⊝(a1 ⊠ a2)) ⊞ (𝟙 ⊞ ⊝a2)) := by rw [F.sub_eq_add_neg, F.sub_eq_add_neg]
              _ = ((a2 ⊞ ⊝a2) ⊞ (𝟙 ⊞ ⊝(a1 ⊠ a2))) := by
                    rw [F.add_assoc a2, ← F.add_assoc (⊝(a1 ⊠ a2)) 𝟙 (⊝a2),
                        F.add_comm (⊝(a1 ⊠ a2)) 𝟙, F.add_assoc 𝟙 (⊝(a1 ⊠ a2)) (⊝a2),
                        F.add_comm (⊝(a1 ⊠ a2)) (⊝a2), ← F.add_assoc 𝟙 (⊝a2),
                        F.add_comm 𝟙 (⊝a2), F.add_assoc (⊝a2) 𝟙 (⊝(a1 ⊠ a2)), ← F.add_assoc a2]
              _ = 𝟙 ⊟ (a1 ⊠ a2) := by
                    rw [F.add_neg_cancel, F.zero_add, ← F.sub_eq_add_neg]
  refine ⟨hA, ?_⟩
  unfold lifLeak
  rw [hA, F.mul_add]
  let A1 := lifNext gamma I A0 a1
  let AT := lifNext gamma I A0 (a1 ⊠ a2)
  have hadd : (((A0 ⊞ (I ⊠ dt₁)) ⊟ A1) ⊞ ((A1 ⊞ (I ⊠ dt₂)) ⊟ AT)) ⊞ AT =
              ((A0 ⊞ ((I ⊠ dt₁) ⊞ (I ⊠ dt₂))) ⊟ AT) ⊞ AT := by
    rw [sub_add_cancel, F.add_assoc, sub_add_cancel]
    calc ((A0 ⊞ (I ⊠ dt₁)) ⊟ A1) ⊞ (A1 ⊞ (I ⊠ dt₂))
        = (((A0 ⊞ (I ⊠ dt₁)) ⊟ A1) ⊞ A1) ⊞ (I ⊠ dt₂) := (F.add_assoc _ _ _).symm
      _ = (A0 ⊞ (I ⊠ dt₁)) ⊞ (I ⊠ dt₂) := by rw [sub_add_cancel]
      _ = A0 ⊞ ((I ⊠ dt₁) ⊞ (I ⊠ dt₂)) := F.add_assoc _ _ _
  rw [F.add_comm _ AT, F.add_comm ((A0 ⊞ ((I ⊠ dt₁) ⊞ (I ⊠ dt₂))) ⊟ AT) AT] at hadd
  exact add_left_cancel hadd

theorem theorem_lif_n2_substep_conservation (gamma I A0 Theta tau0 delta a1 a2 : α)
    (hcross : lifNext gamma I A0 a1 = Theta) :
    let leak1 := lifLeak gamma I A0 tau0 a1
    let Aend  := lifNext gamma I 𝟘 a2
    let leak2 := lifLeak gamma I 𝟘 delta a2
    ((leak1 ⊞ Theta) ⊞ leak2) ⊞ Aend = A0 ⊞ (I ⊠ (tau0 ⊞ delta)) := by
  dsimp only [lifLeak]
  rw [hcross, F.zero_add, F.add_assoc ((A0 ⊞ (I ⊠ tau0)) ⊟ Theta ⊞ Theta), sub_add_cancel,
      sub_add_cancel, F.mul_add, F.add_assoc]

end ContinuousTheorems
end OGMR.Continuity
