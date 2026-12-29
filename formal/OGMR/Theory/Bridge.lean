import OGMR.Theory.Field
import OGMR.Theory.Boundary
import OGMR.Theory.ContinuousFlow
import OGMR.Spec.Attr

/-!
  # OGMR.Theory.Bridge — Continuous-to-Discrete Exactness & Convergence Bridge

  Bridges OGMR's continuous-time core theory (`OGMR.Theory.ContinuousFlow`) to discrete tick
  simulation (`Δτ ≥ 0`) with machine-checked exactness and quantitative convergence bounds:

  1. `bridge_skorokhod_refill_then_slice_exact`:
     Discrete Refill-Then-Slice (`sliceQty (Q0 + I·Δτ) Δτ (.finite b)`) coincides **identically**
     with the unique Continuous Skorokhod Solution `(Φ*(Δτ), Q*(Δτ))` on constant inflow, and
     satisfies exact subdivision invariance across `Δτ = Δτ₁ + Δτ₂`;
  2. `bridge_skorokhod_nonconstant_inflow_bound`:
     For ANY non-constant continuous inflow with instantaneous rate in `[I_min, I_max]`, the
     discrete constant-rate approximation satisfies
     `0 ≤ Φ_disc(Δτ) - Φ_cont(Δτ) ≤ (I_max - I_min) · Δτ` (giving `O(Δτ²)` local / `O(Δτ)` global
     convergence for Lipschitz inflows);
  3. `bridge_lif_exact_semigroup`:
     Discrete LIF updates (`lifNext`, `lifLeak`) under `ExpSemigroup` match continuous LIF
     identically and satisfy exact subdivision invariance;
  4. `bridge_pade03_local_error_and_damping`:
     The exact-rational Padé `[0/3]` decay kernel `α(x) = 1 / (1 + x + x²/2 + x³/6)` satisfies
     the fourth-order local one-step error bound `0 ≤ α(x) - decay(x) ≤ x⁴ / 24` for ALL `x ≥ 0` and
     positive-real damping `0 < α(x) < 1 / (1 + x) < 1` for all `x > 0`;
  5. `bridge_collision_close_discretization_bound`:
     Discrete mid-flight collision closure satisfies `0 ≤ P - q_after ≤ (1 - W_flow) · b · Δτ`
     (`O(Δτ) → 0`).
-/

namespace OGMR.Theory
open OGMR
open scoped FieldOps

section DiscretizationBridge

variable {α : Type} [F : LinearOrderedField α]

/-! ## 1. Skorokhod Discrete Exactness & Subdivision Semigroup -/

/-- Over any linearly ordered field $\alpha$, let $Q_0 \ge 0$ be an initial buffer, $I \ge 0$ a
constant inflow rate, $b \ge 0$ a finite transport capacity, and
$\Delta\tau, \Delta\tau_1, \Delta\tau_2 \ge 0$ time increments. Define a discrete
Refill-Then-Slice step over duration $\Delta\tau$ from buffer $Q_0$ by
$\Delta q = \min(Q_0 + I\Delta\tau,\, b\Delta\tau)$ and $Q_1 = Q_0 + I\Delta\tau - \Delta q$.

1. **Single-step exactness**: the discrete discharge and post-step buffer match the unique
   Continuous Skorokhod Solution $(\Phi^*, Q^*)$ identically:
   $$\Delta q = \min(Q_0 + I\Delta\tau,\, b\Delta\tau) = \Phi^*(\Delta\tau), \qquad Q_1 = Q_0 + I\Delta\tau - \Delta q = Q^*(\Delta\tau).$$
2. **Subdivision invariance**: splitting a combined interval
   $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ into two consecutive Refill-Then-Slice steps
   produces the same cumulative outflow ($\Delta q_1 + \Delta q_2 = \Delta q_T$) and final buffer
   ($Q_2 = Q_T$) as a single combined step of duration $\Delta\tau$. -/
@[ogmr_unit theoryBridge 10 bridge_conduit "Exact Skorokhod Sampling and Inflow Convergence"]
theorem bridge_skorokhod_refill_then_slice_exact (Q0 I b dt₁ dt₂ : α)
    (hQ0 : 𝟘 ≼ Q0) (hI : 𝟘 ≼ I) (hb : 𝟘 ≼ b) (h1 : 𝟘 ≼ dt₁) (h2 : 𝟘 ≼ dt₂) :
    let Φc    := constSkorokhodOut Q0 I b hQ0 hI hb
    let Q1in  := Q0 ⊞ (I ⊠ dt₁)
    let dq1   := sliceQty Q1in dt₁ (.finite b)
    let q1    := Q1in ⊟ dq1
    let Q2in  := q1 ⊞ (I ⊠ dt₂)
    let dq2   := sliceQty Q2in dt₂ (.finite b)
    let q2    := Q2in ⊟ dq2
    let QTin  := Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))
    let dqTot := sliceQty QTin (dt₁ ⊞ dt₂) (.finite b)
    let qTot  := QTin ⊟ dqTot
    (dq1 = Φc.val dt₁) ∧
    (dqTot = Φc.val (dt₁ ⊞ dt₂)) ∧
    (dq1 ⊞ dq2 = dqTot) ∧
    (q2 = qTot) := by
  dsimp only [constSkorokhodOut, sliceQty]
  have hI_sum : I ⊠ (dt₁ ⊞ dt₂) = (I ⊠ dt₁) ⊞ (I ⊠ dt₂) := F.mul_add I dt₁ dt₂
  have hb_sum : b ⊠ (dt₁ ⊞ dt₂) = (b ⊠ dt₁) ⊞ (b ⊠ dt₂) := F.mul_add b dt₁ dt₂
  have hmain :
      fmin (Q0 ⊞ (I ⊠ dt₁)) (b ⊠ dt₁) ⊞
      fmin (((Q0 ⊞ (I ⊠ dt₁)) ⊟ fmin (Q0 ⊞ (I ⊠ dt₁)) (b ⊠ dt₁)) ⊞ (I ⊠ dt₂)) (b ⊠ dt₂) =
      fmin (Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) (b ⊠ (dt₁ ⊞ dt₂)) := by
    cases F.le_total (Q0 ⊞ (I ⊠ dt₁)) (b ⊠ dt₁) with
    | inl h1le =>
      rw [fmin_eq_left h1le, sub_self, F.zero_add]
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
  refine ⟨rfl, rfl, hmain, ?_⟩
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

/-! ## 2. Non-Constant Continuous Inflow Discretization Error Bound -/

/-- Over any linearly ordered field $\alpha$, let $Q_0 \ge 0$, finite capacity $b \ge 0$, time
increment $\Delta\tau \ge 0$, and rate bounds $I_{\min} \ge 0$ and $I_{\max} \in \alpha$ such
that a non-negative, non-decreasing cumulative inflow $A_{\text{in}}$ satisfies the envelope
$I_{\min}\,t \le A_{\text{in}}(t) \le I_{\max}\,t$ for all $t \in [0, \Delta\tau]$. For any
Continuous Skorokhod Solution $(Q, \Phi)$ with initial buffer $Q_0$, inflow $A_{\text{in}}$, and
capacity $b$, the discrete Refill-Then-Slice outflow estimator
$\Phi_{\text{disc}}(\Delta\tau) = \min(Q_0 + A_{\text{in}}(\Delta\tau),\, b\Delta\tau)$
satisfies:

$$0 \;\le\; \Phi_{\text{disc}}(\Delta\tau) - \Phi(\Delta\tau) \;\le\; (I_{\max} - I_{\min})\,\Delta\tau.$$

As the rate spread $I_{\max} - I_{\min} \to 0$, this one-step error vanishes faster than
$\Delta\tau$; when $I_{\min} = I_{\max}$, the error is zero. -/
@[ogmr_prop bridge_conduit 10 "Time-Varying Inflow Discretization Bound"]
theorem bridge_skorokhod_nonconstant_inflow_bound
    (Q0 b dt Imin Imax : α) (Ain : CumulativeFlux α)
    (Q : α → α) (Φ : CumulativeFlux α)
    (hQ0 : 𝟘 ≼ Q0) (hb : 𝟘 ≼ b) (hdt : 𝟘 ≼ dt) (hImin0 : 𝟘 ≼ Imin)
    (hIenv : ∀ {t : α}, 𝟘 ≼ t → t ≼ dt → (Imin ⊠ t ≼ Ain.val t) ∧ (Ain.val t ≼ Imax ⊠ t))
    (hsol : IsSkorokhodSolution Q0 Ain (.finite b) Q Φ) :
    let Φdisc := sliceQty (Q0 ⊞ Ain.val dt) dt (.finite b)
    (𝟘 ≼ Φdisc ⊟ Φ.val dt) ∧ (Φdisc ⊟ Φ.val dt ≼ (Imax ⊟ Imin) ⊠ dt) := by
  dsimp only [sliceQty]
  -- Upper bound: Φ(dt) ≤ Φdisc = min(Q0 + Ain(dt), b*dt)
  have hPhi_le_sup : Φ.val dt ≼ Q0 ⊞ Ain.val dt := skorokhod_outflow_le_supply hsol hdt
  have hPhi_le_bdt : Φ.val dt ≼ b ⊠ dt := by
    have hlip := hsol.rateBound.2 (F.le_refl 𝟘) hdt
    rw [hsol.rateBound.1, sub_zero, sub_zero] at hlip
    exact hlip
  have hPhi_le_disc : Φ.val dt ≼ fmin (Q0 ⊞ Ain.val dt) (b ⊠ dt) :=
    le_fmin hPhi_le_sup hPhi_le_bdt
  -- Lower bound: truncate const-rate-Imin Skorokhod outflow Ψmin at dt so only the local [0, dt] envelope is needed
  let Ψmin := constSkorokhodOut Q0 Imin b hQ0 hImin0 hb
  have hsolMin := continuous_skorokhod_const_inflow_closed_form Q0 Imin b hQ0 hImin0 hb
  let Ψtrunc : CumulativeFlux α :=
    { val := fun t => Ψmin.val (fmin t dt)
    , nonneg := fun ht => Ψmin.nonneg (le_fmin ht hdt)
    , mono := fun hs hst => Ψmin.mono (le_fmin hs hdt) (fmin_le_fmin hst (F.le_refl dt)) }
  have hrbTrunc : RateBounded Ψtrunc (.finite b) := by
    refine ⟨?_, ?_⟩
    · dsimp only [Ψtrunc]
      have h0 : fmin 𝟘 dt = 𝟘 := F.le_antisymm (fmin_le_left 𝟘 dt) (le_fmin (F.le_refl 𝟘) hdt)
      rw [h0]
      exact hsolMin.rateBound.1
    · intro s t hs hst
      dsimp only [Ψtrunc]
      have h1 := hsolMin.rateBound.2 (le_fmin hs hdt) (fmin_le_fmin hst (F.le_refl dt))
      have h2 : fmin t dt ⊟ fmin s dt ≼ t ⊟ s := fmin_sub_fmin_le hst
      exact F.le_trans h1 (mul_le_mul_of_nonneg_left h2 hb)
  have hΨtrunc_le_sup : ∀ {t : α}, 𝟘 ≼ t → Ψtrunc.val t ≼ Q0 ⊞ Ain.val t := by
    intro t ht
    dsimp only [Ψtrunc]
    let u := fmin t dt
    have hu0 : 𝟘 ≼ u := le_fmin ht hdt
    have hudt : u ≼ dt := fmin_le_right t dt
    have hut : u ≼ t := fmin_le_left t dt
    have h1 : Ψmin.val u ≼ Q0 ⊞ (Imin ⊠ u) := fmin_le_left _ _
    have h2 : Q0 ⊞ (Imin ⊠ u) ≼ Q0 ⊞ Ain.val u := F.add_le_add_left Q0 (hIenv hu0 hudt).1
    have h3 : Q0 ⊞ Ain.val u ≼ Q0 ⊞ Ain.val t := F.add_le_add_left Q0 (Ain.mono hu0 hut)
    exact F.le_trans (F.le_trans h1 h2) h3
  have hΨtrunc_le_Phi : Ψtrunc.val dt ≼ Φ.val dt := hsol.maximal Ψtrunc hrbTrunc hΨtrunc_le_sup hdt
  have hΨmin_le_Phi : Ψmin.val dt ≼ Φ.val dt := by
    have hdd : fmin dt dt = dt := F.le_antisymm (fmin_le_left dt dt) (le_fmin (F.le_refl dt) (F.le_refl dt))
    simpa [Ψtrunc, hdd] using hΨtrunc_le_Phi
  -- Compare fmin(Q0 + Ain(dt), b*dt) - Φ(dt) ≤ fmin(Q0 + Imax*dt, b*dt) - fmin(Q0 + Imin*dt, b*dt)
  have hdisc_le_max : fmin (Q0 ⊞ Ain.val dt) (b ⊠ dt) ≼ fmin (Q0 ⊞ (Imax ⊠ dt)) (b ⊠ dt) :=
    fmin_le_fmin (F.add_le_add_left Q0 (hIenv hdt (F.le_refl dt)).2) (F.le_refl _)
  have hdiff1 : fmin (Q0 ⊞ Ain.val dt) (b ⊠ dt) ⊟ Φ.val dt ≼
                fmin (Q0 ⊞ (Imax ⊠ dt)) (b ⊠ dt) ⊟ Ψmin.val dt := by
    have ha := sub_le_sub_right (Φ.val dt) hdisc_le_max
    have hb' := sub_le_sub_left (fmin (Q0 ⊞ (Imax ⊠ dt)) (b ⊠ dt)) hΨmin_le_Phi
    exact F.le_trans ha hb'
  have hmin_le_max : Q0 ⊞ (Imin ⊠ dt) ≼ Q0 ⊞ (Imax ⊠ dt) :=
    F.add_le_add_left Q0 (F.le_trans (hIenv hdt (F.le_refl dt)).1 (hIenv hdt (F.le_refl dt)).2)
  have hdiff2 : fmin (Q0 ⊞ (Imax ⊠ dt)) (b ⊠ dt) ⊟ fmin (Q0 ⊞ (Imin ⊠ dt)) (b ⊠ dt) ≼
                (Q0 ⊞ (Imax ⊠ dt)) ⊟ (Q0 ⊞ (Imin ⊠ dt)) :=
    fmin_sub_fmin_le hmin_le_max
  rw [add_sub_add_left, ← sub_mul] at hdiff2
  exact ⟨sub_nonneg_of_le hPhi_le_disc, F.le_trans hdiff1 hdiff2⟩

/-! ## 3. Discrete LIF Exactness & Padé `[0/3]` Local Error and Damping Bridge -/

def lifNext (gamma I A alpha : α) : α :=
  (alpha ⊠ A) ⊞ (((𝟙 ⊟ alpha) ⊘ gamma) ⊠ I)

def lifLeak (gamma I A dt alpha : α) : α :=
  (A ⊞ (I ⊠ dt)) ⊟ lifNext gamma I A alpha

/-- Over any linearly ordered field $\alpha$ equipped with an exponential decay semigroup, define
the one-step discrete LIF update with leak rate $\gamma > 0$, constant inflow $I \in \alpha$,
step duration $\Delta\tau \ge 0$, and decay factor $\alpha_{\text{step}} \in \alpha$ by:

$$\hat{A}(A_0, \alpha_{\text{step}}) = \alpha_{\text{step}}\,A_0 + \frac{1 - \alpha_{\text{step}}}{\gamma}\,I, \qquad \hat{L}(A_0, \Delta\tau, \alpha_{\text{step}}) = A_0 + I\Delta\tau - \hat{A}(A_0, \alpha_{\text{step}}).$$

With the exact decay factor $\alpha_{\text{step}} = e^{-\gamma\Delta\tau}$, one discrete step
equals continuous LIF evolution identically, and subdividing
$\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ ($\Delta\tau_1, \Delta\tau_2 \ge 0$) into two
consecutive steps yields the same final state $A(\Delta\tau_1 + \Delta\tau_2)$ and cumulative
leakage $L_1 + L_2 = L(\Delta\tau_1 + \Delta\tau_2)$ as one combined evolution over
$[0, \Delta\tau_1 + \Delta\tau_2]$. -/
@[ogmr_unit theoryBridge 20 bridge_lif "LIF Sampling and Padé [0/3] Error"]
theorem bridge_lif_exact_semigroup [E : ExpSemigroup α]
    (gamma I A0 dt₁ dt₂ : α) (hgamma : 𝟘 ≺ gamma) (h1 : 𝟘 ≼ dt₁) (h2 : 𝟘 ≼ dt₂) :
    let a1 := E.decay (gamma ⊠ dt₁)
    let a2 := E.decay (gamma ⊠ dt₂)
    let A1 := lifNext gamma I A0 a1
    let A2 := lifNext gamma I A1 a2
    let L1 := lifLeak gamma I A0 dt₁ a1
    let L2 := lifLeak gamma I A1 dt₂ a2
    (A1 = contLifState gamma I A0 dt₁) ∧
    (A2 = contLifState gamma I A0 (dt₁ ⊞ dt₂)) ∧
    (L1 ⊞ L2 = contLifLeak gamma I A0 (dt₁ ⊞ dt₂)) := by
  have hp := continuous_lif_properties gamma I A0 dt₁ dt₂ hgamma h1 h2
  exact ⟨rfl, hp.2.1, hp.2.2.1⟩

/-- Generic rational Padé `[0/3]` decay factor $\alpha_{\text{Padé}}(x) = \frac{1}{1 + x + x^2/2 + x^3/6}$. -/
def pade03AlphaField (x : α) : α :=
  𝟙 ⊘ expTaylor3 x

/-- Generic rational Padé `[0/3]` continuous-inflow numerator polynomial $P_{\beta}(x) = 1 + x/2 + x^2/6$. -/
def pade03PolyPField (x : α) : α :=
  𝟙 ⊞ (x ⊘ natCast 2) ⊞ ((x ⊠ x) ⊘ natCast 6)

/-- Generic rational Padé `[0/3]` continuous-inflow averaging factor $\beta_{\text{Padé}}(x) = \frac{1 + x/2 + x^2/6}{1 + x + x^2/2 + x^3/6}$. -/
def pade03BetaField (x : α) : α :=
  pade03PolyPField x ⊘ expTaylor3 x

/-- Pure rational Padé `[0/3]` properties over ANY `LinearOrderedField α` (including `Rat`, with zero
    `ExpSemigroup` dependency):
    1. `0 < α(x) ≤ 1` for all `x ≥ 0`, with `α(0) = 1`;
    2. positive-real damping `0 < α(x) < 1/(1 + x) < 1` for all `x > 0`;
    3. Strict antitonicity `0 ≤ x < y → α(y) < α(x)`;
    4. Exact identity `x > 0 → β(x) = (1 - α(x)) / x` and exact bounds `0 < β(x) ≤ 1` for all `x ≥ 0`. -/
theorem pade03_pure_field_properties (x y : α) :
    (𝟘 ≼ x → (𝟘 ≺ pade03AlphaField x) ∧ (pade03AlphaField x ≼ 𝟙) ∧
              (𝟘 ≺ pade03BetaField x) ∧ (pade03BetaField x ≼ 𝟙)) ∧
    (𝟘 ≺ x → (𝟘 ≺ pade03AlphaField x) ∧ (pade03AlphaField x ≺ (𝟙 ⊘ (𝟙 ⊞ x))) ∧
              (pade03BetaField x = (𝟙 ⊟ pade03AlphaField x) ⊘ x)) ∧
    (𝟘 ≼ x → x ≺ y → pade03AlphaField y ≺ pade03AlphaField x) := by
  have h1px_lt : ∀ {z : α}, 𝟘 ≺ z → (𝟙 ⊞ z) ≺ expTaylor3 z := by
    intro z hz
    have hx2_pos : 𝟘 ≺ (z ⊠ z) ⊘ natCast 2 := div_pos (mul_pos hz hz) (natCast_succ_pos 1)
    have hx3_nn : 𝟘 ≼ ((z ⊠ z) ⊠ z) ⊘ natCast 6 :=
      div_nonneg (F.mul_nonneg (F.mul_nonneg hz.1 hz.1) hz.1) (natCast_succ_pos 5)
    refine ⟨expTaylor3_ge_one_add hz.1, ?_⟩
    intro heq
    have hsum_pos : 𝟘 ≺ ((z ⊠ z) ⊘ natCast 2) ⊞ (((z ⊠ z) ⊠ z) ⊘ natCast 6) :=
      add_pos_of_pos_of_nonneg hx2_pos hx3_nn
    have hzero : ((z ⊠ z) ⊘ natCast 2) ⊞ (((z ⊠ z) ⊠ z) ⊘ natCast 6) = 𝟘 := by
      have h : (𝟙 ⊞ z) ⊞ (((z ⊠ z) ⊘ natCast 2) ⊞ (((z ⊠ z) ⊠ z) ⊘ natCast 6)) = (𝟙 ⊞ z) ⊞ 𝟘 := by
        rw [← F.add_assoc, add_zero]
        exact heq.symm
      exact add_left_cancel h
    exact hsum_pos.2 hzero.symm
  have hbeta_num_pos : ∀ {z : α}, 𝟘 ≼ z → 𝟘 ≺ pade03PolyPField z := by
    intro z hz
    unfold pade03PolyPField
    have h1 : 𝟘 ≼ z ⊘ natCast 2 := div_nonneg hz (natCast_succ_pos 1)
    have h2 : 𝟘 ≼ (z ⊠ z) ⊘ natCast 6 := div_nonneg (F.mul_nonneg hz hz) (natCast_succ_pos 5)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one h1) h2
  have hbeta_le_den : ∀ {z : α}, 𝟘 ≼ z → pade03PolyPField z ≼ expTaylor3 z := by
    intro z hz
    unfold pade03PolyPField expTaylor3
    have h2pos : (𝟘 : α) ≺ natCast 2 := natCast_succ_pos 1
    have h6pos : (𝟘 : α) ≺ natCast 6 := natCast_succ_pos 5
    have h2ge1 : (𝟙 : α) ≼ natCast 2 := by
      have := add_le_add zero_le_one (F.le_refl (𝟙 : α))
      simpa [natCast, F.zero_add] using this
    have h3ge1 : (𝟙 : α) ≼ natCast 3 := by
      have := add_le_add h2ge1 zero_le_one
      simpa [natCast, F.zero_add, add_zero] using this
    have hterm1 : z ⊘ natCast 2 ≼ z := div_le_self_of_ge_one hz h2ge1
    have hterm2 : (z ⊠ z) ⊘ natCast 6 ≼ (z ⊠ z) ⊘ natCast 2 := by
      have h6eq : (natCast 6 : α) = natCast 2 ⊠ natCast 3 := natCast_mul 2 3
      have h3ne : (natCast 3 : α) ≠ 𝟘 := fun h => (natCast_succ_pos 2).2 h.symm
      have hrew : (z ⊠ z) ⊘ natCast 6 = ((z ⊠ z) ⊘ natCast 2) ⊘ natCast 3 := by
        unfold fdiv
        have h2ne : (natCast 2 : α) ≠ 𝟘 := fun h => h2pos.2 h.symm
        have hinv6 : LinearOrderedField.inv (natCast 6 : α) = LinearOrderedField.inv (natCast 2) ⊠ LinearOrderedField.inv (natCast 3) := by
          have hmul : (natCast 6 : α) ⊠ (LinearOrderedField.inv (natCast 2) ⊠ LinearOrderedField.inv (natCast 3)) = 𝟙 := by
            rw [h6eq, F.mul_assoc (natCast 2) (natCast 3), ← F.mul_assoc (natCast 3),
                F.mul_comm (natCast 3), F.mul_assoc (LinearOrderedField.inv (natCast 2)),
                F.mul_inv_cancel (natCast 3) h3ne, mul_one, F.mul_inv_cancel (natCast 2) h2ne]
          have h6ne : (natCast 6 : α) ≠ 𝟘 := fun h => h6pos.2 h.symm
          have h2 := congrArg (fun u => LinearOrderedField.inv (natCast 6) ⊠ u) hmul
          rw [← F.mul_assoc, inv_mul_cancel (natCast 6) h6ne, F.one_mul, mul_one] at h2
          exact h2.symm
        rw [hinv6, ← F.mul_assoc]
      rw [hrew]
      exact div_le_self_of_ge_one (div_nonneg (F.mul_nonneg hz hz) h2pos) h3ge1
    have h3nn : 𝟘 ≼ ((z ⊠ z) ⊠ z) ⊘ natCast 6 := div_nonneg (F.mul_nonneg (F.mul_nonneg hz hz) hz) h6pos
    have h12 : (𝟙 ⊞ (z ⊘ natCast 2)) ⊞ ((z ⊠ z) ⊘ natCast 6) ≼ (𝟙 ⊞ z) ⊞ ((z ⊠ z) ⊘ natCast 2) :=
      add_le_add (F.add_le_add_left 𝟙 hterm1) hterm2
    have h123 : (𝟙 ⊞ z) ⊞ ((z ⊠ z) ⊘ natCast 2) ≼ ((𝟙 ⊞ z) ⊞ ((z ⊠ z) ⊘ natCast 2)) ⊞ (((z ⊠ z) ⊠ z) ⊘ natCast 6) := by
      have := F.add_le_add_left ((𝟙 ⊞ z) ⊞ ((z ⊠ z) ⊘ natCast 2)) h3nn
      rwa [add_zero] at this
    exact F.le_trans h12 h123
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    have hp3_pos := expTaylor3_pos hx
    have hp3_ge1 := expTaylor3_ge_one hx
    refine ⟨div_pos zero_lt_one hp3_pos, ?_, div_pos (hbeta_num_pos hx) hp3_pos, ?_⟩
    · exact div_le_self_of_ge_one zero_le_one hp3_ge1
    · have h := div_le_div_of_nonneg_right (hbeta_le_den hx) hp3_pos
      have hp3_ne : expTaylor3 x ≠ 𝟘 := fun h0 => hp3_pos.2 h0.symm
      unfold fdiv at h
      rw [F.mul_inv_cancel (expTaylor3 x) hp3_ne] at h
      exact h
  · intro hxpos
    have hp3_pos := expTaylor3_pos hxpos.1
    have h1px_pos : 𝟘 ≺ (𝟙 ⊞ x) := add_pos_of_pos_of_nonneg zero_lt_one hxpos.1
    have hinv := inv_lt_inv_of_lt h1px_pos (h1px_lt hxpos)
    refine ⟨div_pos zero_lt_one hp3_pos, ?_, ?_⟩
    · unfold pade03AlphaField fdiv; rwa [F.one_mul, F.one_mul]
    · have hx0 : x ≠ 𝟘 := fun h => hxpos.2 h.symm
      have hp3_ne : expTaylor3 x ≠ 𝟘 := fun h => hp3_pos.2 h.symm
      have hmul_eq : x ⊠ pade03PolyPField x = expTaylor3 x ⊟ 𝟙 := by
        unfold pade03PolyPField expTaylor3 fdiv
        rw [F.mul_add, F.mul_add, mul_one, ← F.mul_assoc, ← F.mul_assoc,
            F.mul_comm x (x ⊠ x)]
        have h1 : 𝟙 ⊞ x ⊞ ((x ⊠ x) ⊠ LinearOrderedField.inv (natCast 2)) ⊞
                  (((x ⊠ x) ⊠ x) ⊠ LinearOrderedField.inv (natCast 6)) =
                  𝟙 ⊞ ((x ⊞ ((x ⊠ x) ⊠ LinearOrderedField.inv (natCast 2))) ⊞
                       (((x ⊠ x) ⊠ x) ⊠ LinearOrderedField.inv (natCast 6))) := by
          rw [F.add_assoc 𝟙 x, F.add_assoc 𝟙 (x ⊞ _)]
        rw [h1, F.add_comm 𝟙, add_sub_cancel]
      have h1ma : 𝟙 ⊟ pade03AlphaField x = (expTaylor3 x ⊟ 𝟙) ⊘ expTaylor3 x := by
        unfold pade03AlphaField fdiv
        rw [sub_mul, F.mul_inv_cancel (expTaylor3 x) hp3_ne]
      rw [h1ma, ← hmul_eq]
      unfold pade03BetaField fdiv
      rw [F.mul_assoc, F.mul_comm (LinearOrderedField.inv (expTaylor3 x)) (LinearOrderedField.inv x),
          ← F.mul_assoc, F.mul_comm x (pade03PolyPField x), F.mul_assoc (pade03PolyPField x),
          F.mul_inv_cancel x hx0, mul_one]
  · intro hx hxy
    have hy : 𝟘 ≼ y := F.le_trans hx hxy.1
    have hlt_den : expTaylor3 x ≺ expTaylor3 y := by
      unfold expTaylor3
      have hx2y2 : x ⊠ x ≼ y ⊠ y :=
        F.le_trans (mul_le_mul_of_nonneg_right hxy.1 hx) (mul_le_mul_of_nonneg_left hxy.1 hy)
      have hx3y3 : (x ⊠ x) ⊠ x ≼ (y ⊠ y) ⊠ y :=
        F.le_trans (mul_le_mul_of_nonneg_right hx2y2 hx) (mul_le_mul_of_nonneg_left hxy.1 (F.mul_nonneg hy hy))
      have h2le : (x ⊠ x) ⊘ natCast 2 ≼ (y ⊠ y) ⊘ natCast 2 := div_le_div_of_nonneg_right hx2y2 (natCast_succ_pos 1)
      have h3le : ((x ⊠ x) ⊠ x) ⊘ natCast 6 ≼ ((y ⊠ y) ⊠ y) ⊘ natCast 6 := div_le_div_of_nonneg_right hx3y3 (natCast_succ_pos 5)
      have h1lt : 𝟙 ⊞ x ≺ 𝟙 ⊞ y :=
        ⟨F.add_le_add_left 𝟙 hxy.1, fun heq => hxy.2 (add_left_cancel heq)⟩
      have htail : ((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6) ≼
                   ((y ⊠ y) ⊘ natCast 2) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6) := add_le_add h2le h3le
      have hle : ((𝟙 ⊞ x) ⊞ ((x ⊠ x) ⊘ natCast 2)) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6) ≼
                 ((𝟙 ⊞ y) ⊞ ((y ⊠ y) ⊘ natCast 2)) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6) :=
        add_le_add (add_le_add h1lt.1 h2le) h3le
      refine ⟨hle, ?_⟩
      intro heq
      have hsub1 := sub_nonneg_of_le htail
      have hdiff0 : (y ⊟ x) ⊞ ((((y ⊠ y) ⊘ natCast 2) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6)) ⊟
                               (((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6))) = 𝟘 := by
        have hrew1 : ((𝟙 ⊞ x) ⊞ ((x ⊠ x) ⊘ natCast 2)) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6) =
                     (𝟙 ⊞ x) ⊞ (((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6)) := F.add_assoc _ _ _
        have hrew2 : ((𝟙 ⊞ y) ⊞ ((y ⊠ y) ⊘ natCast 2)) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6) =
                     (𝟙 ⊞ y) ⊞ (((y ⊠ y) ⊘ natCast 2) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6)) := F.add_assoc _ _ _
        rw [hrew1, hrew2] at heq
        have h0 : ((𝟙 ⊞ y) ⊞ (((y ⊠ y) ⊘ natCast 2) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6))) ⊟
                  ((𝟙 ⊞ x) ⊞ (((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6))) = 𝟘 := by
          rw [heq, sub_self]
        have hsum_eq :
            ((y ⊟ x) ⊞ ((((y ⊠ y) ⊘ natCast 2) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6)) ⊟
                        (((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6)))) ⊞
            ((𝟙 ⊞ x) ⊞ (((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6))) =
            (𝟙 ⊞ y) ⊞ (((y ⊠ y) ⊘ natCast 2) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6)) := by
          let tx := ((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6)
          let ty := ((y ⊠ y) ⊘ natCast 2) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6)
          change ((y ⊟ x) ⊞ (ty ⊟ tx)) ⊞ ((𝟙 ⊞ x) ⊞ tx) = (𝟙 ⊞ y) ⊞ ty
          calc ((y ⊟ x) ⊞ (ty ⊟ tx)) ⊞ ((𝟙 ⊞ x) ⊞ tx)
              = ((y ⊟ x) ⊞ (𝟙 ⊞ x)) ⊞ ((ty ⊟ tx) ⊞ tx) := by
                  rw [F.add_assoc (y ⊟ x), ← F.add_assoc (ty ⊟ tx) (𝟙 ⊞ x) tx,
                      F.add_comm (ty ⊟ tx) (𝟙 ⊞ x), F.add_assoc (𝟙 ⊞ x) (ty ⊟ tx) tx,
                      ← F.add_assoc (y ⊟ x)]
            _ = (𝟙 ⊞ y) ⊞ ty := by
                  rw [sub_add_cancel, F.add_comm (y ⊟ x), F.add_assoc 𝟙 x, F.add_comm x (y ⊟ x), sub_add_cancel]
        rw [← heq] at hsum_eq
        have hzero2 : ((𝟙 ⊞ x) ⊞ (((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6))) ⊞
                      ((y ⊟ x) ⊞ ((((y ⊠ y) ⊘ natCast 2) ⊞ (((y ⊠ y) ⊠ y) ⊘ natCast 6)) ⊟
                                  (((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6)))) =
                      ((𝟙 ⊞ x) ⊞ (((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6))) ⊞ 𝟘 := by
          rw [F.add_comm, hsum_eq, add_zero]
        exact add_left_cancel hzero2
      have hpos := add_pos_of_pos_of_nonneg (sub_pos_of_lt hxy) hsub1
      exact hpos.2 hdiff0.symm
    have hinv := inv_lt_inv_of_lt (expTaylor3_pos hx) hlt_den
    unfold pade03AlphaField fdiv
    rwa [F.one_mul, F.one_mul]

/-- Over any linearly ordered field $\alpha$ equipped with an exponential decay semigroup, consider
the rational Padé [0/3] decay kernel
$\alpha_{\text{Padé}}(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$ and associated
inflow-averaging kernel
$\beta_{\text{Padé}}(x) = \frac{1 + \frac{x}{2} + \frac{x^2}{6}}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$
for dimensionless stiffness $x \ge 0$. This kernel has $O(x^4)$ local one-step error, yielding
third-order global accuracy over fixed time intervals with constant coefficients. Three one-step
bounds hold:

1. Decay error (for all $x \ge 0$):
   $$0 \;\le\; \alpha_{\text{Padé}}(x) - e^{-x} \;\le\; \frac{x^4}{24}.$$
2. LIF state error: for any $\gamma > 0$, $\Delta\tau \ge 0$, $I, A_0 \in \alpha$, and bound
   $d \ge 0$ with $|A_0 - I/\gamma| \le d$ (that is, $-d \le A_0 - I/\gamma \le d$),
   $$\left|\hat{A}\!\left(A_0,\, \alpha_{\text{Padé}}(\gamma\Delta\tau)\right) - A(\Delta\tau)\right| \;\le\; \frac{(\gamma\Delta\tau)^4}{24}\,d.$$
3. Positive-real damping (for all $x > 0$):
   $0 < \alpha_{\text{Padé}}(x) < \frac{1}{1 + x} < 1$ and
   $\beta_{\text{Padé}}(x) = \frac{1 - \alpha_{\text{Padé}}(x)}{x} \in (0, 1]$. -/
@[ogmr_prop bridge_lif 10 "Padé [0/3] Local Error and Damping"]
theorem bridge_pade03_local_error_and_damping [E : ExpSemigroup α] (x : α) (hx : 𝟘 ≼ x) :
    (𝟘 ≼ pade03AlphaField x ⊟ E.decay x) ∧
    (pade03AlphaField x ⊟ E.decay x ≼ (((x ⊠ x) ⊠ (x ⊠ x)) ⊘ natCast 24)) ∧
    (∀ (gamma dt I A0 d : α), 𝟘 ≺ gamma → 𝟘 ≼ dt → 𝟘 ≼ d →
      (⊝d ≼ A0 ⊟ (I ⊘ gamma)) → (A0 ⊟ (I ⊘ gamma) ≼ d) →
      let gdt := gamma ⊠ dt
      let err := (((gdt ⊠ gdt) ⊠ (gdt ⊠ gdt)) ⊘ natCast 24) ⊠ d
      let diff := lifNext gamma I A0 (pade03AlphaField gdt) ⊟ contLifState gamma I A0 dt
      (⊝err ≼ diff) ∧ (diff ≼ err)) ∧
    (𝟘 ≺ x → (𝟘 ≺ pade03AlphaField x) ∧ (pade03AlphaField x ≺ (𝟙 ⊘ (𝟙 ⊞ x))) ∧
              (pade03BetaField x = (𝟙 ⊟ pade03AlphaField x) ⊘ x) ∧
              (𝟘 ≺ pade03BetaField x) ∧ (pade03BetaField x ≼ 𝟙)) := by
  have hdecErr : ∀ (z : α), 𝟘 ≼ z →
      (𝟘 ≼ pade03AlphaField z ⊟ E.decay z) ∧
      (pade03AlphaField z ⊟ E.decay z ≼ (((z ⊠ z) ⊠ (z ⊠ z)) ⊘ natCast 24)) := by
    intro z hz
    have hp3_ge1 : (𝟙 : α) ≼ expTaylor3 z := expTaylor3_ge_one hz
    have hp3_pos : 𝟘 ≺ expTaylor3 z := expTaylor3_pos hz
    have hp3_ne : expTaylor3 z ≠ 𝟘 := fun h => hp3_pos.2 h.symm
    have hdiff_eq : pade03AlphaField z ⊟ E.decay z =
                    (𝟙 ⊟ (E.decay z ⊠ expTaylor3 z)) ⊘ expTaylor3 z := by
      unfold pade03AlphaField fdiv
      rw [sub_mul, F.mul_assoc (E.decay z), F.mul_inv_cancel (expTaylor3 z) hp3_ne, mul_one]
    have hnum_nn : 𝟘 ≼ 𝟙 ⊟ (E.decay z ⊠ expTaylor3 z) :=
      sub_nonneg_of_le (E.decay_mul_taylor3_le_one z hz)
    refine ⟨by rw [hdiff_eq]; exact div_nonneg hnum_nn hp3_pos, ?_⟩
    rw [hdiff_eq]
    exact F.le_trans (div_le_self_of_ge_one hnum_nn hp3_ge1) (E.one_sub_decay_mul_taylor3 z hz)
  have hxErr := hdecErr x hx
  have hpf := pade03_pure_field_properties x x
  refine ⟨hxErr.1, hxErr.2, ?_, fun hxpos =>
    let hb := hpf.1 hx
    let hs := hpf.2.1 hxpos
    ⟨hs.1, hs.2.1, hs.2.2, hb.2.2.1, hb.2.2.2⟩⟩
  intro gamma dt I A0 d hgamma hdt hd hlow hhi
  let gdt := gamma ⊠ dt
  have hgdt : 𝟘 ≼ gdt := F.mul_nonneg hgamma.1 hdt
  have hge := hdecErr gdt hgdt
  have hdiff_eq : lifNext gamma I A0 (pade03AlphaField gdt) ⊟ contLifState gamma I A0 dt =
                  (pade03AlphaField gdt ⊟ E.decay gdt) ⊠ (A0 ⊟ (I ⊘ gamma)) := by
    have hform : ∀ (a : α), (a ⊠ A0) ⊞ (((𝟙 ⊟ a) ⊘ gamma) ⊠ I) = (I ⊘ gamma) ⊞ (a ⊠ (A0 ⊟ (I ⊘ gamma))) := by
      intro a
      have hterm : ((𝟙 ⊟ a) ⊘ gamma) ⊠ I = (𝟙 ⊟ a) ⊠ (I ⊘ gamma) := by
        unfold fdiv
        rw [F.mul_assoc, F.mul_comm (LinearOrderedField.inv gamma) I, ← F.mul_assoc, F.mul_assoc]
      rw [hterm, sub_mul, F.one_mul, mul_sub]
      calc (a ⊠ A0) ⊞ ((I ⊘ gamma) ⊟ (a ⊠ (I ⊘ gamma)))
          = (a ⊠ A0) ⊞ ((I ⊘ gamma) ⊞ ⊝(a ⊠ (I ⊘ gamma))) := by rw [F.sub_eq_add_neg]
        _ = (I ⊘ gamma) ⊞ ((a ⊠ A0) ⊞ ⊝(a ⊠ (I ⊘ gamma))) := by
              rw [← F.add_assoc, F.add_comm (a ⊠ A0) (I ⊘ gamma), F.add_assoc]
        _ = (I ⊘ gamma) ⊞ ((a ⊠ A0) ⊟ (a ⊠ (I ⊘ gamma))) := by rw [← F.sub_eq_add_neg]
    unfold lifNext contLifState
    rw [hform (pade03AlphaField gdt), hform (E.decay gdt), add_sub_add_left, ← sub_mul]
  dsimp only
  rw [hdiff_eq]
  have hhi1 := mul_le_mul_of_nonneg_left hhi hge.1
  have hhi2 := mul_le_mul_of_nonneg_right hge.2 hd
  have hlow1 := mul_le_mul_of_nonneg_left hlow hge.1
  rw [mul_neg] at hlow1
  have hlow2 : ⊝((((gdt ⊠ gdt) ⊠ (gdt ⊠ gdt)) ⊘ natCast 24) ⊠ d) ≼ ⊝((pade03AlphaField gdt ⊟ E.decay gdt) ⊠ d) := by
    have h0 := sub_le_sub_left (𝟘 : α) hhi2
    rwa [F.sub_eq_add_neg, F.sub_eq_add_neg, F.zero_add, F.zero_add] at h0
  exact ⟨F.le_trans hlow2 hlow1, F.le_trans hhi1 hhi2⟩

/-! ## 4. Collision-Close Discretization Convergence Bound -/

/-- Over any linearly ordered field $\alpha$, consider the constant-rate specialization of the
boundary operator in the closing phase with finite capacity $b \ge 0$, buffer $Q \ge 0$, time
increment $\Delta\tau \ge 0$, pre-split fraction $W_{\text{flow}} \le 1$, consumption
$0 \le c \le (1 - W_{\text{flow}})\min(Q, b\,\Delta\tau)$, and unit single weight $g = 1$. The
excess measure released into the closure pool $P = r_{\text{slice}} + q_{\text{after}}$ above the
post-slice remainder $q_{\text{after}}$ satisfies:

$$0 \;\le\; P - q_{\text{after}} \;\le\; (1 - W_{\text{flow}})\,b\,\Delta\tau.$$

The extra slice-period contribution during a discrete closing step is therefore $O(\Delta\tau)$
as $\Delta\tau \to 0$. -/
@[ogmr_unit theoryBridge 30 bridge_collision "Collision-Close Discretization Bound"]
theorem bridge_collision_close_discretization_bound (Q b dt w_flow consumed : α)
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

end DiscretizationBridge
end OGMR.Theory
