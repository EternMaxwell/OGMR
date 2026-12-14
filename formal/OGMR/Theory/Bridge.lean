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
  4. `bridge_pade03_fourth_order_and_l_stable`:
     The exact-rational Padé `[0/3]` decay kernel `α(x) = 1 / (1 + x + x²/2 + x³/6)` satisfies
     the universal 4th-order error bound `0 ≤ α(x) - decay(x) ≤ x⁴ / 24` for ALL `x ≥ 0` and
     strict L-stability `0 < α(x) < 1 / (1 + x) < 1` for all `x > 0`;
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

/-- For any initial buffer $Q_0 \ge 0$, constant inflow rate $I \ge 0$, finite capacity $b \ge 0$,
and time increments $\Delta\tau_1, \Delta\tau_2 \ge 0$:

1. One discrete **Refill-Then-Slice** step ($\Delta q = \min(Q_0 + I\Delta\tau, b\Delta\tau)$)
   equals the **unique Continuous Skorokhod Solution** $(\Phi^*(\Delta\tau), Q^*(\Delta\tau))$ identically;
2. Subdividing $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ yields the exact same cumulative outflow
   ($\Delta q_1 + \Delta q_2 = \Delta q_T$) and final buffer ($q_2 = q_T$) as a single step. -/
@[ogmr_spec theoryBridge 10 "Exact Skorokhod Sampling and Refill-Then-Slice Semigroup"]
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

/-- When a continuous inflow trajectory $A_{\text{in}}(t)$ is non-constant on $[0, \Delta\tau]$ with
rate envelope $I_{\min} \cdot t \le A_{\text{in}}(t) \le I_{\max} \cdot t$ ($0 \le I_{\min} \le I_{\max}$),
the true Continuous Skorokhod outflow $\Phi(\Delta\tau)$ and the single-step discrete
Refill-Then-Slice approximation $\Phi_{\text{disc}}(\Delta\tau) = \min(Q_0 + A_{\text{in}}(\Delta\tau), b\Delta\tau)$
satisfy the exact quantitative sandwich bound:

$$0 \;\le\; \Phi_{\text{disc}}(\Delta\tau) - \Phi(\Delta\tau) \;\le\; (I_{\max} - I_{\min}) \cdot \Delta\tau$$

Consequently, for any Lipschitz inflow rate ($I_{\max} - I_{\min} \le L\cdot\Delta\tau$), single-step
error is $O(\Delta\tau^2)$ and cumulative error over horizon $T$ converges as $O(\Delta\tau) \to 0$. -/
@[ogmr_spec theoryBridge 20 "Non-Constant Inflow Discretization Convergence Bound"]
theorem bridge_skorokhod_nonconstant_inflow_bound
    (Q0 b dt Imin Imax : α) (Ain : CumulativeFlux α)
    (Q : α → α) (Φ : CumulativeFlux α)
    (hQ0 : 𝟘 ≼ Q0) (hb : 𝟘 ≼ b) (hdt : 𝟘 ≼ dt) (hImin0 : 𝟘 ≼ Imin)
    (hIenv : ∀ {t : α}, 𝟘 ≼ t → (Imin ⊠ t ≼ Ain.val t) ∧ (Ain.val t ≼ Imax ⊠ t))
    (hsol : IsSkorokhodSolution Q0 Ain (.finite b) Q Φ) :
    let Φdisc := sliceQty (Q0 ⊞ Ain.val dt) dt (.finite b)
    (𝟘 ≼ Φdisc ⊟ Φ.val dt) ∧ (Φdisc ⊟ Φ.val dt ≼ (Imax ⊟ Imin) ⊠ dt) := by
  dsimp only [sliceQty]
  -- Upper bound: Φ(dt) ≤ Φdisc = min(Q0 + Ain(dt), b*dt)
  have hPhi_le_sup : Φ.val dt ≼ Q0 ⊞ Ain.val dt := skorokhod_outflow_le_supply hsol hdt
  have hPhi_le_bdt : Φ.val dt ≼ b ⊠ dt := by
    have hlip := hsol.rateBound.2 (F.le_refl 𝟘) hdt
    rw [hsol.rateBound.1] at hlip
    have hneg0 : ⊝(𝟘 : α) = 𝟘 := by
      have := F.add_neg_cancel (𝟘 : α); rwa [F.zero_add] at this
    rw [F.sub_eq_add_neg (Φ.val dt) 𝟘, F.sub_eq_add_neg dt 𝟘, hneg0, add_zero, add_zero] at hlip
    exact hlip
  have hPhi_le_disc : Φ.val dt ≼ fmin (Q0 ⊞ Ain.val dt) (b ⊠ dt) :=
    le_fmin hPhi_le_sup hPhi_le_bdt
  -- Lower bound: const-rate-Imin Skorokhod outflow Ψmin is feasible for Ain, hence Ψmin(dt) ≤ Φ(dt)
  let Ψmin := constSkorokhodOut Q0 Imin b hQ0 hImin0 hb
  have hsolMin := continuous_skorokhod_const_inflow_closed_form Q0 Imin b hQ0 hImin0 hb
  have hΨmin_le_sup : ∀ {t : α}, 𝟘 ≼ t → Ψmin.val t ≼ Q0 ⊞ Ain.val t := by
    intro t ht
    have h1 : Ψmin.val t ≼ Q0 ⊞ (Imin ⊠ t) := fmin_le_left _ _
    have h2 : Q0 ⊞ (Imin ⊠ t) ≼ Q0 ⊞ Ain.val t := F.add_le_add_left Q0 (hIenv ht).1
    exact F.le_trans h1 h2
  have hΨmin_le_Phi : Ψmin.val dt ≼ Φ.val dt := hsol.maximal Ψmin hsolMin.rateBound hΨmin_le_sup hdt
  -- Compare fmin(Q0 + Ain(dt), b*dt) - Φ(dt) ≤ fmin(Q0 + Imax*dt, b*dt) - fmin(Q0 + Imin*dt, b*dt)
  have hdisc_le_max : fmin (Q0 ⊞ Ain.val dt) (b ⊠ dt) ≼ fmin (Q0 ⊞ (Imax ⊠ dt)) (b ⊠ dt) :=
    fmin_le_fmin (F.add_le_add_left Q0 (hIenv hdt).2) (F.le_refl _)
  have hdiff1 : fmin (Q0 ⊞ Ain.val dt) (b ⊠ dt) ⊟ Φ.val dt ≼
                fmin (Q0 ⊞ (Imax ⊠ dt)) (b ⊠ dt) ⊟ Ψmin.val dt := by
    have ha := sub_le_sub_right (Φ.val dt) hdisc_le_max
    have hb' := sub_le_sub_left (fmin (Q0 ⊞ (Imax ⊠ dt)) (b ⊠ dt)) hΨmin_le_Phi
    exact F.le_trans ha hb'
  have hmin_le_max : Q0 ⊞ (Imin ⊠ dt) ≼ Q0 ⊞ (Imax ⊠ dt) :=
    F.add_le_add_left Q0 (F.le_trans (hIenv hdt).1 (hIenv hdt).2)
  have hdiff2 : fmin (Q0 ⊞ (Imax ⊠ dt)) (b ⊠ dt) ⊟ fmin (Q0 ⊞ (Imin ⊠ dt)) (b ⊠ dt) ≼
                (Q0 ⊞ (Imax ⊠ dt)) ⊟ (Q0 ⊞ (Imin ⊠ dt)) :=
    fmin_sub_fmin_le hmin_le_max
  have hcancel : (Q0 ⊞ (Imax ⊠ dt)) ⊟ (Q0 ⊞ (Imin ⊠ dt)) = (Imax ⊟ Imin) ⊠ dt := by
    rw [sub_mul]
    have h : ((Q0 ⊞ (Imax ⊠ dt)) ⊟ (Q0 ⊞ (Imin ⊠ dt))) ⊞ (Q0 ⊞ (Imin ⊠ dt)) =
             ((Imax ⊠ dt) ⊟ (Imin ⊠ dt)) ⊞ (Q0 ⊞ (Imin ⊠ dt)) := by
      rw [sub_add_cancel]
      symm
      calc ((Imax ⊠ dt) ⊟ (Imin ⊠ dt)) ⊞ (Q0 ⊞ (Imin ⊠ dt))
          = ((Imax ⊠ dt) ⊟ (Imin ⊠ dt)) ⊞ ((Imin ⊠ dt) ⊞ Q0) := by rw [F.add_comm Q0]
        _ = (((Imax ⊠ dt) ⊟ (Imin ⊠ dt)) ⊞ (Imin ⊠ dt)) ⊞ Q0 := (F.add_assoc _ _ _).symm
        _ = (Imax ⊠ dt) ⊞ Q0 := by rw [sub_add_cancel]
        _ = Q0 ⊞ (Imax ⊠ dt) := F.add_comm _ _
    rw [F.add_comm _ (Q0 ⊞ (Imin ⊠ dt)), F.add_comm ((Imax ⊠ dt) ⊟ (Imin ⊠ dt))] at h
    exact add_left_cancel h
  rw [hcancel] at hdiff2
  exact ⟨sub_nonneg_of_le hPhi_le_disc, F.le_trans hdiff1 hdiff2⟩

/-! ## 3. Discrete LIF Exactness & Padé `[0/3]` 4th-Order / L-Stability Bridge -/

def lifNext (gamma I A alpha : α) : α :=
  (alpha ⊠ A) ⊞ (((𝟙 ⊟ alpha) ⊘ gamma) ⊠ I)

def lifLeak (gamma I A dt alpha : α) : α :=
  (A ⊞ (I ⊠ dt)) ⊟ lifNext gamma I A alpha

/-- Evaluating the discrete LIF update with exact exponential decay factor $\alpha(\Delta\tau) = \text{decay}(\gamma\Delta\tau)$
reproduces continuous LIF evolution identically across any subdivision $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$. -/
@[ogmr_spec theoryBridge 30 "Exact Discrete LIF Semigroup Sampling"]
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

/-- For every dimensionless stiffness $x = \gamma\Delta\tau \ge 0$ over any linearly ordered field
with `ExpSemigroup α`, the rational Padé `[0/3]` kernel $\alpha_{\text{Padé}}(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$
satisfies:

1. **Universal Fourth-Order Local Error Bound**:
   $$0 \;\le\; \alpha_{\text{Padé}}(x) - \text{decay}(x) \;\le\; \frac{x^4}{24}$$
2. **Strict L-Stability and Zero Oscillation** (for all $x > 0$):
   $$0 < \alpha_{\text{Padé}}(x) < \frac{1}{1 + x} < 1$$

ensuring $O((\gamma\Delta\tau)^4)$ accuracy for small steps and strictly non-oscillatory decay to $0$
for arbitrarily stiff steps $x \to +\infty$. -/
@[ogmr_spec theoryBridge 40 "Padé [0/3] Fourth-Order Accuracy and L-Stability"]
theorem bridge_pade03_fourth_order_and_l_stable [E : ExpSemigroup α] (x : α) (hx : 𝟘 ≼ x) :
    (𝟘 ≼ pade03AlphaField x ⊟ E.decay x) ∧
    (pade03AlphaField x ⊟ E.decay x ≼ (((x ⊠ x) ⊠ (x ⊠ x)) ⊘ natCast 24)) ∧
    (𝟘 ≺ x → (𝟘 ≺ pade03AlphaField x) ∧ (pade03AlphaField x ≺ (𝟙 ⊘ (𝟙 ⊞ x)))) := by
  have hp3_ge1 : (𝟙 : α) ≼ expTaylor3 x := expTaylor3_ge_one hx
  have hp3_pos : 𝟘 ≺ expTaylor3 x := expTaylor3_pos hx
  have hp3_ne : expTaylor3 x ≠ 𝟘 := fun h => hp3_pos.2 h.symm
  have hdiff_eq : pade03AlphaField x ⊟ E.decay x =
                  (𝟙 ⊟ (E.decay x ⊠ expTaylor3 x)) ⊘ expTaylor3 x := by
    unfold pade03AlphaField fdiv
    rw [sub_mul, F.mul_assoc (E.decay x), F.mul_inv_cancel (expTaylor3 x) hp3_ne, mul_one]
  have hnum_nn : 𝟘 ≼ 𝟙 ⊟ (E.decay x ⊠ expTaylor3 x) :=
    sub_nonneg_of_le (E.decay_mul_taylor3_le_one x hx)
  have h1 : 𝟘 ≼ pade03AlphaField x ⊟ E.decay x := by
    rw [hdiff_eq]
    exact div_nonneg hnum_nn hp3_pos
  have h2 : pade03AlphaField x ⊟ E.decay x ≼ (((x ⊠ x) ⊠ (x ⊠ x)) ⊘ natCast 24) := by
    rw [hdiff_eq]
    have hle1 := div_le_self_of_ge_one hnum_nn hp3_ge1
    exact F.le_trans hle1 (E.one_sub_decay_mul_taylor3 x hx)
  refine ⟨h1, h2, ?_⟩
  intro hxpos
  have hpos : 𝟘 ≺ pade03AlphaField x := div_pos zero_lt_one hp3_pos
  have h1px_pos : 𝟘 ≺ (𝟙 ⊞ x) := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hx2_pos : 𝟘 ≺ (x ⊠ x) ⊘ natCast 2 := div_pos (mul_pos hxpos hxpos) (natCast_succ_pos 1)
  have hx3_nn : 𝟘 ≼ ((x ⊠ x) ⊠ x) ⊘ natCast 6 :=
    div_nonneg (F.mul_nonneg (F.mul_nonneg hx hx) hx) (natCast_succ_pos 5)
  have hlt_denom : (𝟙 ⊞ x) ≺ expTaylor3 x := by
    refine ⟨expTaylor3_ge_one_add hx, ?_⟩
    intro heq
    have hsum_pos : 𝟘 ≺ ((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6) :=
      add_pos_of_pos_of_nonneg hx2_pos hx3_nn
    have hzero : ((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6) = 𝟘 := by
      have h : (𝟙 ⊞ x) ⊞ (((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6)) = (𝟙 ⊞ x) ⊞ 𝟘 := by
        rw [← F.add_assoc, add_zero]
        exact heq.symm
      exact add_left_cancel h
    exact hsum_pos.2 hzero.symm
  have hinv := inv_lt_inv_of_lt h1px_pos hlt_denom
  refine ⟨hpos, ?_⟩
  unfold pade03AlphaField fdiv
  rwa [F.one_mul, F.one_mul]

/-! ## 4. Collision-Close Discretization Convergence Bound -/

/-- When an open finite-capacity boundary closes mid-flight upon an external collision event
(`closing = true`, $g = 1$), the discrete excess measure released into the collision pool
$P = r_{\text{slice}} + q_{\text{after}}$ above the instantaneous remaining buffer $q_{\text{after}}$
satisfies:

$$0 \;\le\; P - q_{\text{after}} \;\le\; (1 - W_{\text{flow}}) \cdot b \cdot \Delta\tau$$

guaranteeing $O(\Delta\tau) \to 0$ convergence to the continuous collision limit. -/
@[ogmr_spec theoryBridge 50 "Collision-Close Discretization Convergence"]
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
