import OGMR.Theory.Field
import OGMR.Theory.Boundary
import OGMR.Theory.Lexicon
import OGMR.Spec.Attr

/-!
  # OGMR.Theory.ContinuousFlow — Pure Continuous-Time Core Dynamics

  Continuous-first mathematical foundation of the OGMR kernel (zero external dependencies,
  zero `sorry`, zero extra axioms):
  1. `CumulativeFlux` & `IsSkorokhodSolution`: Continuous-time Skorokhod reflection variational
     characterization unifying continuous streams and instantaneous Dirac impulses for all
     capacities `B ∈ [0, +∞]`;
  2. Uniqueness (`continuous_skorokhod_unique`), infinite-capacity instantaneous exactness,
     closed-form constant-inflow solution (`continuous_skorokhod_const_inflow_closed_form`),
     and capacity monotonicity (`continuous_skorokhod_monotone_in_B`);
  3. Continuous-time Leaky Integrate-and-Fire (LIF) dynamics over `ExpSemigroup α`: exact
     continuous conservation, continuous semigroup law, steady-state anti-spam ceiling
     (`A(t) ≤ I / γ`), and first-passage threshold split conservation;
  4. Continuous Open-System Global Thermodynamic Law (`continuous_global_lyapunov_bound`):
     unifying exact open-system conservation with no-arbitrage Lexicon valuation.
-/

namespace OGMR.Theory
open OGMR
open scoped FieldOps

section ContinuousDynamics

variable {α : Type} [F : LinearOrderedField α]

/-! ## 1. Continuous-Time Cumulative Flux & Skorokhod Reflection -/

/-- A non-negative, non-decreasing cumulative measure trajectory on $t \in \alpha_{\ge 0}$.
Permitting $\text{val}(0) \ge 0$ unifies smooth continuous inflows ($A_{\text{in}}(t) = \int_0^t I(s)\,ds$)
and instantaneous Dirac impulses ($A_{\text{in}}(t) = Q_0 \cdot \mathbf{1}_{t \ge 0}$) inside a single
algebraic space. -/
structure CumulativeFlux (α : Type) [LinearOrderedField α] where
  val    : α → α
  nonneg : ∀ {t : α}, 𝟘 ≼ t → 𝟘 ≼ val t
  mono   : ∀ {s t : α}, 𝟘 ≼ s → s ≼ t → val s ≼ val t

/-- Capacity feasibility of a cumulative outflow trajectory $\Phi$:
- For finite capacity $B = b \ge 0$: $\Phi(0) = 0$ and $\Phi$ is $b$-Lipschitz on $[0, +\infty)$, i.e.,
  $\Phi(t) - \Phi(s) \le b \cdot (t - s)$ for all $0 \le s \le t$;
- For infinite capacity $B = +\infty$: unconstrained instantaneous transport is permitted. -/
def RateBounded (Φ : CumulativeFlux α) : Bandwidth α → Prop
  | .finite b =>
      Φ.val 𝟘 = 𝟘 ∧
      ∀ {s t : α}, 𝟘 ≼ s → s ≼ t → (Φ.val t ⊟ Φ.val s) ≼ b ⊠ (t ⊟ s)
  | .infinite => True

/-- Over a linearly ordered field $\alpha$, let $Q_0 \in \alpha$ be an initial buffer, let
$A_{\text{in}} : \alpha_{\ge 0} \to \alpha$ be a non-negative, non-decreasing cumulative inflow
trajectory (unifying continuous streams, piecewise inflows, and instantaneous impulses), and let
$B \in [0, +\infty]$ be a transport capacity. A pair $(Q, \Phi)$, where
$Q : \alpha_{\ge 0} \to \alpha$ is the buffered measure trajectory and
$\Phi : \alpha_{\ge 0} \to \alpha$ is a non-negative, non-decreasing cumulative outflow
trajectory, is a Continuous Skorokhod Solution if and only if it satisfies four axioms:

1. Exact conservation: $Q(t) + \Phi(t) = Q_0 + A_{\text{in}}(t)$ for all $t \ge 0$.
2. Non-negativity: $Q(t) \ge 0$ for all $t \ge 0$.
3. Capacity feasibility: for finite capacity $B = b$, $\Phi(0) = 0$ and
   $\Phi(t) - \Phi(s) \le b(t - s)$ for all $0 \le s \le t$; for $B = +\infty$, no rate
   constraint is imposed (instantaneous transport is permitted).
4. Maximality: for every non-negative, non-decreasing, capacity-feasible cumulative outflow
   $\Psi$ satisfying $\Psi(t) \le Q_0 + A_{\text{in}}(t)$ for all $t \ge 0$, we have
   $\Psi(t) \le \Phi(t)$ for all $t \ge 0$. -/
@[ogmr_def theoryConduit 10 conduit_skorokhod "Continuous-Time Skorokhod Reflection Conduit"]
structure IsSkorokhodSolution (Q0 : α) (Ain : CumulativeFlux α) (B : Bandwidth α)
    (Q : α → α) (Φ : CumulativeFlux α) : Prop where
  conservation : ∀ {t : α}, 𝟘 ≼ t → Q t ⊞ Φ.val t = Q0 ⊞ Ain.val t
  bufNonneg    : ∀ {t : α}, 𝟘 ≼ t → 𝟘 ≼ Q t
  rateBound    : RateBounded Φ B
  maximal      : ∀ (Ψ : CumulativeFlux α),
    RateBounded Ψ B →
    (∀ {t : α}, 𝟘 ≼ t → Ψ.val t ≼ Q0 ⊞ Ain.val t) →
    ∀ {t : α}, 𝟘 ≼ t → Ψ.val t ≼ Φ.val t

theorem skorokhod_outflow_le_supply {Q0 : α} {Ain : CumulativeFlux α} {B : Bandwidth α}
    {Q : α → α} {Φ : CumulativeFlux α} (h : IsSkorokhodSolution Q0 Ain B Q Φ)
    {t : α} (ht : 𝟘 ≼ t) : Φ.val t ≼ Q0 ⊞ Ain.val t := by
  have h0 := h.bufNonneg ht
  have h1 := add_le_add_right (Φ.val t) h0
  rw [F.zero_add, h.conservation ht] at h1
  exact h1

theorem continuous_skorokhod_unique {Q0 : α} {Ain : CumulativeFlux α} {B : Bandwidth α}
    {Q1 Q2 : α → α} {Φ1 Φ2 : CumulativeFlux α}
    (h1 : IsSkorokhodSolution Q0 Ain B Q1 Φ1)
    (h2 : IsSkorokhodSolution Q0 Ain B Q2 Φ2) :
    ∀ {t : α}, 𝟘 ≼ t → Φ1.val t = Φ2.val t ∧ Q1 t = Q2 t := by
  intro t ht
  have h12 : Φ1.val t ≼ Φ2.val t := h2.maximal Φ1 h1.rateBound (fun hs => skorokhod_outflow_le_supply h1 hs) ht
  have h21 : Φ2.val t ≼ Φ1.val t := h1.maximal Φ2 h2.rateBound (fun hs => skorokhod_outflow_le_supply h2 hs) ht
  have hphi : Φ1.val t = Φ2.val t := F.le_antisymm h12 h21
  have hq : Q1 t = Q2 t := by
    have hsum : Φ1.val t ⊞ Q1 t = Φ1.val t ⊞ Q2 t := by
      rw [F.add_comm (Φ1.val t) (Q1 t), h1.conservation ht,
          hphi, F.add_comm (Φ2.val t) (Q2 t), h2.conservation ht]
    exact add_left_cancel hsum
  exact ⟨hphi, hq⟩

theorem continuous_skorokhod_monotone_in_B {Q0 : α} {Ain : CumulativeFlux α} {B1 B2 : Bandwidth α}
    {Q1 Q2 : α → α} {Φ1 Φ2 : CumulativeFlux α}
    (hb : Bandwidth.le B1 B2)
    (h1 : IsSkorokhodSolution Q0 Ain B1 Q1 Φ1)
    (h2 : IsSkorokhodSolution Q0 Ain B2 Q2 Φ2) :
    ∀ {t : α}, 𝟘 ≼ t → Φ1.val t ≼ Φ2.val t ∧ Q2 t ≼ Q1 t := by
  intro t ht
  have hrb1_in_2 : RateBounded Φ1 B2 := by
    cases B1 with
    | infinite =>
      cases B2 with
      | infinite => trivial
      | finite _ => exact False.elim hb
    | finite b1 =>
      cases B2 with
      | infinite => trivial
      | finite b2 =>
        refine ⟨h1.rateBound.1, ?_⟩
        intro s u hs hsu
        have h1lip := h1.rateBound.2 hs hsu
        have hmul := mul_le_mul_of_nonneg_right hb (sub_nonneg_of_le hsu)
        exact F.le_trans h1lip hmul
  have hphi : Φ1.val t ≼ Φ2.val t := h2.maximal Φ1 hrb1_in_2 (fun hs => skorokhod_outflow_le_supply h1 hs) ht
  have hq : Q2 t ≼ Q1 t := by
    have hsub1 : Q1 t = (Q0 ⊞ Ain.val t) ⊟ Φ1.val t := by
      have h := congrArg (fun x => x ⊟ Φ1.val t) (h1.conservation ht)
      rwa [add_sub_cancel] at h
    have hsub2 : Q2 t = (Q0 ⊞ Ain.val t) ⊟ Φ2.val t := by
      have h := congrArg (fun x => x ⊟ Φ2.val t) (h2.conservation ht)
      rwa [add_sub_cancel] at h
    rw [hsub1, hsub2]
    exact sub_le_sub_left (Q0 ⊞ Ain.val t) hphi
  exact ⟨hphi, hq⟩

/-- Over any linearly ordered field $\alpha$, let $Q_0 \in \alpha$ and let $A_{\text{in}}$ be a
non-negative, non-decreasing cumulative inflow. Any two Continuous Skorokhod Solutions
$(Q_1, \Phi_1)$ and $(Q_2, \Phi_2)$ for the same capacity $B \in [0, +\infty]$ agree pointwise for
all $t \ge 0$: $\Phi_1(t) = \Phi_2(t)$ and $Q_1(t) = Q_2(t)$. Moreover, if $B_1 \le B_2$ in the
extended capacity order (with $+\infty$ as the top element), then any solutions $(Q_1, \Phi_1)$
for $B_1$ and $(Q_2, \Phi_2)$ for $B_2$ satisfy $\Phi_1(t) \le \Phi_2(t)$ and
$Q_2(t) \le Q_1(t)$ for all $t \ge 0$. -/
@[ogmr_prop conduit_skorokhod 10 "Uniqueness and Capacity Monotonicity"]
theorem continuous_skorokhod_unique_and_monotone (Q0 : α) (Ain : CumulativeFlux α) :
    (∀ (B : Bandwidth α) (Q1 Q2 : α → α) (Φ1 Φ2 : CumulativeFlux α),
      IsSkorokhodSolution Q0 Ain B Q1 Φ1 → IsSkorokhodSolution Q0 Ain B Q2 Φ2 →
      ∀ {t : α}, 𝟘 ≼ t → Φ1.val t = Φ2.val t ∧ Q1 t = Q2 t) ∧
    (∀ (B1 B2 : Bandwidth α) (Q1 Q2 : α → α) (Φ1 Φ2 : CumulativeFlux α),
      Bandwidth.le B1 B2 →
      IsSkorokhodSolution Q0 Ain B1 Q1 Φ1 → IsSkorokhodSolution Q0 Ain B2 Q2 Φ2 →
      ∀ {t : α}, 𝟘 ≼ t → Φ1.val t ≼ Φ2.val t ∧ Q2 t ≼ Q1 t) :=
  ⟨fun _ _ _ _ _ h1 h2 _ ht => continuous_skorokhod_unique h1 h2 ht,
   fun _ _ _ _ _ _ hb h1 h2 _ ht => continuous_skorokhod_monotone_in_B hb h1 h2 ht⟩

/-- Infinite-capacity transport ($B = +\infty$) admits the unique continuous Skorokhod solution
$\Phi(t) = Q_0 + A_{\text{in}}(t)$ and $Q(t) = 0$ for all $t \ge 0$ (instantaneous zero-buffer transport). -/
theorem continuous_skorokhod_infinite_exact {Q0 : α} (hQ0 : 𝟘 ≼ Q0) (Ain : CumulativeFlux α) :
    let Φ : CumulativeFlux α :=
      { val := fun t => Q0 ⊞ Ain.val t
      , nonneg := fun ht => by have := add_le_add hQ0 (Ain.nonneg ht); rwa [F.zero_add] at this
      , mono := fun hs hst => F.add_le_add_left Q0 (Ain.mono hs hst) }
    IsSkorokhodSolution Q0 Ain .infinite (fun _ => 𝟘) Φ := by
  dsimp only
  refine ⟨fun ht => F.zero_add _, fun _ => F.le_refl 𝟘, trivial, ?_⟩
  intro Ψ _ hle t ht
  exact hle ht

/-- Constant-rate cumulative inflow trajectory $A_{\text{in}}(t) = I \cdot t$. -/
def constInflowFlux (I : α) (hI : 𝟘 ≼ I) : CumulativeFlux α where
  val    := fun t => I ⊠ t
  nonneg := fun ht => F.mul_nonneg hI ht
  mono   := fun _ hst => mul_le_mul_of_nonneg_left hst hI

/-- Closed-form continuous Skorokhod outflow $\Phi^*(t) = \min(Q_0 + I t,\; b t)$ under constant inflow $I \ge 0$. -/
def constSkorokhodOut (Q0 I b : α) (hQ0 : 𝟘 ≼ Q0) (hI : 𝟘 ≼ I) (hb : 𝟘 ≼ b) : CumulativeFlux α where
  val    := fun t => fmin (Q0 ⊞ (I ⊠ t)) (b ⊠ t)
  nonneg := fun ht => le_fmin (by have := add_le_add hQ0 (F.mul_nonneg hI ht); rwa [F.zero_add] at this) (F.mul_nonneg hb ht)
  mono   := fun _ hst => fmin_le_fmin (F.add_le_add_left Q0 (mul_le_mul_of_nonneg_left hst hI)) (mul_le_mul_of_nonneg_left hst hb)

/-- Over any linearly ordered field $\alpha$, for any initial buffer $Q_0 \ge 0$, constant inflow
rate $I \ge 0$ (giving $A_{\text{in}}(t) = I t$), and finite capacity $b \ge 0$, the closed-form
trajectory

$$\Phi^*(t) = \min(Q_0 + I t,\; b t), \qquad Q^*(t) = (Q_0 + I t) - \Phi^*(t)$$

is the unique Continuous Skorokhod Solution on all $t \ge 0$, covering both saturated ($I \ge b$)
and draining ($I < b$) regimes. -/
@[ogmr_prop conduit_skorokhod 20 "Closed-Form Constant-Inflow Trajectory"]
theorem continuous_skorokhod_const_inflow_closed_form (Q0 I b : α)
    (hQ0 : 𝟘 ≼ Q0) (hI : 𝟘 ≼ I) (hb : 𝟘 ≼ b) :
    let Ain := constInflowFlux I hI
    let Φ   := constSkorokhodOut Q0 I b hQ0 hI hb
    let Q   := fun t => (Q0 ⊞ (I ⊠ t)) ⊟ Φ.val t
    IsSkorokhodSolution Q0 Ain (.finite b) Q Φ := by
  dsimp only [constInflowFlux, constSkorokhodOut]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _
    exact sub_add_cancel (Q0 ⊞ (I ⊠ t)) (fmin (Q0 ⊞ (I ⊠ t)) (b ⊠ t))
  · intro t _
    exact sub_nonneg_of_le (fmin_le_left (Q0 ⊞ (I ⊠ t)) (b ⊠ t))
  · refine ⟨?_, ?_⟩
    · dsimp only
      rw [mul_zero, mul_zero, add_zero]
      exact fmin_eq_right hQ0
    · intro s t hs hst
      dsimp only
      cases F.le_total (Q0 ⊞ (I ⊠ s)) (b ⊠ s) with
      | inl hs_le =>
        -- Draining regime at s: Q0 + I*s ≤ b*s. Split on s = 0 vs s > 0.
        rw [fmin_eq_left hs_le]
        cases LinearOrderedField.decEq s 𝟘 with
        | isTrue hs0 =>
          subst hs0
          rw [mul_zero, mul_zero, add_zero] at hs_le
          have hQ0_0 : Q0 = 𝟘 := F.le_antisymm hs_le hQ0
          rw [hQ0_0, mul_zero, add_zero, sub_zero, sub_zero]
          exact fmin_le_right (𝟘 ⊞ (I ⊠ t)) (b ⊠ t)
        | isFalse hs_ne =>
          have hs_pos : 𝟘 ≺ s := ⟨hs, fun h => hs_ne h.symm⟩
          have hI_le_b : I ≼ b := by
            have h0 : I ⊠ s ≼ Q0 ⊞ (I ⊠ s) := by
              have := add_le_add_right (I ⊠ s) hQ0
              rwa [F.zero_add] at this
            exact le_of_mul_le_mul_right (F.le_trans h0 hs_le) hs_pos
          have hle1 : fmin (Q0 ⊞ (I ⊠ t)) (b ⊠ t) ⊟ (Q0 ⊞ (I ⊠ s)) ≼
                      (Q0 ⊞ (I ⊠ t)) ⊟ (Q0 ⊞ (I ⊠ s)) :=
            sub_le_sub_right _ (fmin_le_left _ _)
          rw [add_sub_add_left, ← mul_sub] at hle1
          exact F.le_trans hle1 (mul_le_mul_of_nonneg_right hI_le_b (sub_nonneg_of_le hst))
      | inr hs_ge =>
        -- Saturated regime at s: b*s ≤ Q0 + I*s
        rw [fmin_eq_right hs_ge]
        have hle1 : fmin (Q0 ⊞ (I ⊠ t)) (b ⊠ t) ⊟ (b ⊠ s) ≼ (b ⊠ t) ⊟ (b ⊠ s) :=
          sub_le_sub_right (b ⊠ s) (fmin_le_right _ _)
        rwa [← mul_sub] at hle1
  · intro Ψ hrb hle t ht
    have h1 : Ψ.val t ≼ Q0 ⊞ (I ⊠ t) := hle ht
    have h2 : Ψ.val t ≼ b ⊠ t := by
      have hlip := hrb.2 (F.le_refl 𝟘) ht
      rw [hrb.1, sub_zero, sub_zero] at hlip
      exact hlip
    exact le_fmin h1 h2

/-! ## 2. Continuous-Time Leaky Integrate-and-Fire (LIF) Dynamics -/

/-- Continuous-time LIF state at time $t \ge 0$ under constant inflow $I \ge 0$ and leak $\gamma > 0$:
$$A_{\text{LIF}}(t) = \text{decay}(\gamma t)\,A_0 + \frac{1 - \text{decay}(\gamma t)}{\gamma}\,I$$ -/
def contLifState [E : ExpSemigroup α] (gamma I A0 t : α) : α :=
  (E.decay (gamma ⊠ t) ⊠ A0) ⊞ (((𝟙 ⊟ E.decay (gamma ⊠ t)) ⊘ gamma) ⊠ I)

/-- Continuous-time cumulative LIF leakage on $[0, t]$:
$$L_{\text{LIF}}(t) = (A_0 + I t) - A_{\text{LIF}}(t)$$ -/
def contLifLeak [E : ExpSemigroup α] (gamma I A0 t : α) : α :=
  (A0 ⊞ (I ⊠ t)) ⊟ contLifState gamma I A0 t

/-- Over any linearly ordered field $\alpha$ equipped with an exponential decay semigroup, for every
leak rate $\gamma > 0$, arbitrary scalars $A_0, I \in \alpha$, and times $t_1, t_2 \ge 0$, the
continuous LIF state $A(t) = e^{-\gamma t} A_0 + \frac{I}{\gamma}\left(1 - e^{-\gamma t}\right)$
and cumulative leakage $L(t) = A_0 + I t - A(t)$ satisfy:

1. Exact algebraic conservation: $A(t_1) + L(t_1) = A_0 + I t_1$.
2. Exact semigroup composition: evolving over $[0, t_1]$ to state $A_1 = A(t_1)$ and then over
   $[t_1, t_1 + t_2]$ from initial state $A_1$ yields the same final state $A(t_1 + t_2)$ and
   the same cumulative leakage $L(t_1) + L_{\text{post}}(t_2) = L(t_1 + t_2)$ as a single
   evolution over $[0, t_1 + t_2]$ (where $L_{\text{post}}(t_2) = A_1 + I t_2 - A(t_1 + t_2)$).
3. Steady-state ceiling: if $A_0 \le I / \gamma$, then $A(t_1) \le I / \gamma$. In particular,
   whenever $I / \gamma < \Theta$, the charge stays strictly below threshold $\Theta$. -/
@[ogmr_prop lif_semigroup 10 "LIF Conservation, Semigroup Law, and Ceiling"]
theorem continuous_lif_properties [E : ExpSemigroup α]
    (gamma I A0 t1 t2 : α) (hgamma : 𝟘 ≺ gamma) (ht1 : 𝟘 ≼ t1) (ht2 : 𝟘 ≼ t2) :
    (contLifState gamma I A0 t1 ⊞ contLifLeak gamma I A0 t1 = A0 ⊞ (I ⊠ t1)) ∧
    (contLifState gamma I (contLifState gamma I A0 t1) t2 = contLifState gamma I A0 (t1 ⊞ t2)) ∧
    (contLifLeak gamma I A0 t1 ⊞ contLifLeak gamma I (contLifState gamma I A0 t1) t2 =
      contLifLeak gamma I A0 (t1 ⊞ t2)) ∧
    (A0 ≼ I ⊘ gamma → contLifState gamma I A0 t1 ≼ I ⊘ gamma) := by
  have hg0 : gamma ≠ 𝟘 := fun h => hgamma.2 h.symm
  have hgt1 : 𝟘 ≼ gamma ⊠ t1 := F.mul_nonneg hgamma.1 ht1
  have hgt2 : 𝟘 ≼ gamma ⊠ t2 := F.mul_nonneg hgamma.1 ht2
  have hdec : E.decay (gamma ⊠ (t1 ⊞ t2)) = E.decay (gamma ⊠ t1) ⊠ E.decay (gamma ⊠ t2) := by
    rw [F.mul_add, E.decay_add (gamma ⊠ t1) (gamma ⊠ t2) hgt1 hgt2]
  have hcons : contLifState gamma I A0 t1 ⊞ contLifLeak gamma I A0 t1 = A0 ⊞ (I ⊠ t1) := by
    unfold contLifLeak
    rw [F.add_comm, sub_add_cancel]
  have hsemiA : contLifState gamma I (contLifState gamma I A0 t1) t2 = contLifState gamma I A0 (t1 ⊞ t2) := by
    unfold contLifState fdiv
    rw [hdec, F.mul_add, ← F.mul_assoc (E.decay (gamma ⊠ t2)), F.mul_comm (E.decay (gamma ⊠ t2)) (E.decay (gamma ⊠ t1)), F.add_assoc]
    congr 1
    let a1 := E.decay (gamma ⊠ t1)
    let a2 := E.decay (gamma ⊠ t2)
    calc a2 ⊠ (((𝟙 ⊟ a1) ⊠ LinearOrderedField.inv gamma) ⊠ I) ⊞
           (((𝟙 ⊟ a2) ⊠ LinearOrderedField.inv gamma) ⊠ I)
        = ((a2 ⊠ (𝟙 ⊟ a1)) ⊠ LinearOrderedField.inv gamma) ⊠ I ⊞
           (((𝟙 ⊟ a2) ⊠ LinearOrderedField.inv gamma) ⊠ I) := by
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
  have hsemiL : contLifLeak gamma I A0 t1 ⊞ contLifLeak gamma I (contLifState gamma I A0 t1) t2 =
                contLifLeak gamma I A0 (t1 ⊞ t2) := by
    unfold contLifLeak
    rw [hsemiA, F.mul_add]
    let A1 := contLifState gamma I A0 t1
    let AT := contLifState gamma I A0 (t1 ⊞ t2)
    have hadd : (((A0 ⊞ (I ⊠ t1)) ⊟ A1) ⊞ ((A1 ⊞ (I ⊠ t2)) ⊟ AT)) ⊞ AT =
                ((A0 ⊞ ((I ⊠ t1) ⊞ (I ⊠ t2))) ⊟ AT) ⊞ AT := by
      rw [sub_add_cancel, F.add_assoc, sub_add_cancel]
      calc ((A0 ⊞ (I ⊠ t1)) ⊟ A1) ⊞ (A1 ⊞ (I ⊠ t2))
          = (((A0 ⊞ (I ⊠ t1)) ⊟ A1) ⊞ A1) ⊞ (I ⊠ t2) := (F.add_assoc _ _ _).symm
        _ = (A0 ⊞ (I ⊠ t1)) ⊞ (I ⊠ t2) := by rw [sub_add_cancel]
        _ = A0 ⊞ ((I ⊠ t1) ⊞ (I ⊠ t2)) := F.add_assoc _ _ _
    rw [F.add_comm _ AT, F.add_comm ((A0 ⊞ ((I ⊠ t1) ⊞ (I ⊠ t2))) ⊟ AT) AT] at hadd
    exact add_left_cancel hadd
  refine ⟨hcons, hsemiA, hsemiL, ?_⟩
  intro hA0
  unfold contLifState
  let d := E.decay (gamma ⊠ t1)
  have hd0 : 𝟘 ≼ d := (E.decay_pos (gamma ⊠ t1) hgt1).1
  have h1 : d ⊠ A0 ≼ d ⊠ (I ⊘ gamma) := mul_le_mul_of_nonneg_left hA0 hd0
  have h2 : ((𝟙 ⊟ d) ⊘ gamma) ⊠ I = (𝟙 ⊟ d) ⊠ (I ⊘ gamma) := by
    unfold fdiv
    rw [F.mul_assoc, F.mul_comm (LinearOrderedField.inv gamma) I, ← F.mul_assoc, F.mul_assoc]
  rw [h2]
  have h3 := add_le_add_right ((𝟙 ⊟ d) ⊠ (I ⊘ gamma)) h1
  have hsum : (d ⊠ (I ⊘ gamma)) ⊞ ((𝟙 ⊟ d) ⊠ (I ⊘ gamma)) = I ⊘ gamma := by
    rw [← add_mul, F.add_comm d, sub_add_cancel, F.one_mul]
  rwa [hsum] at h3

theorem contLifState_nonneg [E : ExpSemigroup α] (gamma I A0 t : α)
    (hgamma : 𝟘 ≺ gamma) (hI : 𝟘 ≼ I) (hA0 : 𝟘 ≼ A0) (ht : 𝟘 ≼ t) :
    𝟘 ≼ contLifState gamma I A0 t := by
  unfold contLifState
  have hgt : 𝟘 ≼ gamma ⊠ t := F.mul_nonneg hgamma.1 ht
  have h1 : 𝟘 ≼ E.decay (gamma ⊠ t) ⊠ A0 := F.mul_nonneg (E.decay_pos _ hgt).1 hA0
  have h2 : 𝟘 ≼ ((𝟙 ⊟ E.decay (gamma ⊠ t)) ⊘ gamma) ⊠ I :=
    F.mul_nonneg (div_nonneg (sub_nonneg_of_le (decay_le_one hgt)) hgamma) hI
  have h := add_le_add h1 h2
  rwa [F.zero_add] at h

theorem contLifLeak_nonneg [E : ExpSemigroup α] (gamma I A0 t : α)
    (hgamma : 𝟘 ≺ gamma) (hI : 𝟘 ≼ I) (hA0 : 𝟘 ≼ A0) (ht : 𝟘 ≼ t) :
    𝟘 ≼ contLifLeak gamma I A0 t := by
  unfold contLifLeak contLifState
  have hgt : 𝟘 ≼ gamma ⊠ t := F.mul_nonneg hgamma.1 ht
  have hg0 : gamma ≠ 𝟘 := fun h => hgamma.2 h.symm
  have h1 : E.decay (gamma ⊠ t) ⊠ A0 ≼ A0 := by
    have := mul_le_mul_of_nonneg_right (decay_le_one hgt) hA0
    rwa [F.one_mul] at this
  have h2 : ((𝟙 ⊟ E.decay (gamma ⊠ t)) ⊘ gamma) ⊠ I ≼ I ⊠ t := by
    have hdec : 𝟙 ⊟ E.decay (gamma ⊠ t) ≼ gamma ⊠ t := by
      have hlow := one_sub_le_decay hgt
      have hsub := sub_le_sub_left (𝟙 : α) hlow
      have hsimp : (𝟙 : α) ⊟ (𝟙 ⊟ (gamma ⊠ t)) = gamma ⊠ t := by
        have ha : ((𝟙 : α) ⊟ (𝟙 ⊟ (gamma ⊠ t))) ⊞ (𝟙 ⊟ (gamma ⊠ t)) =
                  (gamma ⊠ t) ⊞ (𝟙 ⊟ (gamma ⊠ t)) := by
          rw [sub_add_cancel, F.add_comm (gamma ⊠ t), sub_add_cancel]
        rw [F.add_comm _ (𝟙 ⊟ (gamma ⊠ t)), F.add_comm (gamma ⊠ t)] at ha
        exact add_left_cancel ha
      rwa [hsimp] at hsub
    have hdiv : (𝟙 ⊟ E.decay (gamma ⊠ t)) ⊘ gamma ≼ t := by
      have h' := div_le_div_of_nonneg_right hdec hgamma
      have hrhs : (gamma ⊠ t) ⊘ gamma = t := by rw [F.mul_comm gamma t, mul_div_cancel t gamma hg0]
      rwa [hrhs] at h'
    have hmul := mul_le_mul_of_nonneg_right hdiv hI
    rwa [F.mul_comm t I] at hmul
  exact sub_nonneg_of_le (add_le_add h1 h2)

theorem contLifState_strictMono_of_lt_steady [E : ExpSemigroup α] (gamma I A0 t1 t2 : α)
    (hgamma : 𝟘 ≺ gamma) (hA0 : A0 ≺ I ⊘ gamma) (ht1 : 𝟘 ≼ t1) (ht12 : t1 ≺ t2) :
    contLifState gamma I A0 t1 ≺ contLifState gamma I A0 t2 := by
  have hgt1 : 𝟘 ≼ gamma ⊠ t1 := F.mul_nonneg hgamma.1 ht1
  have hgt12 : gamma ⊠ t1 ≺ gamma ⊠ t2 := mul_lt_mul_of_pos_left ht12 hgamma
  have hd_lt : E.decay (gamma ⊠ t2) ≺ E.decay (gamma ⊠ t1) := decay_strictAnti hgt1 hgt12
  have hrew : ∀ t : α, contLifState gamma I A0 t = (I ⊘ gamma) ⊟ (E.decay (gamma ⊠ t) ⊠ ((I ⊘ gamma) ⊟ A0)) := by
    intro t
    unfold contLifState
    have hterm : ((𝟙 ⊟ E.decay (gamma ⊠ t)) ⊘ gamma) ⊠ I = (𝟙 ⊟ E.decay (gamma ⊠ t)) ⊠ (I ⊘ gamma) := by
      unfold fdiv
      rw [F.mul_assoc, F.mul_comm (LinearOrderedField.inv gamma) I, ← F.mul_assoc, F.mul_assoc]
    rw [hterm, sub_mul, F.one_mul, mul_sub]
    have ha : ((E.decay (gamma ⊠ t) ⊠ A0) ⊞ ((I ⊘ gamma) ⊟ (E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma)))) ⊞
              ((E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma)) ⊟ (E.decay (gamma ⊠ t) ⊠ A0)) =
              ((I ⊘ gamma) ⊟ ((E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma)) ⊟ (E.decay (gamma ⊠ t) ⊠ A0))) ⊞
              ((E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma)) ⊟ (E.decay (gamma ⊠ t) ⊠ A0)) := by
      rw [sub_add_cancel]
      calc ((E.decay (gamma ⊠ t) ⊠ A0) ⊞ ((I ⊘ gamma) ⊟ (E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma)))) ⊞
             ((E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma)) ⊟ (E.decay (gamma ⊠ t) ⊠ A0))
          = ((I ⊘ gamma) ⊟ (E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma))) ⊞
              ((E.decay (gamma ⊠ t) ⊠ A0) ⊞ ((E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma)) ⊟ (E.decay (gamma ⊠ t) ⊠ A0))) := by
              rw [F.add_comm (E.decay (gamma ⊠ t) ⊠ A0) ((I ⊘ gamma) ⊟ _), F.add_assoc]
        _ = ((I ⊘ gamma) ⊟ (E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma))) ⊞ (E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma)) := by
              rw [F.add_comm (E.decay (gamma ⊠ t) ⊠ A0), sub_add_cancel]
        _ = I ⊘ gamma := sub_add_cancel _ _
    rw [F.add_comm _ ((E.decay (gamma ⊠ t) ⊠ (I ⊘ gamma)) ⊟ (E.decay (gamma ⊠ t) ⊠ A0)),
        F.add_comm ((I ⊘ gamma) ⊟ _)] at ha
    exact add_left_cancel ha
  rw [hrew t1, hrew t2]
  have hmul : E.decay (gamma ⊠ t2) ⊠ ((I ⊘ gamma) ⊟ A0) ≺ E.decay (gamma ⊠ t1) ⊠ ((I ⊘ gamma) ⊟ A0) :=
    mul_lt_mul_of_pos_right hd_lt (sub_pos_of_lt hA0)
  refine ⟨sub_le_sub_left (I ⊘ gamma) hmul.1, ?_⟩
  intro heq
  have h1 := congrArg (fun x => (I ⊘ gamma) ⊟ x) heq
  have hinv : ∀ a b : α, a ⊟ (a ⊟ b) = b := fun a b => by
    have h0 : (a ⊟ (a ⊟ b)) ⊞ (a ⊟ b) = b ⊞ (a ⊟ b) := by
      rw [sub_add_cancel, F.add_comm b, sub_add_cancel]
    rw [F.add_comm _ (a ⊟ b), F.add_comm b (a ⊟ b)] at h0
    exact add_left_cancel h0
  rw [hinv, hinv] at h1
  exact hmul.2 h1.symm

/-- Over any linearly ordered field $\alpha$ equipped with an exponential decay semigroup, suppose
the continuous LIF state satisfies $A(\tau_0) = \Theta$ at time $\tau_0$, and let
$A^{\text{post}}(\delta)$ and $L^{\text{post}}(\delta)$ denote the post-reset LIF state and
leakage starting from reset charge $0$ over duration $\delta$:

1. Algebraic threshold-split conservation (for arbitrary $\gamma, I, A_0, \Theta, \tau_0, \delta \in \alpha$
   with $A(\tau_0) = \Theta$): emitting quantum $\Theta$ at $\tau_0$ and resetting the state to
   $0$ preserves total measure across $[0, \tau_0]$ and $[\tau_0, \tau_0 + \delta]$:
   $$L(\tau_0) + \Theta + L^{\text{post}}(\delta) + A^{\text{post}}(\delta) = A_0 + I(\tau_0 + \delta).$$
2. Non-negative leakage and crossing-time lower bound: under the physical non-negativity
   hypotheses $\gamma > 0$, $I \ge 0$, $A_0 \ge 0$, and $\tau_0 \ge 0$, cumulative leakage obeys
   $L(\tau_0) \ge 0$, and whenever $I > 0$ the crossing time satisfies
   $\frac{\Theta - A_0}{I} \le \tau_0$.
3. First-passage uniqueness: whenever $\gamma > 0$ and $A_0 < I / \gamma$, $A(t)$ is strictly
   increasing on $t \ge 0$, so any two crossing times $\tau_1, \tau_2 \ge 0$ with
   $A(\tau_1) = \Theta = A(\tau_2)$ satisfy $\tau_1 = \tau_2$. -/
@[ogmr_prop lif_semigroup 20 "First-Passage Uniqueness and Threshold Split"]
theorem continuous_lif_threshold_split [E : ExpSemigroup α]
    (gamma I A0 Theta tau0 delta : α)
    (hcross : contLifState gamma I A0 tau0 = Theta) :
    let leak1 := contLifLeak gamma I A0 tau0
    let Aend  := contLifState gamma I 𝟘 delta
    let leak2 := contLifLeak gamma I 𝟘 delta
    (((leak1 ⊞ Theta) ⊞ leak2) ⊞ Aend = A0 ⊞ (I ⊠ (tau0 ⊞ delta))) ∧
    (𝟘 ≺ gamma → 𝟘 ≼ I → 𝟘 ≼ A0 → 𝟘 ≼ tau0 →
      𝟘 ≼ leak1 ∧ (𝟘 ≺ I → (Theta ⊟ A0) ⊘ I ≼ tau0)) ∧
    (𝟘 ≺ gamma → A0 ≺ I ⊘ gamma →
      ∀ tau1 tau2 : α, 𝟘 ≼ tau1 → 𝟘 ≼ tau2 →
      contLifState gamma I A0 tau1 = Theta → contLifState gamma I A0 tau2 = Theta → tau1 = tau2) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [contLifLeak]
    rw [hcross, F.zero_add, F.add_assoc ((A0 ⊞ (I ⊠ tau0)) ⊟ Theta ⊞ Theta), sub_add_cancel,
        sub_add_cancel, F.mul_add, F.add_assoc]
  · intro hgamma hI hA0 htau0
    have hleak : 𝟘 ≼ contLifLeak gamma I A0 tau0 := contLifLeak_nonneg gamma I A0 tau0 hgamma hI hA0 htau0
    refine ⟨hleak, ?_⟩
    intro hIpos
    have hle : Theta ≼ A0 ⊞ (I ⊠ tau0) := by
      have h := le_of_sub_nonneg hleak
      rwa [hcross] at h
    have hsub : Theta ⊟ A0 ≼ I ⊠ tau0 := by
      have h := sub_le_sub_right A0 hle
      rwa [F.add_comm A0 (I ⊠ tau0), add_sub_cancel] at h
    have hdiv := div_le_div_of_nonneg_right hsub hIpos
    have hI0 : I ≠ 𝟘 := fun h => hIpos.2 h.symm
    rwa [F.mul_comm I tau0, mul_div_cancel tau0 I hI0] at hdiv
  · intro hgamma hA0 tau1 tau2 ht1 ht2 h1 h2
    cases F.le_total tau1 tau2 with
    | inl h12 =>
      cases LinearOrderedField.decEq tau1 tau2 with
      | isTrue heq => exact heq
      | isFalse hne =>
        have hlt := contLifState_strictMono_of_lt_steady gamma I A0 tau1 tau2 hgamma hA0 ht1 ⟨h12, hne⟩
        rw [h1, h2] at hlt
        exact False.elim (lt_irrefl Theta hlt)
    | inr h21 =>
      cases LinearOrderedField.decEq tau2 tau1 with
      | isTrue heq => exact heq.symm
      | isFalse hne =>
        have hlt := contLifState_strictMono_of_lt_steady gamma I A0 tau2 tau1 hgamma hA0 ht2 ⟨h21, hne⟩
        rw [h1, h2] at hlt
        exact False.elim (lt_irrefl Theta hlt)

/-! ## 3. Continuous Open-System Global Conservation & Thermodynamic Lyapunov Law -/

/-- Sum over all measure indices `Fin nM` in an arbitrary linearly ordered field `α`. -/
def sumFin {nM : Nat} (f : Fin nM → α) : α :=
  sumList ((List.finRange nM).map f)

theorem sumFin_add {nM : Nat} (f g : Fin nM → α) :
    sumFin (fun m => f m ⊞ g m) = sumFin f ⊞ sumFin g := by
  unfold sumFin
  have h : ∀ (l : List (Fin nM)),
      sumList (l.map (fun m => f m ⊞ g m)) = sumList (l.map f) ⊞ sumList (l.map g) := by
    intro l; induction l with
    | nil => simp [sumList, add_zero]
    | cons x xs ih =>
      simp only [List.map_cons, sumList, ih]
      rw [F.add_assoc (f x), ← F.add_assoc (g x), F.add_comm (g x) (sumList (xs.map f)),
          F.add_assoc (sumList (xs.map f)), ← F.add_assoc (f x)]
  exact h (List.finRange nM)

/-- Continuous-time open-system balance trajectories over a closed Lexicon of $n_M$ measures:
at every continuous time $t \ge 0$ and for every measure $m$,

$$\Phi_{\text{in}, m}(t) + \Phi_{\text{convIn}, m}(t) = \Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t) + \Phi_{\text{convOut}, m}(t)$$

and under any valid no-arbitrage Lexicon valuation $V : M \to \alpha_{>0}$, net conversion value
is non-increasing ($\sum_m V(m)\,\Phi_{\text{convIn}, m}(t) \le \sum_m V(m)\,\Phi_{\text{convOut}, m}(t)$). -/
structure ContinuousOpenBalance (nM : Nat) (α : Type) [LinearOrderedField α] where
  inflow    : Fin nM → α → α
  convIn    : Fin nM → α → α
  convOut   : Fin nM → α → α
  absorbed  : Fin nM → α → α
  held      : Fin nM → α → α
  diss      : Fin nM → α → α
  balanced  : ∀ (m : Fin nM) {t : α}, 𝟘 ≼ t →
    inflow m t ⊞ convIn m t = ((absorbed m t ⊞ held m t) ⊞ diss m t) ⊞ convOut m t

/-- Over any linearly ordered field $\alpha$, suppose an open system over a finite measure set $M$
satisfies the per-measure continuous conservation balance for every $m \in M$ at time $t \ge 0$:

$$\Phi_{\text{in}, m}(t) + \Phi_{\text{convIn}, m}(t) = \Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t) + \Phi_{\text{convOut}, m}(t).$$

For any valuation $V : M \to \alpha$ satisfying the valued conversion-dissipation inequality at
time $t$,

$$\sum_{m \in M} V(m)\,\Phi_{\text{convIn}, m}(t) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{convOut}, m}(t)$$

(which holds automatically whenever $V : M \to \alpha_{>0}$ is a no-arbitrage lexicon valuation
and conversion fluxes arise from non-negative edge fluxes over $E_{\text{conv}}$), summing across
all measures yields the global Lyapunov inequality:

$$\sum_{m \in M} V(m)\,\Big(\Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t)\Big) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{in}, m}(t).$$

No network topology, conversion cycle, or boundary interaction can create net valued measure at
any continuous time $t \ge 0$. -/
@[ogmr_unit theoryBoundary 20 boundary_thermo "Continuous Open-System Thermodynamic Law"]
theorem continuous_global_lyapunov_bound {nM : Nat}
    (bal : ContinuousOpenBalance nM α) (V : Fin nM → α)
    (t : α) (ht : 𝟘 ≼ t)
    (hconv : sumFin (fun m => V m ⊠ bal.convIn m t) ≼ sumFin (fun m => V m ⊠ bal.convOut m t)) :
    sumFin (fun m => V m ⊠ ((bal.absorbed m t ⊞ bal.held m t) ⊞ bal.diss m t)) ≼
    sumFin (fun m => V m ⊠ bal.inflow m t) := by
  have heq_m : ∀ m : Fin nM,
      (V m ⊠ bal.inflow m t) ⊞ (V m ⊠ bal.convIn m t) =
      (V m ⊠ ((bal.absorbed m t ⊞ bal.held m t) ⊞ bal.diss m t)) ⊞ (V m ⊠ bal.convOut m t) := by
    intro m
    rw [← F.mul_add, ← F.mul_add, bal.balanced m ht]
  have hsum :
      sumFin (fun m => V m ⊠ bal.inflow m t) ⊞ sumFin (fun m => V m ⊠ bal.convIn m t) =
      sumFin (fun m => V m ⊠ ((bal.absorbed m t ⊞ bal.held m t) ⊞ bal.diss m t)) ⊞
      sumFin (fun m => V m ⊠ bal.convOut m t) := by
    rw [← sumFin_add, ← sumFin_add]
    unfold sumFin
    congr 1
    apply List.map_congr_left
    intro m _
    exact heq_m m
  have hle :
      sumFin (fun m => V m ⊠ ((bal.absorbed m t ⊞ bal.held m t) ⊞ bal.diss m t)) ⊞
      sumFin (fun m => V m ⊠ bal.convOut m t) ≼
      sumFin (fun m => V m ⊠ bal.inflow m t) ⊞ sumFin (fun m => V m ⊠ bal.convOut m t) := by
    rw [← hsum]
    exact F.add_le_add_left (sumFin (fun m => V m ⊠ bal.inflow m t)) hconv
  have hsub := add_le_add_right (⊝sumFin (fun m => V m ⊠ bal.convOut m t)) hle
  rw [F.add_assoc, F.add_assoc, F.add_neg_cancel, add_zero, add_zero] at hsub
  exact hsub

/-- Cumulative continuous conversion-inflow flux for measure `m` across a list of `ConvEdge`s
    driven by non-negative cumulative edge flows `edgeFlux` (`∑_{e.v = m} e.rate · Φ_e`). -/
def convEdgesInFlux {nM : Nat} (edges : List (ConvEdge nM α × α)) (m : Fin nM) : α :=
  sumList (edges.map (fun ef => if ef.1.v = m then ef.1.rate ⊠ ef.2 else 𝟘))

/-- Cumulative continuous conversion-outflow flux for measure `m` across a list of `ConvEdge`s
    driven by non-negative cumulative edge flows `edgeFlux` (`∑_{e.u = m} (1 - e.loss) · Φ_e`). -/
def convEdgesOutFlux {nM : Nat} (edges : List (ConvEdge nM α × α)) (m : Fin nM) : α :=
  sumList (edges.map (fun ef => if ef.1.u = m then (𝟙 ⊟ ef.1.loss) ⊠ ef.2 else 𝟘))

private theorem sumFin_ite_eq {nM : Nat} (k : Fin nM) (v : α) :
    sumFin (fun m : Fin nM => if k = m then v else 𝟘) = v := by
  unfold sumFin
  have hgen : ∀ (l : List (Fin nM)), l.Nodup →
      sumList (l.map (fun m => if k = m then v else 𝟘)) = if k ∈ l then v else 𝟘 := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, sumList, ih hnd.2]
      by_cases hkx : k = x
      · subst hkx
        have hnot : k ∉ xs := hnd.1
        simp only [↓reduceIte, hnot, List.mem_cons, true_or, add_zero]
      · simp only [hkx, ↓reduceIte, F.zero_add, List.mem_cons, false_or]
  have h := hgen (List.finRange nM) (List.nodup_finRange nM)
  simpa only [List.mem_finRange, ↓reduceIte] using h

private theorem sumFin_mul_ite {nM : Nat} (V : Fin nM → α) (k : Fin nM) (w : α) :
    sumFin (fun m : Fin nM => V m ⊠ (if k = m then w else 𝟘)) = V k ⊠ w := by
  have heq : (fun m : Fin nM => V m ⊠ (if k = m then w else 𝟘)) =
             (fun m : Fin nM => if k = m then V k ⊠ w else 𝟘) := by
    funext m; by_cases h : k = m
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte, mul_zero]
  rw [heq]; exact sumFin_ite_eq k (V k ⊠ w)

/-- **Tier 0 Lexicon → ContinuousFlow Direct Coupling**:
    For ANY no-arbitrage Lexicon valuation `IsValidValuation lexEdges V` (`OGMR.Theory.Lexicon`)
    and ANY non-negative continuous cumulative conversion edge fluxes `ef ∈ fluxEdges`,
    total valued conversion inflow is universally bounded by total valued conversion outflow:
    `∑_m V(m) · convEdgesInFlux(m) ≤ ∑_m V(m) · convEdgesOutFlux(m)`. -/
theorem continuous_lexicon_conv_dissipative {nM : Nat}
    (lexEdges : List (ConvEdge nM α)) (V : Fin nM → α)
    (hval : IsValidValuation lexEdges V)
    (fluxEdges : List (ConvEdge nM α × α))
    (hmem : ∀ ef ∈ fluxEdges, ef.1 ∈ lexEdges)
    (hnn : ∀ ef ∈ fluxEdges, 𝟘 ≼ ef.2) :
    sumFin (fun m => V m ⊠ convEdgesInFlux fluxEdges m) ≼
    sumFin (fun m => V m ⊠ convEdgesOutFlux fluxEdges m) := by
  induction fluxEdges with
  | nil =>
    have h0 : ∀ m : Fin nM, V m ⊠ (𝟘 : α) = 𝟘 := fun m => mul_zero (V m)
    simp only [convEdgesInFlux, convEdgesOutFlux, List.map_nil, sumList, h0]
    exact F.le_refl _
  | cons ef rest ih =>
    have hef_mem : ef.1 ∈ lexEdges := hmem ef (List.Mem.head _)
    have hef_nn : 𝟘 ≼ ef.2 := hnn ef (List.Mem.head _)
    have hrest := ih (fun x hx => hmem x (List.Mem.tail _ hx)) (fun x hx => hnn x (List.Mem.tail _ hx))
    have hstep_in : sumFin (fun m => V m ⊠ convEdgesInFlux (ef :: rest) m) =
        (V ef.1.v ⊠ (ef.1.rate ⊠ ef.2)) ⊞ sumFin (fun m => V m ⊠ convEdgesInFlux rest m) := by
      have hfn : (fun m => V m ⊠ convEdgesInFlux (ef :: rest) m) =
          (fun m => (V m ⊠ (if ef.1.v = m then ef.1.rate ⊠ ef.2 else 𝟘)) ⊞ (V m ⊠ convEdgesInFlux rest m)) := by
        funext m; simp only [convEdgesInFlux, List.map_cons, sumList, F.mul_add]
      rw [hfn, sumFin_add, sumFin_mul_ite]
    have hstep_out : sumFin (fun m => V m ⊠ convEdgesOutFlux (ef :: rest) m) =
        (V ef.1.u ⊠ ((𝟙 ⊟ ef.1.loss) ⊠ ef.2)) ⊞ sumFin (fun m => V m ⊠ convEdgesOutFlux rest m) := by
      have hfn : (fun m => V m ⊠ convEdgesOutFlux (ef :: rest) m) =
          (fun m => (V m ⊠ (if ef.1.u = m then (𝟙 ⊟ ef.1.loss) ⊠ ef.2 else 𝟘)) ⊞ (V m ⊠ convEdgesOutFlux rest m)) := by
        funext m; simp only [convEdgesOutFlux, List.map_cons, sumList, F.mul_add]
      rw [hfn, sumFin_add, sumFin_mul_ite]
    rw [hstep_in, hstep_out]
    have hval_e : V ef.1.v ⊠ ef.1.rate ≼ V ef.1.u ⊠ (𝟙 ⊟ ef.1.loss) := by
      have h0 := add_le_add_right (⊝(ef.1.loss ⊠ V ef.1.u)) (hval.2 ef.1 hef_mem)
      rw [F.add_comm (ef.1.loss ⊠ V ef.1.u) (ef.1.rate ⊠ V ef.1.v),
          F.add_assoc, F.add_neg_cancel, add_zero, ← F.sub_eq_add_neg,
          F.mul_comm ef.1.rate (V ef.1.v)] at h0
      have hrhs : V ef.1.u ⊟ (ef.1.loss ⊠ V ef.1.u) = V ef.1.u ⊠ (𝟙 ⊟ ef.1.loss) := by
        rw [mul_sub, mul_one, F.mul_comm (V ef.1.u) ef.1.loss]
      rwa [hrhs] at h0
    have hedge_le : V ef.1.v ⊠ (ef.1.rate ⊠ ef.2) ≼ V ef.1.u ⊠ ((𝟙 ⊟ ef.1.loss) ⊠ ef.2) := by
      rw [← F.mul_assoc, ← F.mul_assoc]
      exact mul_le_mul_of_nonneg_right hval_e hef_nn
    exact add_le_add hedge_le hrest

/-- Direct Tier-0 instantiation of `continuous_global_lyapunov_bound` from `OGMR.IsValidValuation`:
    any `ContinuousOpenBalance` whose conversion fluxes arise from non-negative edge fluxes over
    a no-arbitrage Lexicon (`IsValidValuation lexEdges V`) automatically satisfies the global
    continuous thermodynamic Lyapunov inequality with ZERO unproved `hconv` axiom. -/
theorem continuous_lexicon_global_lyapunov_bound {nM : Nat}
    (lexEdges : List (ConvEdge nM α)) (V : Fin nM → α) (hval : IsValidValuation lexEdges V)
    (bal : ContinuousOpenBalance nM α) (t : α) (ht : 𝟘 ≼ t)
    (fluxEdges : List (ConvEdge nM α × α))
    (hmem : ∀ ef ∈ fluxEdges, ef.1 ∈ lexEdges)
    (hnn : ∀ ef ∈ fluxEdges, 𝟘 ≼ ef.2)
    (hin : ∀ m, bal.convIn m t = convEdgesInFlux fluxEdges m)
    (hout : ∀ m, bal.convOut m t = convEdgesOutFlux fluxEdges m) :
    sumFin (fun m => V m ⊠ ((bal.absorbed m t ⊞ bal.held m t) ⊞ bal.diss m t)) ≼
    sumFin (fun m => V m ⊠ bal.inflow m t) := by
  apply continuous_global_lyapunov_bound bal V t ht
  have h1 : (fun m => V m ⊠ bal.convIn m t) = (fun m => V m ⊠ convEdgesInFlux fluxEdges m) := by
    funext m; rw [hin m]
  have h2 : (fun m => V m ⊠ bal.convOut m t) = (fun m => V m ⊠ convEdgesOutFlux fluxEdges m) := by
    funext m; rw [hout m]
  rw [h1, h2]
  exact continuous_lexicon_conv_dissipative lexEdges V hval fluxEdges hmem hnn

end ContinuousDynamics
end OGMR.Theory
