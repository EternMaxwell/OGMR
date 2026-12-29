import OGMR.Theory.Field
import OGMR.Spec.Attr

/-!
  # OGMR.Theory.Boundary — Open-System Control-Volume 3-Exit Boundary Operator & Safety Firewall

  Pure mathematical formulation of OGMR's open-system boundary operator:
  - Unified finite/infinite capacity algebra (`Bandwidth α`, `sliceQty`);
  - Primary Control-Volume 3-exit boundary partition (`controlVolumeStep`) with sealed remaining
    buffer while open and full buffer unsealing upon closure;
  - Constant-rate Skorokhod specialization (`channelStep`) expressed directly via `controlVolumeStep`;
  - Exact single-step conservation (`controlVolume_conservation`, `theorem1_conservation`),
    non-negativity (`controlVolume_nonneg`, `theorem1_nonneg`), zero-discharge hold sealing and
    close unsealing (`controlVolume_hold_sealing`, `controlVolume_close_unsealing`);
  - Continuous finite-to-infinite limit (`theorem1_exact_limit_at_large_B`) and Lipschitz stability
    in bandwidth (`theorem1_lipschitz_in_B`);
  - Adversarial input sanitization firewall (`sanitizedControlVolumeStep`,
    `controlVolume_adversarial_safety`, `sanitizedChannelStep`, `theorem1_adversarial_safety`);
  - Positive 1-homogeneity under unit rescaling (`controlVolume_scale_homogeneous`,
    `channelStep_scale_homogeneous`).
-/

namespace OGMR
open scoped FieldOps

inductive Bandwidth (α : Type) where
  | finite (b : α)
  | infinite
  deriving DecidableEq, Repr

/-- Unified positive scalar rescaling on capacities `B ∈ [0, +∞]`. -/
def Bandwidth.scale {α : Type} [LinearOrderedField α] (lam : α) : Bandwidth α → Bandwidth α
  | .finite b => .finite (lam ⊠ b)
  | .infinite => .infinite

/-- Capacity partial order `B₁ ≤ B₂` extending `≼` with `+∞` as top element. -/
def Bandwidth.le {α : Type} [LinearOrderedField α] : Bandwidth α → Bandwidth α → Prop
  | .finite b₁, .finite b₂ => b₁ ≼ b₂
  | _,          .infinite  => True
  | .infinite,  .finite _  => False

structure ChannelStepOut (α : Type) where
  dq         : α
  q_after    : α
  mu_flow    : α
  budget     : α
  r_slice    : α
  mu_matches : List α
  mu_rest    : α
  q_next     : α
  deriving DecidableEq, Repr

section BoundaryTheorems

variable {α : Type} [F : LinearOrderedField α]

def sliceQty (Q dt : α) : Bandwidth α → α
  | .finite b => fmin Q (b ⊠ dt)
  | .infinite => Q

/-- Over a linearly ordered field $\alpha$, the open-system control-volume 3-exit boundary
operator maps six arguments — buffer $Q$, pre-split fraction $W_{\text{flow}}$, discharge
$\Delta q$, consumption $c$, finite tuple of allocation weights $(g_k)$, and binary phase
(open or closing) — to a partition of $Q$:

$$q_{\text{after}} = Q - \Delta q, \qquad \mu_{\text{flow}} = W_{\text{flow}}\,\Delta q, \qquad \text{budget} = (1 - W_{\text{flow}})\,\Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{in open phase } (q_{\text{after}} \text{ sealed}) \\ r_{\text{slice}} + q_{\text{after}} & \text{in closing phase } (q_{\text{next}} = 0) \end{cases}$$
$$\mu_{\text{match}, k} = g_k\,P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{in open phase} \\ 0 & \text{in closing phase} \end{cases}$$

On the feasible domain $Q \ge 0$, $W_{\text{flow}} \in [0, 1]$, $\Delta q \in [0, Q]$,
$c \in [0, (1 - W_{\text{flow}})\Delta q]$, and $g_k \ge 0$ with $\sum_k g_k \le 1$, every
output component is non-negative.

The constant-rate capacity-bounded specialization sets the discharge over duration $\Delta\tau$
and capacity $B \in [0, +\infty]$ to:

$$\Delta q(Q, \Delta\tau, B) = \begin{cases} \min(Q,\, b\,\Delta\tau) & \text{if } B = b < +\infty \\ Q & \text{if } B = +\infty. \end{cases}$$ -/
@[ogmr_def theoryBoundary 10 boundary_op "Control-Volume 3-Exit Boundary Operator"]
def controlVolumeStep (Q w_flow dq consumed : α) (gains : List α) (closing : Bool) :
    ChannelStepOut α :=
  let q_after := Q ⊟ dq
  let mu_flow := w_flow ⊠ dq
  let budget  := (𝟙 ⊟ w_flow) ⊠ dq
  let r_slice := budget ⊟ consumed
  let pool    := if closing then r_slice ⊞ q_after else r_slice
  let q_next  := if closing then 𝟘 else q_after
  let G       := sumList gains
  let mu_m    := gains.map (fun g => g ⊠ pool)
  let mu_r    := (𝟙 ⊟ G) ⊠ pool
  { dq := dq, q_after := q_after, mu_flow := mu_flow, budget := budget,
    r_slice := r_slice, mu_matches := mu_m, mu_rest := mu_r, q_next := q_next }

/-- Constant-rate specialization of `controlVolumeStep` with Skorokhod discharge
    $\Delta q = \text{sliceQty}(Q, \Delta\tau, B)$. -/
def channelStep (Q dt w_flow consumed : α) (gains : List α)
    (B : Bandwidth α) (closing : Bool) : ChannelStepOut α :=
  controlVolumeStep Q w_flow (sliceQty Q dt B) consumed gains closing

private theorem pool_partition_identity (pool : α) (gains : List α) :
    sumList (gains.map (fun g => g ⊠ pool)) ⊞ ((𝟙 ⊟ sumList gains) ⊠ pool) = pool := by
  rw [sumList_map_mul, ← add_mul, F.add_comm (sumList gains), sub_add_cancel, F.one_mul]

/-- Over any linearly ordered field $\alpha$, in both open and closing phases and for arbitrary
scalars $Q, W_{\text{flow}}, \Delta q, c \in \alpha$ and weights $(g_k)$, the boundary operator
satisfies the exact algebraic conservation identity:

$$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q.$$

Any unallocated share $1 - \sum_k g_k$ routes directly into the dissipation complement
$\mu_{\text{rest}}$, so total measure is preserved without creation or double counting. -/
@[ogmr_prop boundary_op 10 "Control-Volume Conservation Identity"]
theorem controlVolume_conservation (Q w_flow dq consumed : α) (gains : List α) (closing : Bool) :
    let out := controlVolumeStep Q w_flow dq consumed gains closing
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest) ⊞ out.q_next = Q := by
  dsimp only [controlVolumeStep]
  let q_after := Q ⊟ dq
  let r_slice := ((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed
  have h1 : (w_flow ⊠ dq) ⊞ (consumed ⊞ r_slice) = dq := by
    have hr : consumed ⊞ r_slice = (𝟙 ⊟ w_flow) ⊠ dq := by
      dsimp only [r_slice]; rw [F.add_comm, sub_add_cancel]
    rw [hr, ← add_mul, F.add_comm w_flow, sub_add_cancel, F.one_mul]
  cases closing with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hp := pool_partition_identity r_slice gains
    calc ((((w_flow ⊠ dq) ⊞ consumed) ⊞ sumList (gains.map (fun g => g ⊠ r_slice))) ⊞
           ((𝟙 ⊟ sumList gains) ⊠ r_slice)) ⊞ q_after
        = (((w_flow ⊠ dq) ⊞ consumed) ⊞
           (sumList (gains.map (fun g => g ⊠ r_slice)) ⊞ ((𝟙 ⊟ sumList gains) ⊠ r_slice))) ⊞ q_after := by
            rw [F.add_assoc ((w_flow ⊠ dq) ⊞ consumed)]
      _ = (((w_flow ⊠ dq) ⊞ consumed) ⊞ r_slice) ⊞ q_after := by rw [hp]
      _ = ((w_flow ⊠ dq) ⊞ (consumed ⊞ r_slice)) ⊞ q_after := by rw [F.add_assoc (w_flow ⊠ dq)]
      _ = dq ⊞ q_after := by rw [h1]
      _ = Q := by dsimp only [q_after]; rw [F.add_comm, sub_add_cancel]
  | true =>
    simp only [↓reduceIte, add_zero]
    have hp := pool_partition_identity (r_slice ⊞ q_after) gains
    calc (((w_flow ⊠ dq) ⊞ consumed) ⊞ sumList (gains.map (fun g => g ⊠ (r_slice ⊞ q_after)))) ⊞
           ((𝟙 ⊟ sumList gains) ⊠ (r_slice ⊞ q_after))
        = ((w_flow ⊠ dq) ⊞ consumed) ⊞
           (sumList (gains.map (fun g => g ⊠ (r_slice ⊞ q_after))) ⊞
            ((𝟙 ⊟ sumList gains) ⊠ (r_slice ⊞ q_after))) := by
            rw [F.add_assoc ((w_flow ⊠ dq) ⊞ consumed)]
      _ = ((w_flow ⊠ dq) ⊞ consumed) ⊞ (r_slice ⊞ q_after) := by rw [hp]
      _ = (((w_flow ⊠ dq) ⊞ consumed) ⊞ r_slice) ⊞ q_after := by rw [← F.add_assoc]
      _ = ((w_flow ⊠ dq) ⊞ (consumed ⊞ r_slice)) ⊞ q_after := by rw [F.add_assoc (w_flow ⊠ dq)]
      _ = dq ⊞ q_after := by rw [h1]
      _ = Q := by dsimp only [q_after]; rw [F.add_comm, sub_add_cancel]

theorem theorem1_conservation (Q dt w_flow consumed : α) (gains : List α)
    (B : Bandwidth α) (closing : Bool) :
    let out := channelStep Q dt w_flow consumed gains B closing
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest) ⊞ out.q_next = Q :=
  controlVolume_conservation Q w_flow (sliceQty Q dt B) consumed gains closing

theorem controlVolume_nonneg (Q w_flow dq consumed : α) (gains : List α) (closing : Bool)
    (hdq0 : 𝟘 ≼ dq) (hdqQ : dq ≼ Q)
    (hw0 : 𝟘 ≼ w_flow) (hw1 : w_flow ≼ 𝟙)
    (_hc0 : 𝟘 ≼ consumed) (hcb : consumed ≼ (𝟙 ⊟ w_flow) ⊠ dq)
    (hg0 : ∀ g ∈ gains, 𝟘 ≼ g) (hG1 : sumList gains ≼ 𝟙) :
    let out := controlVolumeStep Q w_flow dq consumed gains closing
    (𝟘 ≼ out.dq) ∧ (𝟘 ≼ out.q_after) ∧ (𝟘 ≼ out.mu_flow) ∧
    (𝟘 ≼ out.budget) ∧ (𝟘 ≼ out.r_slice) ∧
    (∀ m ∈ out.mu_matches, 𝟘 ≼ m) ∧ (𝟘 ≼ out.mu_rest) ∧ (𝟘 ≼ out.q_next) := by
  dsimp only [controlVolumeStep]
  have hqa0 : 𝟘 ≼ Q ⊟ dq := sub_nonneg_of_le hdqQ
  have hflow0 : 𝟘 ≼ w_flow ⊠ dq := F.mul_nonneg hw0 hdq0
  have h1mw : 𝟘 ≼ 𝟙 ⊟ w_flow := sub_nonneg_of_le hw1
  have hbud0 : 𝟘 ≼ (𝟙 ⊟ w_flow) ⊠ dq := F.mul_nonneg h1mw hdq0
  have hr0 : 𝟘 ≼ ((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed := sub_nonneg_of_le hcb
  have h1mG : 𝟘 ≼ 𝟙 ⊟ sumList gains := sub_nonneg_of_le hG1
  have hpool0 : 𝟘 ≼ (if closing then (((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed) ⊞ (Q ⊟ dq)
                     else ((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed) := by
    cases closing with
    | false => exact hr0
    | true =>
      have := add_le_add hr0 hqa0
      rwa [F.zero_add] at this
  have hqn0 : 𝟘 ≼ (if closing then 𝟘 else Q ⊟ dq) := by
    cases closing with
    | false => exact hqa0
    | true => exact F.le_refl 𝟘
  refine ⟨hdq0, hqa0, hflow0, hbud0, hr0, ?_, F.mul_nonneg h1mG hpool0, hqn0⟩
  intro m hm
  rw [List.mem_map] at hm
  rcases hm with ⟨g, hg, rfl⟩
  exact F.mul_nonneg (hg0 g hg) hpool0

theorem theorem1_nonneg (Q dt w_flow consumed : α) (gains : List α)
    (B : Bandwidth α) (closing : Bool)
    (hQ : 𝟘 ≼ Q) (hdt : 𝟘 ≼ dt)
    (hB : match B with | .finite b => 𝟘 ≼ b | .infinite => True)
    (hw0 : 𝟘 ≼ w_flow) (hw1 : w_flow ≼ 𝟙)
    (hc0 : 𝟘 ≼ consumed) (hcb : consumed ≼ (𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B)
    (hg0 : ∀ g ∈ gains, 𝟘 ≼ g) (hG1 : sumList gains ≼ 𝟙) :
    let out := channelStep Q dt w_flow consumed gains B closing
    (𝟘 ≼ out.dq) ∧ (𝟘 ≼ out.q_after) ∧ (𝟘 ≼ out.mu_flow) ∧
    (𝟘 ≼ out.budget) ∧ (𝟘 ≼ out.r_slice) ∧
    (∀ m ∈ out.mu_matches, 𝟘 ≼ m) ∧ (𝟘 ≼ out.mu_rest) ∧ (𝟘 ≼ out.q_next) := by
  have hdq0 : 𝟘 ≼ sliceQty Q dt B := by
    cases B with
    | infinite => exact hQ
    | finite b => exact le_fmin hQ (F.mul_nonneg hB hdt)
  have hdqQ : sliceQty Q dt B ≼ Q := by
    cases B with
    | infinite => exact F.le_refl Q
    | finite b => exact fmin_le_left Q (b ⊠ dt)
  exact controlVolume_nonneg Q w_flow (sliceQty Q dt B) consumed gains closing
    hdq0 hdqQ hw0 hw1 hc0 hcb hg0 hG1

/-- In the open phase with zero discharge and zero consumption ($\Delta q = 0$, $c = 0$), every
emitted flux vanishes for arbitrary $Q, W_{\text{flow}} \in \alpha$ and weights $(g_k)$:
$\mu_{\text{flow}} = \text{budget} = r_{\text{slice}} = \sum_k \mu_{\text{match}, k} = \mu_{\text{rest}} = 0$.
The entire buffer remains sealed, with $q_{\text{next}} = q_{\text{after}} = Q$. -/
@[ogmr_prop boundary_op 20 "Zero-Discharge Hold Sealing"]
theorem controlVolume_hold_sealing (Q w_flow : α) (gains : List α) :
    let out := controlVolumeStep Q w_flow 𝟘 𝟘 gains false
    out.dq = 𝟘 ∧ out.mu_flow = 𝟘 ∧ out.budget = 𝟘 ∧ out.r_slice = 𝟘 ∧
    out.q_after = Q ∧ out.q_next = Q ∧
    sumList out.mu_matches = 𝟘 ∧ out.mu_rest = 𝟘 := by
  dsimp only [controlVolumeStep]
  rw [sumList_map_mul]
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, mul_zero, sub_self, and_self]

/-- In the closing phase with zero discharge and zero consumption ($\Delta q = 0$, $c = 0$), the
slice fluxes vanish for arbitrary $Q, W_{\text{flow}} \in \alpha$ and weights $(g_k)$
($\mu_{\text{flow}} = \text{budget} = r_{\text{slice}} = 0$), while the sealed buffer
$q_{\text{after}} = Q$ unseals directly into $\sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} = Q$,
leaving $q_{\text{next}} = 0$. -/
@[ogmr_prop boundary_op 30 "Zero-Discharge Closure Unsealing"]
theorem controlVolume_close_unsealing (Q w_flow : α) (gains : List α) :
    let out := controlVolumeStep Q w_flow 𝟘 𝟘 gains true
    out.dq = 𝟘 ∧ out.mu_flow = 𝟘 ∧ out.budget = 𝟘 ∧ out.r_slice = 𝟘 ∧
    out.q_after = Q ∧ out.q_next = 𝟘 ∧
    sumList out.mu_matches ⊞ out.mu_rest = Q := by
  dsimp only [controlVolumeStep]
  simp only [↓reduceIte, sub_zero, mul_zero, sub_self, F.zero_add, true_and]
  exact pool_partition_identity Q gains

theorem controlVolume_open_discharge_cap (Q w_flow dq consumed : α) (gains : List α) :
    let out := controlVolumeStep Q w_flow dq consumed gains false
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest = dq) ∧
    (out.q_next = out.q_after) := by
  have hcons := controlVolume_conservation Q w_flow dq consumed gains false
  dsimp only [controlVolumeStep] at hcons ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hcons ⊢
  let q_after := Q ⊟ dq
  let tot := (((w_flow ⊠ dq) ⊞ consumed) ⊞
              sumList (gains.map (fun g => g ⊠ (((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed)))) ⊞
             ((𝟙 ⊟ sumList gains) ⊠ (((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed))
  have htot : tot = dq := by
    have h1 : tot ⊞ q_after = dq ⊞ q_after := by
      calc tot ⊞ q_after = Q := hcons
        _ = dq ⊞ q_after := by dsimp only [q_after]; rw [F.add_comm, sub_add_cancel]
    rw [F.add_comm tot q_after, F.add_comm dq q_after] at h1
    exact add_left_cancel h1
  exact ⟨htot, trivial⟩

theorem theorem1_exact_limit_at_large_B (Q dt w_flow consumed : α) (gains : List α)
    (b : α) (closing : Bool) (hlarge : Q ≼ b ⊠ dt) :
    channelStep Q dt w_flow consumed gains (.finite b) closing =
    channelStep Q dt w_flow consumed gains .infinite closing := by
  dsimp only [channelStep, sliceQty]
  rw [fmin_eq_left hlarge]

theorem theorem1_lipschitz_in_B (Q dt b₁ b₂ : α) (hdt : 𝟘 ≼ dt) (hb : b₁ ≼ b₂) :
    (sliceQty Q dt (.finite b₁) ≼ sliceQty Q dt (.finite b₂)) ∧
    ((sliceQty Q dt (.finite b₂) ⊟ sliceQty Q dt (.finite b₁)) ≼ (b₂ ⊟ b₁) ⊠ dt) := by
  dsimp only [sliceQty]
  have hmul : b₁ ⊠ dt ≼ b₂ ⊠ dt := mul_le_mul_of_nonneg_right hb hdt
  refine ⟨fmin_le_fmin (F.le_refl Q) hmul, ?_⟩
  cases F.le_total Q (b₁ ⊠ dt) with
  | inl hQ1 =>
    have hQ2 : Q ≼ b₂ ⊠ dt := F.le_trans hQ1 hmul
    rw [fmin_eq_left hQ1, fmin_eq_left hQ2, sub_self]
    exact F.mul_nonneg (sub_nonneg_of_le hb) hdt
  | inr h1Q =>
    rw [fmin_eq_right h1Q]
    have hle : fmin Q (b₂ ⊠ dt) ≼ b₂ ⊠ dt := fmin_le_right Q (b₂ ⊠ dt)
    have hsub := sub_le_sub_right (b₁ ⊠ dt) hle
    rwa [← sub_mul] at hsub

/-- In the constant-rate specialization of the boundary operator, for positive duration
($\Delta\tau > 0$), finite capacity $B = b$ reaches the infinite-capacity ($B = +\infty$)
boundary partition once $b\,\Delta\tau \ge Q$; in general, whenever $b\,\Delta\tau \ge Q$,
both capacities yield the same boundary partition. For non-negative duration ($\Delta\tau \ge 0$),
finite-capacity discharge $\Delta q(Q, \Delta\tau, b) = \min(Q, b\,\Delta\tau)$ is
non-decreasing and Lipschitz in $b$:
$0 \le \Delta q(Q, \Delta\tau, b_2) - \Delta q(Q, \Delta\tau, b_1) \le (b_2 - b_1)\,\Delta\tau$
for all finite capacities $b_1 \le b_2$. -/
@[ogmr_prop boundary_op 60 "Capacity Continuity and Lipschitz Stability"]
theorem theorem1_capacity_continuity_and_lipschitz (Q dt w_flow consumed : α) (gains : List α)
    (b b₁ b₂ : α) (closing : Bool) :
    (Q ≼ b ⊠ dt →
      channelStep Q dt w_flow consumed gains (.finite b) closing =
      channelStep Q dt w_flow consumed gains .infinite closing) ∧
    (𝟘 ≼ dt → b₁ ≼ b₂ →
      sliceQty Q dt (.finite b₁) ≼ sliceQty Q dt (.finite b₂) ∧
      (sliceQty Q dt (.finite b₂) ⊟ sliceQty Q dt (.finite b₁)) ≼ (b₂ ⊟ b₁) ⊠ dt) :=
  ⟨fun hlarge => theorem1_exact_limit_at_large_B Q dt w_flow consumed gains b closing hlarge,
   fun hdt hb => theorem1_lipschitz_in_B Q dt b₁ b₂ hdt hb⟩

theorem channelStep_zero_bandwidth_open (Q dt w_flow : α) (gains : List α) (hQ : 𝟘 ≼ Q) :
    let out := channelStep Q dt w_flow 𝟘 gains (.finite 𝟘) false
    out.dq = 𝟘 ∧ out.mu_flow = 𝟘 ∧ out.budget = 𝟘 ∧ out.q_after = Q ∧ out.q_next = Q := by
  have hsq : sliceQty Q dt (.finite 𝟘) = 𝟘 := by
    dsimp only [sliceQty]; rw [zero_mul, fmin_eq_right hQ]
  have h := controlVolume_hold_sealing Q w_flow gains
  dsimp only [channelStep]; rw [hsq]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem channelStep_zero_bandwidth_close (Q dt w_flow : α) (gains : List α) (hQ : 𝟘 ≼ Q) :
    let out := channelStep Q dt w_flow 𝟘 gains (.finite 𝟘) true
    out.dq = 𝟘 ∧ out.mu_flow = 𝟘 ∧ out.budget = 𝟘 ∧ out.q_next = 𝟘 ∧
    sumList out.mu_matches ⊞ out.mu_rest = Q := by
  have hsq : sliceQty Q dt (.finite 𝟘) = 𝟘 := by
    dsimp only [sliceQty]; rw [zero_mul, fmin_eq_right hQ]
  have h := controlVolume_close_unsealing Q w_flow gains
  dsimp only [channelStep]; rw [hsq]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem theorem1_open_bandwidth_cap (Q dt w_flow consumed b : α) (gains : List α) :
    let out := channelStep Q dt w_flow consumed gains (.finite b) false
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest = out.dq) ∧
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest ≼ b ⊠ dt) ∧
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest ≼ Q) ∧
    (out.q_next = out.q_after) := by
  have hcap := controlVolume_open_discharge_cap Q w_flow (sliceQty Q dt (.finite b)) consumed gains
  dsimp only [channelStep]
  refine ⟨hcap.1, ?_, ?_, hcap.2⟩
  · rw [hcap.1]; exact fmin_le_right Q (b ⊠ dt)
  · rw [hcap.1]; exact fmin_le_left Q (b ⊠ dt)

/-! ### Adversarial Sanitization Firewall -/

def normalizeGains (rawGains : List α) : List α :=
  let clamped := rawGains.map fclampNonneg
  let S := sumList clamped
  @ite _ (S ≼ 𝟙) (LinearOrderedField.decLe S 𝟙) clamped (clamped.map (fun g => g ⊘ S))

theorem normalizeGains_eq_self (rawGains : List α)
    (hnn : ∀ g ∈ rawGains, 𝟘 ≼ g) (hsum : sumList rawGains ≼ 𝟙) :
    normalizeGains rawGains = rawGains := by
  unfold normalizeGains
  have hcl : rawGains.map fclampNonneg = rawGains := by
    have hmap : ∀ (l : List α), (∀ g ∈ l, 𝟘 ≼ g) → l.map fclampNonneg = l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hx
        simp only [List.map_cons, fclampNonneg, fmax_eq_right (hx x (List.Mem.head _))]
        rw [ih (fun y hy => hx y (List.Mem.tail _ hy))]
    exact hmap rawGains hnn
  dsimp only
  rw [hcl]
  split
  · rfl
  · rename_i hnot; exact False.elim (hnot hsum)

theorem normalizeGains_sum_eq_one_of_gt_one (rawGains : List α)
    (hgt : 𝟙 ≺ sumList (rawGains.map fclampNonneg)) :
    sumList (normalizeGains rawGains) = 𝟙 := by
  unfold normalizeGains; dsimp only
  have hnot : ¬ (sumList (rawGains.map fclampNonneg) ≼ 𝟙) := fun hle =>
    hgt.2 (F.le_antisymm hgt.1 hle)
  split
  · rename_i hle; exact False.elim (hnot hle)
  · have hpos : 𝟘 ≺ sumList (rawGains.map fclampNonneg) := lt_trans zero_lt_one hgt
    have hne : sumList (rawGains.map fclampNonneg) ≠ 𝟘 := fun h => hpos.2 h.symm
    unfold fdiv
    rw [sumList_map_mul, F.mul_inv_cancel _ hne]

theorem normalizeGains_bounds (rawGains : List α) :
    (∀ g ∈ normalizeGains rawGains, 𝟘 ≼ g) ∧ (sumList (normalizeGains rawGains) ≼ 𝟙) := by
  dsimp only [normalizeGains]
  let clamped := rawGains.map fclampNonneg
  have hcl0 : ∀ g ∈ clamped, 𝟘 ≼ g := by
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨r, _, rfl⟩
    exact fclampNonneg_nonneg r
  have hS0 : 𝟘 ≼ sumList clamped := sumList_nonneg clamped hcl0
  split
  · rename_i hSle1
    exact ⟨hcl0, hSle1⟩
  · rename_i hnot
    have h1ltS : 𝟙 ≼ sumList clamped := by
      cases F.le_total (sumList clamped) 𝟙 with
      | inl h => exact False.elim (hnot h)
      | inr h => exact h
    have hSpos : 𝟘 ≺ sumList clamped := by
      refine ⟨hS0, ?_⟩
      intro h0
      have h10 : (𝟙 : α) ≼ 𝟘 := h0 ▸ h1ltS
      exact F.zero_ne_one (F.le_antisymm zero_le_one h10)
    have hinv0 : 𝟘 ≼ LinearOrderedField.inv (sumList clamped) := (inv_pos hSpos).1
    have hS0ne : sumList clamped ≠ 𝟘 := fun h => hSpos.2 h.symm
    refine ⟨?_, ?_⟩
    · intro g hg
      rw [List.mem_map] at hg
      rcases hg with ⟨c, hc, rfl⟩
      exact F.mul_nonneg (hcl0 c hc) hinv0
    · have hsum : sumList (clamped.map (fun g => g ⊘ sumList clamped)) = 𝟙 := by
        unfold fdiv
        rw [sumList_map_mul, F.mul_inv_cancel (sumList clamped) hS0ne]
      rw [hsum]
      exact F.le_refl 𝟙

/-- Sanitized Control-Volume boundary operator: unconditionally clamps $W_{\text{flow}} \in [0, 1]$,
    discharge $\Delta q \in [0, Q]$, consumption $c \in [0, (1 - W_{\text{flow}}')\Delta q']$,
    and normalizes contact coupling gains whenever $\sum_k \max(0, g_k) > 1$. -/
def sanitizedControlVolumeStep (Q rawWFlow rawDq rawConsumed : α) (rawGains : List α)
    (closing : Bool) : ChannelStepOut α × α × α :=
  let w'  := fclamp rawWFlow 𝟘 𝟙
  let dq' := fclamp rawDq 𝟘 Q
  let bud := (𝟙 ⊟ w') ⊠ dq'
  let c'  := fclamp rawConsumed 𝟘 bud
  let gs' := normalizeGains rawGains
  (controlVolumeStep Q w' dq' c' gs' closing, dq', c')

/-- Define the domain-projected boundary operator on any $Q \ge 0$ and arbitrary ordered-field
arguments $(W_{\text{flow}}, \Delta q, c, (g_k))$ by projecting onto the feasible domain:
$W_{\text{flow}}' = \operatorname{proj}_{[0,1]}(W_{\text{flow}})$,
$\Delta q' = \operatorname{proj}_{[0,Q]}(\Delta q)$,
$c' = \operatorname{proj}_{[0,(1 - W_{\text{flow}}')\Delta q']}(c)$, and
$g_k' = \max(0, g_k)$ when $S = \sum_j \max(0, g_j) \le 1$ or $g_k' = \max(0, g_k) / S$ when
$S > 1$, before applying the boundary operator. Every output component is non-negative
($0 \le \Delta q' \le Q$, $0 \le c' \le \text{budget}$, $\mu_{\text{flow}} \ge 0$,
$\mu_{\text{match}, k} \ge 0$, $\mu_{\text{rest}} \ge 0$, $q_{\text{next}} \ge 0$) and satisfies
exact conservation
$\mu_{\text{flow}} + c' + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$.
In the open phase, $q_{\text{next}} = q_{\text{after}}$ and total emitted measure equals
$\Delta q' \le Q$; in the closing phase, $q_{\text{next}} = 0$. -/
@[ogmr_prop boundary_op 40 "Feasible-Domain Projection of the Boundary Operator"]
theorem controlVolume_adversarial_safety (Q rawWFlow rawDq rawConsumed : α)
    (rawGains : List α) (closing : Bool) (hQ : 𝟘 ≼ Q) :
    let res := sanitizedControlVolumeStep Q rawWFlow rawDq rawConsumed rawGains closing
    let out := res.1
    let dq' := res.2.1
    let c'  := res.2.2
    (𝟘 ≼ dq') ∧ (dq' ≼ Q) ∧ (out.dq = dq') ∧
    (𝟘 ≼ out.mu_flow) ∧ (𝟘 ≼ c') ∧ (c' ≼ out.budget) ∧
    (∀ m ∈ out.mu_matches, 𝟘 ≼ m) ∧ (𝟘 ≼ out.mu_rest) ∧ (𝟘 ≼ out.q_next) ∧
    ((((out.mu_flow ⊞ c') ⊞ sumList out.mu_matches) ⊞ out.mu_rest) ⊞ out.q_next = Q) ∧
    (closing = false → out.q_next = out.q_after ∧
      (((out.mu_flow ⊞ c') ⊞ sumList out.mu_matches) ⊞ out.mu_rest = dq') ∧
      (((out.mu_flow ⊞ c') ⊞ sumList out.mu_matches) ⊞ out.mu_rest ≼ Q)) ∧
    (closing = true → out.q_next = 𝟘) := by
  dsimp only [sanitizedControlVolumeStep]
  let w'  := fclamp rawWFlow 𝟘 𝟙
  let dq' := fclamp rawDq 𝟘 Q
  let bud := (𝟙 ⊟ w') ⊠ dq'
  let c'  := fclamp rawConsumed 𝟘 bud
  let gs' := normalizeGains rawGains
  have hw'  := fclamp_bounds (x := rawWFlow) (zero_le_one (α := α))
  have hdq' := fclamp_bounds (x := rawDq) hQ
  have hbud0 : 𝟘 ≼ bud := F.mul_nonneg (sub_nonneg_of_le hw'.2) hdq'.1
  have hc'  := fclamp_bounds (x := rawConsumed) hbud0
  have hgs' := normalizeGains_bounds rawGains
  have hnn  := controlVolume_nonneg Q w' dq' c' gs' closing
    hdq'.1 hdq'.2 hw'.1 hw'.2 hc'.1 hc'.2 hgs'.1 hgs'.2
  have hcons := controlVolume_conservation Q w' dq' c' gs' closing
  refine ⟨hdq'.1, hdq'.2, rfl, hnn.2.2.1, hc'.1, hc'.2,
          hnn.2.2.2.2.2.1, hnn.2.2.2.2.2.2.1, hnn.2.2.2.2.2.2.2, hcons, ?_, ?_⟩
  · intro hopen
    subst hopen
    have hcap := controlVolume_open_discharge_cap Q w' dq' c' gs'
    refine ⟨hcap.2, hcap.1, ?_⟩
    rw [hcap.1]; exact hdq'.2
  · intro hclose
    subst hclose
    rfl

def sanitizedChannelStep (Q dt rawWFlow rawConsumed : α) (rawGains : List α)
    (rawB : Bandwidth α) (closing : Bool) : ChannelStepOut α × α :=
  let B'  := match rawB with | .finite b => Bandwidth.finite (fclampNonneg b) | .infinite => .infinite
  let dt' := fclampNonneg dt
  let w'  := fclamp rawWFlow 𝟘 𝟙
  let dq  := sliceQty Q dt' B'
  let bud := (𝟙 ⊟ w') ⊠ dq
  let c'  := fclamp rawConsumed 𝟘 bud
  let gs' := normalizeGains rawGains
  (channelStep Q dt' w' c' gs' B' closing, c')

theorem theorem1_adversarial_safety (Q dt rawWFlow rawConsumed : α)
    (rawGains : List α) (rawB : Bandwidth α) (closing : Bool) (hQ : 𝟘 ≼ Q) :
    let res := sanitizedChannelStep Q dt rawWFlow rawConsumed rawGains rawB closing
    let out := res.1
    let c' := res.2
    (𝟘 ≼ out.mu_flow) ∧ (𝟘 ≼ c') ∧ (∀ m ∈ out.mu_matches, 𝟘 ≼ m) ∧
    (𝟘 ≼ out.mu_rest) ∧ (𝟘 ≼ out.q_next) ∧
    ((((out.mu_flow ⊞ c') ⊞ sumList out.mu_matches) ⊞ out.mu_rest) ⊞ out.q_next = Q) ∧
    (closing = false → out.q_next = out.q_after ∧
      match rawB with
      | .finite b => (((out.mu_flow ⊞ c') ⊞ sumList out.mu_matches) ⊞ out.mu_rest) ≼ fclampNonneg b ⊠ fclampNonneg dt
      | .infinite => True) ∧
    (closing = true → out.q_next = 𝟘) := by
  dsimp only [sanitizedChannelStep]
  let B' : Bandwidth α := match rawB with | .finite b => .finite (fclampNonneg b) | .infinite => .infinite
  let dt' := fclampNonneg dt
  let w' := fclamp rawWFlow 𝟘 𝟙
  let dq := sliceQty Q dt' B'
  let bud := (𝟙 ⊟ w') ⊠ dq
  let c' := fclamp rawConsumed 𝟘 bud
  let gs' := normalizeGains rawGains
  have hdt' : 𝟘 ≼ dt' := fclampNonneg_nonneg dt
  have hw' := fclamp_bounds (x := rawWFlow) (zero_le_one (α := α))
  have hdq0 : 𝟘 ≼ dq := by
    cases rawB with
    | infinite => exact hQ
    | finite b => exact le_fmin hQ (F.mul_nonneg (fclampNonneg_nonneg b) hdt')
  have hbud0 : 𝟘 ≼ bud := F.mul_nonneg (sub_nonneg_of_le hw'.2) hdq0
  have hc' := fclamp_bounds (x := rawConsumed) hbud0
  have hgs' := normalizeGains_bounds rawGains
  have hnn := theorem1_nonneg Q dt' w' c' gs' B' closing
    hQ hdt' (by cases rawB with | infinite => trivial | finite b => exact fclampNonneg_nonneg b)
    hw'.1 hw'.2 hc'.1 hc'.2 hgs'.1 hgs'.2
  have hcons := theorem1_conservation Q dt' w' c' gs' B' closing
  refine ⟨hnn.2.2.1, hc'.1, hnn.2.2.2.2.2.1, hnn.2.2.2.2.2.2.1, hnn.2.2.2.2.2.2.2, hcons, ?_, ?_⟩
  · intro hopen
    subst hopen
    refine ⟨rfl, ?_⟩
    cases rawB with
    | infinite => trivial
    | finite b => exact (theorem1_open_bandwidth_cap Q dt' w' c' (fclampNonneg b) gs').2.1
  · intro hclose
    subst hclose
    rfl

theorem theorem1_adversarial_open_safety (Q dt rawWFlow rawConsumed b : α)
    (rawGains : List α) (hQ : 𝟘 ≼ Q) :
    let res := sanitizedChannelStep Q dt rawWFlow rawConsumed rawGains (.finite b) false
    let out := res.1
    let c' := res.2
    let cap := fclampNonneg b ⊠ fclampNonneg dt
    (𝟘 ≼ out.mu_flow) ∧ (𝟘 ≼ c') ∧ (∀ m ∈ out.mu_matches, 𝟘 ≼ m) ∧
    (𝟘 ≼ out.mu_rest) ∧ (𝟘 ≼ out.q_next) ∧
    ((((out.mu_flow ⊞ c') ⊞ sumList out.mu_matches) ⊞ out.mu_rest) ≼ cap) ∧
    ((((out.mu_flow ⊞ c') ⊞ sumList out.mu_matches) ⊞ out.mu_rest) ⊞ out.q_next = Q) ∧
    (out.q_next = out.q_after) := by
  have h := theorem1_adversarial_safety Q dt rawWFlow rawConsumed rawGains (.finite b) false hQ
  have ho := h.2.2.2.2.2.2.1 rfl
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ho.2, h.2.2.2.2.2.1, ho.1⟩

/-- Scaling $(Q, \Delta q, c)$ by any scalar $\lambda \in \alpha$ (in particular, any positive
unit rescale $\lambda > 0$) while holding $W_{\text{flow}}$, $(g_k)$, and the phase fixed
scales every output component of the boundary operator linearly by $\lambda$: $\Delta q$,
$q_{\text{after}}$, $\mu_{\text{flow}}$, $\text{budget}$, $r_{\text{slice}}$, each
$\mu_{\text{match}, k}$, $\mu_{\text{rest}}$, and $q_{\text{next}}$ all multiply by $\lambda$. -/
@[ogmr_prop boundary_op 50 "1-Homogeneity Under Scalar Rescaling"]
theorem controlVolume_scale_homogeneous (lam Q w_flow dq consumed : α) (gains : List α)
    (closing : Bool) :
    let out  := controlVolumeStep Q w_flow dq consumed gains closing
    let outS := controlVolumeStep (lam ⊠ Q) w_flow (lam ⊠ dq) (lam ⊠ consumed) gains closing
    outS.dq = lam ⊠ out.dq ∧
    outS.q_after = lam ⊠ out.q_after ∧
    outS.mu_flow = lam ⊠ out.mu_flow ∧
    outS.budget = lam ⊠ out.budget ∧
    outS.r_slice = lam ⊠ out.r_slice ∧
    outS.mu_matches = out.mu_matches.map (fun x => lam ⊠ x) ∧
    outS.mu_rest = lam ⊠ out.mu_rest ∧
    outS.q_next = lam ⊠ out.q_next := by
  dsimp only [controlVolumeStep]
  have hqa : (lam ⊠ Q) ⊟ (lam ⊠ dq) = lam ⊠ (Q ⊟ dq) := (mul_sub lam Q dq).symm
  have hfl : w_flow ⊠ (lam ⊠ dq) = lam ⊠ (w_flow ⊠ dq) := by
    rw [← F.mul_assoc, F.mul_comm w_flow lam, F.mul_assoc]
  have hbud : (𝟙 ⊟ w_flow) ⊠ (lam ⊠ dq) = lam ⊠ ((𝟙 ⊟ w_flow) ⊠ dq) := by
    rw [← F.mul_assoc, F.mul_comm (𝟙 ⊟ w_flow) lam, F.mul_assoc]
  have hr : ((𝟙 ⊟ w_flow) ⊠ (lam ⊠ dq)) ⊟ (lam ⊠ consumed) =
            lam ⊠ (((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed) := by
    rw [hbud, ← mul_sub]
  have hpool : (if closing then (((𝟙 ⊟ w_flow) ⊠ (lam ⊠ dq)) ⊟ (lam ⊠ consumed)) ⊞
                                ((lam ⊠ Q) ⊟ (lam ⊠ dq))
                else ((𝟙 ⊟ w_flow) ⊠ (lam ⊠ dq)) ⊟ (lam ⊠ consumed)) =
               lam ⊠ (if closing then (((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed) ⊞ (Q ⊟ dq)
                      else ((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed) := by
    cases closing with
    | false => exact hr
    | true => simp only [↓reduceIte, hr, hqa, ← F.mul_add]
  refine ⟨rfl, hqa, hfl, hbud, hr, ?_, ?_, ?_⟩
  · rw [hpool, List.map_map]
    apply List.map_congr_left
    intro g _
    dsimp only [Function.comp]
    rw [← F.mul_assoc, F.mul_comm g lam, F.mul_assoc]
  · rw [hpool, ← F.mul_assoc, F.mul_comm (𝟙 ⊟ sumList gains) lam, F.mul_assoc]
  · cases closing with
    | false => exact hqa
    | true => simp only [↓reduceIte, mul_zero]

theorem channelStep_scale_homogeneous (lam Q dt w_flow consumed : α) (gains : List α)
    (B : Bandwidth α) (closing : Bool) (hlam : 𝟘 ≺ lam) :
    let out := channelStep Q dt w_flow consumed gains B closing
    let outS := channelStep (lam ⊠ Q) dt w_flow (lam ⊠ consumed) gains (Bandwidth.scale lam B) closing
    outS.dq = lam ⊠ out.dq ∧
    outS.q_after = lam ⊠ out.q_after ∧
    outS.mu_flow = lam ⊠ out.mu_flow ∧
    outS.budget = lam ⊠ out.budget ∧
    outS.r_slice = lam ⊠ out.r_slice ∧
    outS.mu_matches = out.mu_matches.map (fun x => lam ⊠ x) ∧
    outS.mu_rest = lam ⊠ out.mu_rest ∧
    outS.q_next = lam ⊠ out.q_next := by
  have hdq : sliceQty (lam ⊠ Q) dt (Bandwidth.scale lam B) = lam ⊠ sliceQty Q dt B := by
    cases B with
    | infinite => rfl
    | finite b =>
      dsimp only [sliceQty, Bandwidth.scale]
      rw [F.mul_assoc lam b dt]
      exact fmin_mul_pos_left hlam.1
  dsimp only [channelStep]
  rw [hdq]
  exact controlVolume_scale_homogeneous lam Q w_flow (sliceQty Q dt B) consumed gains closing

end BoundaryTheorems
end OGMR
