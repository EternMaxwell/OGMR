import OGMR.Field
import OGMR.SpecAttr

/-!
  # OGMR.Channel — Theorem 1 (v0.9.0, Option P1): Bandwidth-Sealed Unified 3-Exit Equation (`FLOW / MATCH / REST`)

  Covers ALL bandwidths `B ∈ [0, ∞]` with Core-enforced **Option P1** (buffer `q_after` is strictly
  sealed during open `STEP` ticks and released exclusively on `CLOSE`), and proves:
  - 1A: Exact conservation (`μ_flow + consumed + ∑ μ_match + μ_rest + q_next = Q`)
  - 1B: Non-negativity invariant
  - 1C: Exact `B → ∞` limit equality for all finite `b ≥ Q / dt`
  - 1D: Lipschitz continuity in finite bandwidth `b`
  - 1E: Unconnected `MATCH / REST` routing conservation (zero `FLOW` double-spend)
  - 1F: Discontinuity impossibility of `q_after == 0` branching (justifying 3E)
  - 1G: **P1 Open-Step Bandwidth Cap & Sealed-Buffer Theorem**: when `closing = false`,
        `μ_flow + consumed + ∑ μ_match + μ_rest = dq ≤ b * dt` and `q_next = q_after`
        unconditionally for ALL Adapters (even naive or adversarial ones!).
-/

namespace OGMR
open scoped FieldOps

inductive Bandwidth (α : Type) where
  | finite (b : α)
  | infinite
  deriving DecidableEq, Repr

section ChannelTheorems

variable {α : Type} [F : LinearOrderedField α]

def sliceQty (Q dt : α) : Bandwidth α → α
  | .finite b => fmin Q (b ⊠ dt)
  | .infinite => Q

structure ChannelStepOut (α : Type) where
  dq         : α
  q_after    : α
  mu_flow    : α
  budget     : α
  r_slice    : α
  mu_matches : List α
  mu_rest    : α
  q_next     : α
  deriving Repr

/-- For any buffered measure $Q \ge 0$, time increment $\Delta\tau \ge 0$, static pre-split fraction
$W_{\text{flow}} \in [0, 1]$, consumed amount $c \in [0, (1 - W_{\text{flow}})\Delta q]$,
normalized match gains $g_k \ge 0$ ($\sum_k g_k \le 1$), effective bandwidth $B \in [0, +\infty]$,
and close flag $\text{closing} \in \{\text{false}, \text{true}\}$, a single boundary channel step
computes:

$$\Delta q = \begin{cases} \min(Q, B \cdot \Delta\tau) & B < +\infty \\ Q & B = +\infty \end{cases}, \qquad q_{\text{after}} = Q - \Delta q$$
$$\mu_{\text{flow}} = W_{\text{flow}} \cdot \Delta q, \qquad \text{budget} = (1 - W_{\text{flow}}) \cdot \Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{if } \neg\text{closing}\; (q_{\text{after}} \text{ remains sealed}) \\ r_{\text{slice}} + q_{\text{after}} & \text{if } \text{closing}\; (q_{\text{next}} = 0) \end{cases}$$
$$\mu_{\text{match}, k} = g_k \cdot P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) \cdot P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{if } \neg\text{closing} \\ 0 & \text{if } \text{closing} \end{cases}$$

While the channel remains open, the remaining buffer $q_{\text{after}}$ is unconditionally sealed
from the Adapter and downstream exits; only on channel close is $q_{\text{after}}$ released into the
exit pool $P$. -/
@[ogmr_spec couplingThreeExit 10 "Unified 3-Exit Equation and Sealed-Buffer Law"]
def channelStep (Q dt w_flow consumed : α) (gains : List α)
    (B : Bandwidth α) (closing : Bool) : ChannelStepOut α :=
  let dq := sliceQty Q dt B
  let q_after := Q ⊟ dq
  let mu_flow := w_flow ⊠ dq
  let budget := (𝟙 ⊟ w_flow) ⊠ dq
  let r_slice := budget ⊟ consumed
  let G := sumList gains
  let P := if closing then r_slice ⊞ q_after else r_slice
  let mu_matches := gains.map (fun g => g ⊠ P)
  let mu_rest := (𝟙 ⊟ G) ⊠ P
  let q_next := if closing then 𝟘 else q_after
  { dq, q_after, mu_flow, budget, r_slice, mu_matches, mu_rest, q_next }

/-- Every step of the unified 3-exit equation conserves buffered measure identically for both
open steps and terminal close steps:

$$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$$

Furthermore, any sub-Markovian unallocated weight on outgoing `MATCH` or `REST` edges
($1 - W_{\text{match}}$ or $1 - W_{\text{rest}}$) routes directly to terminal unhandled dissipation
without altering `FLOW` allocation or double-spending measure. -/
@[ogmr_spec couplingThreeExit 20 "Exact Single-Step Conservation and Unconnected Routing"]
theorem theorem1_conservation (Q dt w_flow consumed : α) (gains : List α)
    (B : Bandwidth α) (closing : Bool) :
    let out := channelStep Q dt w_flow consumed gains B closing
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest) ⊞ out.q_next = Q := by
  dsimp only [channelStep]
  let dq := sliceQty Q dt B
  let q_after := Q ⊟ dq
  let mu_flow := w_flow ⊠ dq
  let budget := (𝟙 ⊟ w_flow) ⊠ dq
  let r_slice := budget ⊟ consumed
  let G := sumList gains
  let P := if closing then r_slice ⊞ q_after else r_slice
  change (((mu_flow ⊞ consumed) ⊞ sumList (gains.map (fun g => g ⊠ P))) ⊞ ((𝟙 ⊟ G) ⊠ P)) ⊞
         (if closing then 𝟘 else q_after) = Q
  have hflow_budget : mu_flow ⊞ budget = dq := by
    calc mu_flow ⊞ budget
        = (w_flow ⊠ dq) ⊞ ((𝟙 ⊟ w_flow) ⊠ dq) := rfl
      _ = (w_flow ⊞ (𝟙 ⊟ w_flow)) ⊠ dq := (add_mul w_flow (𝟙 ⊟ w_flow) dq).symm
      _ = 𝟙 ⊠ dq := by rw [F.add_comm w_flow, sub_add_cancel]
      _ = dq := F.one_mul dq
  have hmatch_rest : (sumList (gains.map (fun g => g ⊠ P))) ⊞ ((𝟙 ⊟ G) ⊠ P) = P := by
    rw [sumList_map_mul gains P]
    calc (G ⊠ P) ⊞ ((𝟙 ⊟ G) ⊠ P)
        = (G ⊞ (𝟙 ⊟ G)) ⊠ P := (add_mul G (𝟙 ⊟ G) P).symm
      _ = 𝟙 ⊠ P := by rw [F.add_comm G, sub_add_cancel]
      _ = P := F.one_mul P
  have hP_q : P ⊞ (if closing then 𝟘 else q_after) = r_slice ⊞ q_after := by
    cases closing
    · simp only [P, Bool.false_eq_true, ↓reduceIte]
    · simp only [P, ↓reduceIte, add_zero]
  rw [F.add_assoc (mu_flow ⊞ consumed) (sumList (gains.map (fun g => g ⊠ P))) ((𝟙 ⊟ G) ⊠ P),
      hmatch_rest, F.add_assoc (mu_flow ⊞ consumed) P, hP_q]
  calc (mu_flow ⊞ consumed) ⊞ (r_slice ⊞ q_after)
      = ((mu_flow ⊞ (consumed ⊞ r_slice)) ⊞ q_after) := by
          rw [← F.add_assoc, F.add_assoc mu_flow consumed r_slice]
    _ = ((mu_flow ⊞ budget) ⊞ q_after) := by
          rw [F.add_comm consumed r_slice, sub_add_cancel]
    _ = dq ⊞ q_after := by rw [hflow_budget]
    _ = Q := by rw [F.add_comm dq q_after, sub_add_cancel]

/-- Theorem 1B (Non-Negativity Invariant). -/
theorem theorem1_nonneg (Q dt w_flow consumed : α) (gains : List α)
    (B : Bandwidth α) (closing : Bool)
    (hQ : 𝟘 ≼ Q) (hdt : 𝟘 ≼ dt)
    (hB : match B with | .finite b => 𝟘 ≼ b | .infinite => True)
    (hw0 : 𝟘 ≼ w_flow) (hw1 : w_flow ≼ 𝟙)
    (_hc0 : 𝟘 ≼ consumed) (hcb : consumed ≼ (𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B)
    (hg0 : ∀ g ∈ gains, 𝟘 ≼ g) (hG1 : sumList gains ≼ 𝟙) :
    let out := channelStep Q dt w_flow consumed gains B closing
    (𝟘 ≼ out.dq) ∧ (𝟘 ≼ out.q_after) ∧ (𝟘 ≼ out.mu_flow) ∧ (𝟘 ≼ out.budget) ∧
    (𝟘 ≼ out.r_slice) ∧ (∀ m ∈ out.mu_matches, 𝟘 ≼ m) ∧
    (𝟘 ≼ out.mu_rest) ∧ (𝟘 ≼ out.q_next) := by
  dsimp only [channelStep]
  have hdq0 : 𝟘 ≼ sliceQty Q dt B := by
    cases B with
    | infinite => exact hQ
    | finite b => exact le_fmin hQ (F.mul_nonneg hB hdt)
  have hdqQ : sliceQty Q dt B ≼ Q := by
    cases B with
    | infinite => exact F.le_refl Q
    | finite b => exact fmin_le_left Q (b ⊠ dt)
  have hqa0 : 𝟘 ≼ Q ⊟ sliceQty Q dt B := sub_nonneg_of_le hdqQ
  have hflow0 : 𝟘 ≼ w_flow ⊠ sliceQty Q dt B := F.mul_nonneg hw0 hdq0
  have h1mw : 𝟘 ≼ 𝟙 ⊟ w_flow := sub_nonneg_of_le hw1
  have hbud0 : 𝟘 ≼ (𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B := F.mul_nonneg h1mw hdq0
  have hr0 : 𝟘 ≼ ((𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B) ⊟ consumed := sub_nonneg_of_le hcb
  have hP0 : 𝟘 ≼ (if closing then (((𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B) ⊟ consumed) ⊞ (Q ⊟ sliceQty Q dt B)
                  else ((𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B) ⊟ consumed) := by
    cases closing
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hr0
    · simp only [↓reduceIte]
      have := add_le_add hr0 hqa0
      rwa [F.zero_add] at this
  have h1mG : 𝟘 ≼ 𝟙 ⊟ sumList gains := sub_nonneg_of_le hG1
  refine ⟨hdq0, hqa0, hflow0, hbud0, hr0, ?_, F.mul_nonneg h1mG hP0, ?_⟩
  · intro m hm
    rw [List.mem_map] at hm
    rcases hm with ⟨g, hg, rfl⟩
    exact F.mul_nonneg (hg0 g hg) hP0
  · cases closing
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hqa0
    · simp only [↓reduceIte]; exact F.le_refl 𝟘

/-- Finite and infinite bandwidths form a single continuous family with no semantic chasm:
whenever a finite bandwidth satisfies $b \cdot \Delta\tau \ge Q$, `channelStep` with finite
bandwidth $b$ produces the **exact** same outputs as $B = +\infty$. For smaller finite bandwidths,
the sliced quantity $\Delta q(b)$ is monotonically non-decreasing and Lipschitz continuous in $b$
with $|\Delta q(b_2) - \Delta q(b_1)| \le |b_2 - b_1| \cdot \Delta\tau$. Moreover, unconditional
open-step sealing of $q_{\text{after}}$ prevents threshold jump discontinuities at $b = Q / \Delta\tau$
that would arise from conditional branching on $q_{\text{after}} = 0$. -/
@[ogmr_spec couplingThreeExit 30 "Finite-to-Infinite Bandwidth Continuity and Lipschitz Stability"]
theorem theorem1_exact_limit_at_large_B (Q dt w_flow consumed : α) (gains : List α)
    (b : α) (closing : Bool) (hbig : Q ≼ b ⊠ dt) :
    channelStep Q dt w_flow consumed gains (.finite b) closing =
    channelStep Q dt w_flow consumed gains .infinite closing := by
  have hslice : sliceQty Q dt (.finite b) = sliceQty Q dt .infinite := by
    simp only [sliceQty]
    exact fmin_eq_left hbig
  simp only [channelStep, hslice]

/-- Theorem 1D (Lipschitz Continuity in Finite Bandwidth b). -/
theorem theorem1_slice_lipschitz (Q dt b₁ b₂ : α)
    (hdt : 𝟘 ≼ dt) (hb : b₁ ≼ b₂) :
    let dq1 := sliceQty Q dt (.finite b₁)
    let dq2 := sliceQty Q dt (.finite b₂)
    (𝟘 ≼ dq2 ⊟ dq1) ∧ (dq2 ⊟ dq1 ≼ (b₂ ⊟ b₁) ⊠ dt) := by
  dsimp only [sliceQty]
  have hmul : b₁ ⊠ dt ≼ b₂ ⊠ dt := mul_le_mul_of_nonneg_right hb hdt
  have hmono : fmin Q (b₁ ⊠ dt) ≼ fmin Q (b₂ ⊠ dt) := fmin_le_fmin (F.le_refl Q) hmul
  refine ⟨sub_nonneg_of_le hmono, ?_⟩
  rw [sub_mul]
  cases F.le_total Q (b₁ ⊠ dt) with
  | inl h1 =>
    have h2 : Q ≼ b₂ ⊠ dt := F.le_trans h1 hmul
    rw [fmin_eq_left h1, fmin_eq_left h2, sub_self]
    exact sub_nonneg_of_le hmul
  | inr h1 =>
    rw [fmin_eq_right h1]
    exact sub_le_sub_right (b₁ ⊠ dt) (fmin_le_right Q (b₂ ⊠ dt))

/-- Theorem 1E (Unconnected Routing Conservation — Zero FLOW Double-Spend). -/
theorem theorem1_routing_conservation (Q dt w_flow consumed w_match w_rest : α)
    (gains : List α) (B : Bandwidth α) (closing : Bool) :
    let out := channelStep Q dt w_flow consumed gains B closing
    let m_tot := sumList out.mu_matches
    let routed_match := w_match ⊠ m_tot
    let unhandled_match := (𝟙 ⊟ w_match) ⊠ m_tot
    let routed_rest := w_rest ⊠ out.mu_rest
    let unhandled_rest := (𝟙 ⊟ w_rest) ⊠ out.mu_rest
    (((out.mu_flow ⊞ consumed) ⊞ (routed_match ⊞ unhandled_match)) ⊞
     (routed_rest ⊞ unhandled_rest)) ⊞ out.q_next = Q := by
  dsimp only
  have hm : (w_match ⊠ sumList (channelStep Q dt w_flow consumed gains B closing).mu_matches) ⊞
            ((𝟙 ⊟ w_match) ⊠ sumList (channelStep Q dt w_flow consumed gains B closing).mu_matches)
            = sumList (channelStep Q dt w_flow consumed gains B closing).mu_matches := by
    rw [← add_mul, F.add_comm w_match, sub_add_cancel, F.one_mul]
  have hr : (w_rest ⊠ (channelStep Q dt w_flow consumed gains B closing).mu_rest) ⊞
            ((𝟙 ⊟ w_rest) ⊠ (channelStep Q dt w_flow consumed gains B closing).mu_rest)
            = (channelStep Q dt w_flow consumed gains B closing).mu_rest := by
    rw [← add_mul, F.add_comm w_rest, sub_add_cancel, F.one_mul]
  rw [hm, hr]
  exact theorem1_conservation Q dt w_flow consumed gains B closing

/-- Theorem 1F (3E Discontinuity Impossibility of `q_after == 0` Branching). -/
def altRestOpen (Q dt w_flow G b : α) : α :=
  let dq := sliceQty Q dt (.finite b)
  let q_after := Q ⊟ dq
  let r_post := (𝟙 ⊟ G) ⊠ ((𝟙 ⊟ w_flow) ⊠ dq)
  @ite _ (q_after = 𝟘) (LinearOrderedField.decEq q_after 𝟘) r_post 𝟘

theorem theorem1_alt_discontinuous_at_threshold (Q dt w_flow G eps : α)
    (hQ : 𝟘 ≺ Q) (hdt : 𝟘 ≺ dt) (hw : w_flow ≺ 𝟙) (hG : G ≺ 𝟙) (heps : 𝟘 ≺ eps) :
    let b_hi := Q ⊘ dt
    let b_lo := b_hi ⊟ eps
    let jump := (𝟙 ⊟ G) ⊠ ((𝟙 ⊟ w_flow) ⊠ Q)
    (𝟘 ≺ jump) ∧ (altRestOpen Q dt w_flow G b_hi = jump) ∧ (altRestOpen Q dt w_flow G b_lo = 𝟘) := by
  have hdt0 : dt ≠ 𝟘 := fun h => hdt.2 h.symm
  have h1mw : 𝟘 ≺ 𝟙 ⊟ w_flow := by
    refine ⟨sub_nonneg_of_le hw.1, ?_⟩
    intro h0
    have h1 := sub_add_cancel (𝟙 : α) w_flow
    rw [← h0, F.zero_add] at h1
    exact hw.2 h1
  have h1mG : 𝟘 ≺ 𝟙 ⊟ G := by
    refine ⟨sub_nonneg_of_le hG.1, ?_⟩
    intro h0
    have h1 := sub_add_cancel (𝟙 : α) G
    rw [← h0, F.zero_add] at h1
    exact hG.2 h1
  have hjump_pos : 𝟘 ≺ (𝟙 ⊟ G) ⊠ ((𝟙 ⊟ w_flow) ⊠ Q) := mul_pos h1mG (mul_pos h1mw hQ)
  have hhi_mul : (Q ⊘ dt) ⊠ dt = Q := div_mul_cancel Q dt hdt0
  have hhi_dq : sliceQty Q dt (.finite (Q ⊘ dt)) = Q := by
    simp only [sliceQty, hhi_mul]
    exact fmin_eq_left (F.le_refl Q)
  have hhi_qa : Q ⊟ sliceQty Q dt (.finite (Q ⊘ dt)) = 𝟘 := by
    rw [hhi_dq, sub_self]
  have hlo_mul : ((Q ⊘ dt) ⊟ eps) ⊠ dt = Q ⊟ (eps ⊠ dt) := by
    rw [sub_mul, hhi_mul]
  have heps_dt : 𝟘 ≺ eps ⊠ dt := mul_pos heps hdt
  have hlo_le : Q ⊟ (eps ⊠ dt) ≼ Q := by
    have hneg : ⊝(eps ⊠ dt) ≼ 𝟘 := by
      have h' := add_le_add_right (⊝(eps ⊠ dt)) heps_dt.1
      rwa [F.zero_add, F.add_neg_cancel] at h'
    have h2 := F.add_le_add_left Q hneg
    rwa [add_zero, ← F.sub_eq_add_neg] at h2
  have hlo_dq : sliceQty Q dt (.finite ((Q ⊘ dt) ⊟ eps)) = Q ⊟ (eps ⊠ dt) := by
    simp only [sliceQty, hlo_mul]
    exact fmin_eq_right hlo_le
  have hlo_qa : Q ⊟ sliceQty Q dt (.finite ((Q ⊘ dt) ⊟ eps)) = eps ⊠ dt := by
    rw [hlo_dq]
    have h1 : (Q ⊟ (eps ⊠ dt)) ⊞ (eps ⊠ dt) = Q := sub_add_cancel Q (eps ⊠ dt)
    have h2 : (Q ⊟ (Q ⊟ (eps ⊠ dt))) ⊞ (Q ⊟ (eps ⊠ dt)) = (eps ⊠ dt) ⊞ (Q ⊟ (eps ⊠ dt)) := by
      rw [sub_add_cancel, F.add_comm, h1]
    rw [F.add_comm _ (Q ⊟ (eps ⊠ dt)), F.add_comm (eps ⊠ dt)] at h2
    exact add_left_cancel h2
  have hlo_qa_ne : Q ⊟ sliceQty Q dt (.finite ((Q ⊘ dt) ⊟ eps)) ≠ 𝟘 := by
    rw [hlo_qa]
    exact fun h => heps_dt.2 h.symm
  refine ⟨hjump_pos, ?_, ?_⟩
  · unfold altRestOpen
    dsimp only
    rw [hhi_qa, hhi_dq]
    cases LinearOrderedField.decEq (𝟘 : α) 𝟘 with
    | isTrue _ => rfl
    | isFalse h => exact False.elim (h rfl)
  · unfold altRestOpen
    dsimp only
    cases LinearOrderedField.decEq (Q ⊟ sliceQty Q dt (.finite ((Q ⊘ dt) ⊟ eps))) 𝟘 with
    | isTrue h => exact False.elim (hlo_qa_ne h)
    | isFalse _ => rfl

/-- Theorem 1G (Option P1 Open-Step Bandwidth Cap & Sealed Buffer Guarantee):
    While a channel is OPEN (`closing = false`), NO Adapter (even naive or adversarial!)
    can EVER touch `q_after` or exceed bandwidth `b * dt`:
    1. Total emitted measure equals `dq` identically:
       `μ_flow + consumed + ∑ μ_match + μ_rest = dq`,
    2. For finite `B = .finite b`, total emitted measure is strictly bounded by `b * dt` AND `Q`,
    3. Remaining buffer `q_next` equals `q_after` identically (100% sealed!). -/
theorem theorem1_open_bandwidth_cap (Q dt w_flow consumed b : α) (gains : List α) :
    let out := channelStep Q dt w_flow consumed gains (.finite b) false
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest = out.dq) ∧
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest ≼ b ⊠ dt) ∧
    (((out.mu_flow ⊞ consumed) ⊞ sumList out.mu_matches) ⊞ out.mu_rest ≼ Q) ∧
    (out.q_next = out.q_after) := by
  have hcons := theorem1_conservation Q dt w_flow consumed gains (.finite b) false
  dsimp only [channelStep] at hcons ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hcons
  let dq := sliceQty Q dt (.finite b)
  let q_after := Q ⊟ dq
  let tot := (((w_flow ⊠ dq) ⊞ consumed) ⊞ sumList (gains.map (fun g => g ⊠ (((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed)))) ⊞
             ((𝟙 ⊟ sumList gains) ⊠ (((𝟙 ⊟ w_flow) ⊠ dq) ⊟ consumed))
  have htot_eq : tot = dq := by
    have h1 : q_after ⊞ tot = q_after ⊞ dq := by
      rw [F.add_comm q_after tot, F.add_comm q_after dq]
      calc tot ⊞ q_after = Q := hcons
        _ = dq ⊞ q_after := by rw [F.add_comm dq q_after, sub_add_cancel]
    exact add_left_cancel h1
  change (tot = dq) ∧ (tot ≼ b ⊠ dt) ∧ (tot ≼ Q) ∧ ((if false then 𝟘 else q_after) = q_after)
  refine ⟨htot_eq, ?_, ?_, rfl⟩
  · rw [htot_eq]; exact fmin_le_right Q (b ⊠ dt)
  · rw [htot_eq]; exact fmin_le_left Q (b ⊠ dt)

/-- Theorem 1F+ (Strictly Positive Bandwidth Discontinuity Witness `0 < b_lo < b_hi`). -/
theorem theorem1_alt_discontinuous_pos_bandwidth (Q dt w_flow G eps : α)
    (hQ : 𝟘 ≺ Q) (hdt : 𝟘 ≺ dt) (hw : w_flow ≺ 𝟙) (hG : G ≺ 𝟙)
    (heps : 𝟘 ≺ eps) (heps_lt : eps ≺ (Q ⊘ dt)) :
    let b_hi := Q ⊘ dt
    let b_lo := b_hi ⊟ eps
    let jump := (𝟙 ⊟ G) ⊠ ((𝟙 ⊟ w_flow) ⊠ Q)
    (𝟘 ≺ b_lo) ∧ (𝟘 ≺ jump) ∧
    (altRestOpen Q dt w_flow G b_hi = jump) ∧ (altRestOpen Q dt w_flow G b_lo = 𝟘) := by
  have hbase := theorem1_alt_discontinuous_at_threshold Q dt w_flow G eps hQ hdt hw hG heps
  refine ⟨?_, hbase.1, hbase.2.1, hbase.2.2⟩
  refine ⟨sub_nonneg_of_le heps_lt.1, ?_⟩
  intro h0
  have h1 := sub_add_cancel (Q ⊘ dt) eps
  rw [← h0, F.zero_add] at h1
  exact heps_lt.2 h1

/-! ## Field-Generic N1 Proportional Gain Normalization & Adversarial Sanitized Theorem 1G+ -/

def fclampNonneg (x : α) : α := fmax 𝟘 x

theorem fclampNonneg_nonneg (x : α) : 𝟘 ≼ fclampNonneg x :=
  le_fmax_left 𝟘 x

theorem fclampNonneg_eq_self {x : α} (hx : 𝟘 ≼ x) : fclampNonneg x = x :=
  fmax_eq_right hx

def normalizeGains (gains : List α) : List α :=
  let clean := gains.map fclampNonneg
  let tot := sumList clean
  @ite _ (tot ≼ 𝟙) (LinearOrderedField.decLe tot 𝟙)
    clean
    (clean.map (fun g => g ⊘ tot))

theorem normalizeGains_bounds (gains : List α) :
    (∀ g ∈ normalizeGains gains, 𝟘 ≼ g) ∧ (sumList (normalizeGains gains) ≼ 𝟙) := by
  unfold normalizeGains
  dsimp only
  have hclean : ∀ g ∈ gains.map fclampNonneg, 𝟘 ≼ g := by
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨x, _, rfl⟩
    exact fclampNonneg_nonneg x
  split
  · rename_i hle
    exact ⟨hclean, hle⟩
  · rename_i hnle
    let clean := gains.map fclampNonneg
    let tot := sumList clean
    have h1le : 𝟙 ≼ tot := by
      cases F.le_total tot 𝟙 with
      | inl h => exact False.elim (hnle h)
      | inr h => exact h
    have h0le : 𝟘 ≼ tot := F.le_trans zero_le_one h1le
    have hne0 : tot ≠ 𝟘 := fun h0 => hnle (by change tot ≼ 𝟙; rw [h0]; exact zero_le_one)
    have hpos : 𝟘 ≺ tot := ⟨h0le, hne0.symm⟩
    have hinv : 𝟘 ≺ LinearOrderedField.inv tot := inv_pos hpos
    refine ⟨?_, ?_⟩
    · intro g hg
      rw [List.mem_map] at hg
      rcases hg with ⟨c, hc, rfl⟩
      exact F.mul_nonneg (hclean c hc) hinv.1
    · have hsum := sumList_map_mul clean (LinearOrderedField.inv tot)
      change sumList (clean.map (fun g => g ⊘ tot)) = tot ⊠ LinearOrderedField.inv tot at hsum
      change sumList (clean.map (fun g => g ⊘ tot)) ≼ 𝟙
      rw [hsum, F.mul_inv_cancel tot hne0]
      exact F.le_refl 𝟙

theorem normalizeGains_eq_self (gains : List α)
    (hnn : ∀ g ∈ gains, 𝟘 ≼ g) (hle : sumList gains ≼ 𝟙) :
    normalizeGains gains = gains := by
  unfold normalizeGains
  dsimp only
  have hmap : ∀ (xs : List α), (∀ g ∈ xs, 𝟘 ≼ g) → xs.map fclampNonneg = xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons g gs ih =>
      intro h
      simp only [List.map_cons]
      rw [fclampNonneg_eq_self (h g (List.Mem.head _)),
          ih (fun y hy => h y (List.Mem.tail _ hy))]
  rw [hmap gains hnn]
  split
  · rfl
  · rename_i hn; exact False.elim (hn hle)

theorem normalizeGains_sum_eq_one_of_gt_one (gains : List α)
    (hgt : 𝟙 ≺ sumList (gains.map fclampNonneg)) :
    sumList (normalizeGains gains) = 𝟙 := by
  unfold normalizeGains
  dsimp only
  split
  · rename_i hle
    exact False.elim (hgt.2 (F.le_antisymm hgt.1 hle))
  · rename_i hnle
    let clean := gains.map fclampNonneg
    let tot := sumList clean
    have hne0 : tot ≠ 𝟘 := fun h0 => hnle (by change tot ≼ 𝟙; rw [h0]; exact zero_le_one)
    have hsum := sumList_map_mul clean (LinearOrderedField.inv tot)
    change sumList (clean.map (fun g => g ⊘ tot)) = tot ⊠ LinearOrderedField.inv tot at hsum
    change sumList (clean.map (fun g => g ⊘ tot)) = 𝟙
    rw [hsum]
    exact F.mul_inv_cancel tot hne0

/-- N1 Pairwise Proportional Ratio Invariant:
    Scaling two non-negative gains `g₁, g₂` by the shared normalizing factor preserves
    their exact cross-product ratio `g'₁ * g₂ = g'₂ * g₁`! -/
theorem normalizeGains_ratio_preserved (g₁ g₂ tot : α) :
    (g₁ ⊘ tot) ⊠ g₂ = (g₂ ⊘ tot) ⊠ g₁ := by
  unfold fdiv
  calc (g₁ ⊠ LinearOrderedField.inv tot) ⊠ g₂
      = g₁ ⊠ (LinearOrderedField.inv tot ⊠ g₂) := F.mul_assoc _ _ _
    _ = g₁ ⊠ (g₂ ⊠ LinearOrderedField.inv tot) := by rw [F.mul_comm (LinearOrderedField.inv tot) g₂]
    _ = (g₂ ⊠ LinearOrderedField.inv tot) ⊠ g₁ := F.mul_comm _ _

/-- Core-Sanitized Theorem 1 Step: unconditionally sanitizes arbitrary/adversarial `w_flow`,
    `rawConsumed`, `rawGains`, and `rawB` before applying `channelStep`. -/
def sanitizedChannelStep (Q dt rawWFlow rawConsumed : α) (rawGains : List α)
    (rawB : Bandwidth α) (closing : Bool) : ChannelStepOut α × α :=
  let B' : Bandwidth α := match rawB with
    | .infinite => .infinite
    | .finite b => .finite (fclampNonneg b)
  let dt' := fclampNonneg dt
  let w' := fclamp rawWFlow 𝟘 𝟙
  let dq := sliceQty Q dt' B'
  let bud := (𝟙 ⊟ w') ⊠ dq
  let c' := fclamp rawConsumed 𝟘 bud
  let gs' := normalizeGains rawGains
  (channelStep Q dt' w' c' gs' B' closing, c')

/-- Even when an arbitrary or misbehaving Adapter returns out-of-range bandwidths, negative or
excessive consumption, or match gains whose sum exceeds $1$, Core sanitization (clamping $b \ge 0$,
$\Delta\tau \ge 0$, $W_{\text{flow}} \in [0, 1]$, $c \in [0, \text{budget}]$, and proportionally
normalizing match gains whenever $\sum_k \max(0, g_k) > 1$ while preserving pairwise ratios)
unconditionally guarantees:

1. Non-negativity of every output component ($\mu_{\text{flow}}, c', \mu_{\text{match}, k}, \mu_{\text{rest}}, q_{\text{next}} \ge 0$);
2. Exact measure conservation ($\mu_{\text{flow}} + c' + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$);
3. Strict open-step bandwidth cap: total measure emitted during an open step never exceeds
   $\max(0, b) \cdot \max(0, \Delta\tau)$ and $q_{\text{next}} = q_{\text{after}}$. -/
@[ogmr_spec couplingThreeExit 40 "Adversarial Safety and Proportional Gain Normalization"]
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
  dsimp only [sanitizedChannelStep]
  let b' := fclampNonneg b
  let dt' := fclampNonneg dt
  let w' := fclamp rawWFlow 𝟘 𝟙
  let dq := sliceQty Q dt' (.finite b')
  let bud := (𝟙 ⊟ w') ⊠ dq
  let c' := fclamp rawConsumed 𝟘 bud
  let gs' := normalizeGains rawGains
  have hb' : 𝟘 ≼ b' := fclampNonneg_nonneg b
  have hdt' : 𝟘 ≼ dt' := fclampNonneg_nonneg dt
  have hw' := fclamp_bounds (x := rawWFlow) (zero_le_one (α := α))
  have hdq0 : 𝟘 ≼ dq := le_fmin hQ (F.mul_nonneg hb' hdt')
  have hbud0 : 𝟘 ≼ bud := F.mul_nonneg (sub_nonneg_of_le hw'.2) hdq0
  have hc' := fclamp_bounds (x := rawConsumed) hbud0
  have hgs' := normalizeGains_bounds rawGains
  have hnn := theorem1_nonneg Q dt' w' c' gs' (.finite b') false
    hQ hdt' hb' hw'.1 hw'.2 hc'.1 hc'.2 hgs'.1 hgs'.2
  have hcap := theorem1_open_bandwidth_cap Q dt' w' c' b' gs'
  have hcons := theorem1_conservation Q dt' w' c' gs' (.finite b') false
  exact ⟨hnn.2.2.1, hc'.1, hnn.2.2.2.2.2.1, hnn.2.2.2.2.2.2.1, hnn.2.2.2.2.2.2.2,
         hcap.2.1, hcons, hcap.2.2.2⟩

end ChannelTheorems
end OGMR
