import OGMR.Field
import OGMR.SpecAttr

/-!
  # OGMR.Lexicon — Theorem 2 (IFF No-Arbitrage) & Exact Rational APSP Compiler

  1. Proves Theorem 2 (Complete IFF Unit-Invariant No-Arbitrage Theorem with Conversion Loss)
     constructively via Multiplicative Bellman-Ford + Pigeonhole Principle on `Fin n`.
  2. Proves APSP primary-key safety (`∏ r ≤ ∏ (1 - l) ≤ 1`) and Multi-hop Lyapunov Monotonicity.
  3. Provides executable `Lexicon`, Bellman-Ford registration validator (`validateNoArbitrage`),
     and exact rational lexicographic Floyd-Warshall APSP compiler (`compileLexicon`)
     maximizing `(∏ rate, ∏ (1 - loss), -hops)` with zero floating-point rounding!
-/

namespace OGMR
open scoped FieldOps

structure ConvEdge (n : Nat) (α : Type) where
  u : Fin n
  v : Fin n
  rate : α
  loss : α
  deriving DecidableEq, Repr

section LexiconTheorems

variable {α : Type} [F : LinearOrderedField α]

def ValidEdge {n : Nat} (e : ConvEdge n α) : Prop :=
  (𝟘 ≺ e.rate) ∧ (𝟘 ≼ e.loss) ∧ (e.loss ≺ 𝟙)

def edgeGain {n : Nat} (e : ConvEdge n α) : α := e.rate ⊘ (𝟙 ⊟ e.loss)
def edgeCost {n : Nat} (e : ConvEdge n α) : α := (𝟙 ⊟ e.loss) ⊘ e.rate

theorem one_sub_loss_pos {n : Nat} {e : ConvEdge n α} (he : ValidEdge e) : 𝟘 ≺ (𝟙 ⊟ e.loss) := by
  refine ⟨sub_nonneg_of_le he.2.2.1, ?_⟩
  intro h0
  have h1 := sub_add_cancel (𝟙 : α) e.loss
  rw [← h0, F.zero_add] at h1
  exact he.2.2.2 h1

theorem edgeGain_pos {n : Nat} {e : ConvEdge n α} (he : ValidEdge e) : 𝟘 ≺ edgeGain e :=
  div_pos he.1 (one_sub_loss_pos he)

theorem edgeCost_pos {n : Nat} {e : ConvEdge n α} (he : ValidEdge e) : 𝟘 ≺ edgeCost e :=
  div_pos (one_sub_loss_pos he) he.1

theorem edgeGain_mul_edgeCost {n : Nat} {e : ConvEdge n α} (he : ValidEdge e) :
    edgeGain e ⊠ edgeCost e = 𝟙 := by
  unfold edgeGain edgeCost fdiv
  have hr0 : e.rate ≠ 𝟘 := fun h => he.1.2 h.symm
  have h1l := one_sub_loss_pos he
  have h1l0 : 𝟙 ⊟ e.loss ≠ 𝟘 := fun h => h1l.2 h.symm
  calc (e.rate ⊠ LinearOrderedField.inv (𝟙 ⊟ e.loss)) ⊠ ((𝟙 ⊟ e.loss) ⊠ LinearOrderedField.inv e.rate)
      = (e.rate ⊠ (LinearOrderedField.inv (𝟙 ⊟ e.loss) ⊠ (𝟙 ⊟ e.loss))) ⊠ LinearOrderedField.inv e.rate := by
          rw [F.mul_assoc, ← F.mul_assoc (LinearOrderedField.inv (𝟙 ⊟ e.loss)), ← F.mul_assoc]
    _ = (e.rate ⊠ 𝟙) ⊠ LinearOrderedField.inv e.rate := by rw [inv_mul_cancel _ h1l0]
    _ = e.rate ⊠ LinearOrderedField.inv e.rate := by rw [mul_one]
    _ = 𝟙 := F.mul_inv_cancel e.rate hr0

def IsValidValuation {n : Nat} (edges : List (ConvEdge n α)) (val : Fin n → α) : Prop :=
  (∀ m : Fin n, 𝟘 ≺ val m) ∧
  (∀ e ∈ edges, (e.loss ⊠ val e.u) ⊞ (e.rate ⊠ val e.v) ≼ val e.u)

theorem valuation_edge_iff_cost {n : Nat} {e : ConvEdge n α} (he : ValidEdge e) (val : Fin n → α) :
    ((e.loss ⊠ val e.u) ⊞ (e.rate ⊠ val e.v) ≼ val e.u) ↔ (val e.v ≼ edgeCost e ⊠ val e.u) := by
  have hr0 : e.rate ≠ 𝟘 := fun h => he.1.2 h.symm
  have hstep : ((e.loss ⊠ val e.u) ⊞ (e.rate ⊠ val e.v) ≼ val e.u) ↔
               (e.rate ⊠ val e.v ≼ (𝟙 ⊟ e.loss) ⊠ val e.u) := by
    constructor
    · intro h
      have h1 := add_le_add_right (⊝(e.loss ⊠ val e.u)) h
      rw [F.add_comm (e.loss ⊠ val e.u), F.add_assoc, F.add_neg_cancel, add_zero] at h1
      rw [sub_mul, F.one_mul, F.sub_eq_add_neg]
      exact h1
    · intro h
      rw [sub_mul, F.one_mul, F.sub_eq_add_neg] at h
      have h1 := F.add_le_add_left (e.loss ⊠ val e.u) h
      rw [F.add_comm (e.loss ⊠ val e.u) (val e.u ⊞ _), F.add_assoc, neg_add_cancel, add_zero] at h1
      exact h1
  rw [hstep]
  constructor
  · intro h
    have hinv := inv_pos he.1
    have h1 := mul_le_mul_of_nonneg_left h hinv.1
    rw [← F.mul_assoc, inv_mul_cancel e.rate hr0, F.one_mul] at h1
    unfold edgeCost fdiv
    rw [F.mul_comm (𝟙 ⊟ e.loss), F.mul_assoc]
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h he.1.1
    have hrhs : e.rate ⊠ (edgeCost e ⊠ val e.u) = (𝟙 ⊟ e.loss) ⊠ val e.u := by
      unfold edgeCost fdiv
      calc e.rate ⊠ (((𝟙 ⊟ e.loss) ⊠ LinearOrderedField.inv e.rate) ⊠ val e.u)
          = (e.rate ⊠ ((𝟙 ⊟ e.loss) ⊠ LinearOrderedField.inv e.rate)) ⊠ val e.u := (F.mul_assoc _ _ _).symm
        _ = (e.rate ⊠ (LinearOrderedField.inv e.rate ⊠ (𝟙 ⊟ e.loss))) ⊠ val e.u := by
              rw [F.mul_comm (𝟙 ⊟ e.loss) (LinearOrderedField.inv e.rate)]
        _ = ((e.rate ⊠ LinearOrderedField.inv e.rate) ⊠ (𝟙 ⊟ e.loss)) ⊠ val e.u := by
              rw [← F.mul_assoc e.rate]
        _ = (𝟙 ⊠ (𝟙 ⊟ e.loss)) ⊠ val e.u := by rw [F.mul_inv_cancel e.rate hr0]
        _ = (𝟙 ⊟ e.loss) ⊠ val e.u := by rw [F.one_mul]
    rwa [hrhs] at h1

theorem valuation_edge_iff_gain {n : Nat} {e : ConvEdge n α} (he : ValidEdge e) (val : Fin n → α) :
    ((e.loss ⊠ val e.u) ⊞ (e.rate ⊠ val e.v) ≼ val e.u) ↔ (edgeGain e ⊠ val e.v ≼ val e.u) := by
  rw [valuation_edge_iff_cost he val]
  have hgp := edgeGain_pos he
  have hcp := edgeCost_pos he
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h hgp.1
    rw [← F.mul_assoc, edgeGain_mul_edgeCost he, F.one_mul] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h hcp.1
    rw [← F.mul_assoc, F.mul_comm (edgeCost e), edgeGain_mul_edgeCost he, F.one_mul] at h1
    exact h1

inductive Walk {n : Nat} (edges : List (ConvEdge n α)) : Fin n → Fin n → Type where
  | nil (s : Fin n) : Walk edges s s
  | cons {s m t : Fin n} (e : ConvEdge n α) (he : e ∈ edges)
         (hu : e.u = s) (hv : e.v = m) (rest : Walk edges m t) : Walk edges s t

def walkLen {n : Nat} {edges : List (ConvEdge n α)} {s t : Fin n} : Walk edges s t → Nat
  | .nil _ => 0
  | .cons _ _ _ _ rest => walkLen rest + 1

def walkGain {n : Nat} {edges : List (ConvEdge n α)} {s t : Fin n} : Walk edges s t → α
  | .nil _ => 𝟙
  | .cons e _ _ _ rest => edgeGain e ⊠ walkGain rest

def walkCost {n : Nat} {edges : List (ConvEdge n α)} {s t : Fin n} : Walk edges s t → α
  | .nil _ => 𝟙
  | .cons e _ _ _ rest => edgeCost e ⊠ walkCost rest

def walkRateProd {n : Nat} {edges : List (ConvEdge n α)} {s t : Fin n} : Walk edges s t → α
  | .nil _ => 𝟙
  | .cons e _ _ _ rest => e.rate ⊠ walkRateProd rest

def walkRetentionProd {n : Nat} {edges : List (ConvEdge n α)} {s t : Fin n} : Walk edges s t → α
  | .nil _ => 𝟙
  | .cons e _ _ _ rest => (𝟙 ⊟ e.loss) ⊠ walkRetentionProd rest

def walkAppend {n : Nat} {edges : List (ConvEdge n α)} {a b c : Fin n} :
    Walk edges a b → Walk edges b c → Walk edges a c
  | .nil _, q => q
  | .cons e he hu hv rest, q => .cons e he hu hv (walkAppend rest q)

omit F in
theorem walkLen_append {n : Nat} {edges : List (ConvEdge n α)} {a b c : Fin n}
    (p : Walk edges a b) (q : Walk edges b c) :
    walkLen (walkAppend p q) = walkLen p + walkLen q := by
  induction p with
  | nil _ => simp [walkAppend, walkLen]
  | cons e he hu hv rest ih => simp [walkAppend, walkLen, ih]; omega

theorem walkCost_append {n : Nat} {edges : List (ConvEdge n α)} {a b c : Fin n}
    (p : Walk edges a b) (q : Walk edges b c) :
    walkCost (walkAppend p q) = walkCost p ⊠ walkCost q := by
  induction p with
  | nil _ => simp [walkAppend, walkCost, F.one_mul]
  | cons e he hu hv rest ih => simp [walkAppend, walkCost, ih, F.mul_assoc]

theorem walkGain_pos {n : Nat} {edges : List (ConvEdge n α)} (hE : ∀ e ∈ edges, ValidEdge e)
    {s t : Fin n} (p : Walk edges s t) : 𝟘 ≺ walkGain p := by
  induction p with
  | nil _ => exact zero_lt_one
  | cons e he _ _ rest ih => exact mul_pos (edgeGain_pos (hE e he)) ih

theorem walkCost_pos {n : Nat} {edges : List (ConvEdge n α)} (hE : ∀ e ∈ edges, ValidEdge e)
    {s t : Fin n} (p : Walk edges s t) : 𝟘 ≺ walkCost p := by
  induction p with
  | nil _ => exact zero_lt_one
  | cons e he _ _ rest ih => exact mul_pos (edgeCost_pos (hE e he)) ih

theorem walkGain_mul_walkCost {n : Nat} {edges : List (ConvEdge n α)}
    (hE : ∀ e ∈ edges, ValidEdge e) {s t : Fin n} (p : Walk edges s t) :
    walkGain p ⊠ walkCost p = 𝟙 := by
  induction p with
  | nil _ => exact F.one_mul 𝟙
  | cons e he _ _ rest ih =>
    simp only [walkGain, walkCost]
    calc (edgeGain e ⊠ walkGain rest) ⊠ (edgeCost e ⊠ walkCost rest)
        = (edgeGain e ⊠ edgeCost e) ⊠ (walkGain rest ⊠ walkCost rest) := by
            rw [F.mul_assoc, ← F.mul_assoc (walkGain rest), F.mul_comm (walkGain rest) (edgeCost e),
                F.mul_assoc (edgeCost e), ← F.mul_assoc]
      _ = 𝟙 ⊠ 𝟙 := by rw [edgeGain_mul_edgeCost (hE e he), ih]
      _ = 𝟙 := F.one_mul 𝟙

theorem walkGain_le_one_iff_one_le_walkCost {n : Nat} {edges : List (ConvEdge n α)}
    (hE : ∀ e ∈ edges, ValidEdge e) {s t : Fin n} (p : Walk edges s t) :
    (walkGain p ≼ 𝟙) ↔ (𝟙 ≼ walkCost p) := by
  have hgp := walkGain_pos hE p
  have hcp := walkCost_pos hE p
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hcp.1
    rw [walkGain_mul_walkCost hE p, F.one_mul] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h hgp.1
    rw [mul_one, walkGain_mul_walkCost hE p] at h1
    exact h1

theorem walk_telescoping {n : Nat} {edges : List (ConvEdge n α)}
    (hE : ∀ e ∈ edges, ValidEdge e) {val : Fin n → α} (hval : IsValidValuation edges val)
    {s t : Fin n} (p : Walk edges s t) :
    walkGain p ⊠ val t ≼ val s := by
  induction p with
  | nil s =>
    simp only [walkGain, F.one_mul]
    exact F.le_refl (val s)
  | cons e he hu hv rest ih =>
    simp only [walkGain]
    rw [F.mul_assoc]
    have h1 : edgeGain e ⊠ (walkGain rest ⊠ val _) ≼ edgeGain e ⊠ val _ :=
      mul_le_mul_of_nonneg_left ih (edgeGain_pos (hE e he)).1
    have h2 : edgeGain e ⊠ val e.v ≼ val e.u :=
      (valuation_edge_iff_gain (hE e he) val).mp (hval.2 e he)
    rw [hu, hv] at h2
    exact F.le_trans h1 h2

/-- Theorem 2A (Necessity). -/
theorem theorem2_necessity {n : Nat} {edges : List (ConvEdge n α)}
    (hE : ∀ e ∈ edges, ValidEdge e)
    (hval : ∃ val, IsValidValuation edges val) :
    ∀ {s : Fin n} (c : Walk edges s s), walkGain c ≼ 𝟙 := by
  rcases hval with ⟨val, hv⟩
  intro s c
  have htel := walk_telescoping hE hv c
  have h1 : walkGain c ⊠ val s ≼ 𝟙 ⊠ val s := by rwa [F.one_mul]
  exact le_of_mul_le_mul_right h1 (hv.1 s)

/-- Corollary 2B (APSP Safety). -/
theorem theorem2_rate_le_retention_le_one {n : Nat} {edges : List (ConvEdge n α)}
    (hE : ∀ e ∈ edges, ValidEdge e) {s t : Fin n} (p : Walk edges s t) :
    (walkRateProd p = walkGain p ⊠ walkRetentionProd p) ∧
    (𝟘 ≺ walkRetentionProd p) ∧
    (walkRetentionProd p ≼ 𝟙) := by
  induction p with
  | nil _ => exact ⟨(F.one_mul 𝟙).symm, zero_lt_one, F.le_refl 𝟙⟩
  | cons e he _ _ rest ih =>
    rcases ih with ⟨heq, hpos, hle1⟩
    have h1l_pos := one_sub_loss_pos (hE e he)
    have h1l_ne : 𝟙 ⊟ e.loss ≠ 𝟘 := fun h => h1l_pos.2 h.symm
    have h1l_le1 : 𝟙 ⊟ e.loss ≼ 𝟙 := by
      have hneg : ⊝e.loss ≼ 𝟘 := by
        have h' := add_le_add_right (⊝e.loss) (hE e he).2.1
        rwa [F.zero_add, F.add_neg_cancel] at h'
      have h2 := F.add_le_add_left (𝟙 : α) hneg
      rwa [add_zero, ← F.sub_eq_add_neg] at h2
    refine ⟨?_, mul_pos h1l_pos hpos, ?_⟩
    · simp only [walkRateProd, walkGain, walkRetentionProd]
      rw [heq]
      calc e.rate ⊠ (walkGain rest ⊠ walkRetentionProd rest)
          = (edgeGain e ⊠ (𝟙 ⊟ e.loss)) ⊠ (walkGain rest ⊠ walkRetentionProd rest) := by
              unfold edgeGain; rw [div_mul_cancel e.rate (𝟙 ⊟ e.loss) h1l_ne]
        _ = (edgeGain e ⊠ walkGain rest) ⊠ ((𝟙 ⊟ e.loss) ⊠ walkRetentionProd rest) := by
              rw [F.mul_assoc, ← F.mul_assoc (𝟙 ⊟ e.loss), F.mul_comm (𝟙 ⊟ e.loss) (walkGain rest),
                  F.mul_assoc (walkGain rest), ← F.mul_assoc]
    · simp only [walkRetentionProd]
      calc (𝟙 ⊟ e.loss) ⊠ walkRetentionProd rest
          ≼ 𝟙 ⊠ walkRetentionProd rest := mul_le_mul_of_nonneg_right h1l_le1 hpos.1
        _ = walkRetentionProd rest := F.one_mul _
        _ ≼ 𝟙 := hle1

theorem theorem2_apsp_no_gain_cycle {n : Nat} {edges : List (ConvEdge n α)}
    (hE : ∀ e ∈ edges, ValidEdge e) {s : Fin n} (c : Walk edges s s)
    (hnoarb : walkGain c ≼ 𝟙) :
    walkRateProd c ≼ 𝟙 := by
  rcases theorem2_rate_le_retention_le_one hE c with ⟨heq, hret_pos, hret_le1⟩
  rw [heq]
  calc walkGain c ⊠ walkRetentionProd c
      ≼ 𝟙 ⊠ walkRetentionProd c := mul_le_mul_of_nonneg_right hnoarb hret_pos.1
    _ = walkRetentionProd c := F.one_mul _
    _ ≼ 𝟙 := hret_le1

/-- Theorem 2C (Multi-hop Lyapunov Monotonicity). -/
def hopWasteVal {n : Nat} {edges : List (ConvEdge n α)} (val : Fin n → α)
    {s t : Fin n} : Walk edges s t → α → α
  | .nil _, _ => 𝟘
  | .cons e _ _ _ rest, mu =>
      (e.loss ⊠ val e.u ⊠ mu) ⊞ hopWasteVal val rest (e.rate ⊠ mu)

def hopFinalMu {n : Nat} {edges : List (ConvEdge n α)} {s t : Fin n} :
    Walk edges s t → α → α
  | .nil _, mu => mu
  | .cons e _ _ _ rest, mu => hopFinalMu rest (e.rate ⊠ mu)

/-- Along any valid multi-hop measure conversion path $p : s \leadsto t$, the sum of the
valued cumulative conversion waste across intermediate hops plus the valued output quantity at $t$
never exceeds the initial valued input at $s$:

$$\text{waste}_V(p, \mu) + V(t) \cdot \mu_{\text{out}} \le V(s) \cdot \mu$$

Thus measure conversions act as a strict Lyapunov monotone functional over the Lexicon. -/
@[ogmr_spec coreLexicon 50 "Multi-Hop Conversion Lyapunov Monotonicity"]
theorem theorem2_multihop_lyapunov_monotone {n : Nat} {edges : List (ConvEdge n α)}
    {val : Fin n → α} (hval : IsValidValuation edges val)
    {s t : Fin n} (p : Walk edges s t) (mu : α) (hmu : 𝟘 ≼ mu)
    (hE : ∀ e ∈ edges, ValidEdge e) :
    hopWasteVal val p mu ⊞ (val t ⊠ hopFinalMu p mu) ≼ val s ⊠ mu := by
  induction p generalizing mu with
  | nil s =>
    simp only [hopWasteVal, hopFinalMu, F.zero_add]
    exact F.le_refl (val s ⊠ mu)
  | cons e he hu hv rest ih =>
    simp only [hopWasteVal, hopFinalMu]
    have hmu' : 𝟘 ≼ e.rate ⊠ mu := F.mul_nonneg (hE e he).1.1 hmu
    have hrest := ih (e.rate ⊠ mu) hmu'
    rw [F.add_assoc]
    have h1 := F.add_le_add_left (e.loss ⊠ val e.u ⊠ mu) hrest
    have hedge : (e.loss ⊠ val e.u) ⊞ (e.rate ⊠ val e.v) ≼ val e.u := hval.2 e he
    have h2 : ((e.loss ⊠ val e.u) ⊞ (e.rate ⊠ val e.v)) ⊠ mu ≼ val e.u ⊠ mu :=
      mul_le_mul_of_nonneg_right hedge hmu
    have hre : (e.rate ⊠ val e.v) ⊠ mu = val e.v ⊠ (e.rate ⊠ mu) := by
      rw [F.mul_comm e.rate (val e.v), F.mul_assoc]
    rw [add_mul, hre] at h2
    rw [hv] at h2
    rw [hu] at h2
    have h1' : e.loss ⊠ val e.u ⊠ mu ⊞ (hopWasteVal val rest (e.rate ⊠ mu) ⊞ val _ ⊠ hopFinalMu rest (e.rate ⊠ mu)) ≼
               e.loss ⊠ val e.u ⊠ mu ⊞ val _ ⊠ (e.rate ⊠ mu) := h1
    rw [hu] at h1' ⊢
    exact F.le_trans h1' h2

def walkVerts {n : Nat} {edges : List (ConvEdge n α)} {s t : Fin n} : Walk edges s t → List (Fin n)
  | .nil s => [s]
  | .cons _ _ _ _ rest => s :: walkVerts rest

omit F in
theorem walkVerts_length {n : Nat} {edges : List (ConvEdge n α)} {s t : Fin n}
    (p : Walk edges s t) : (walkVerts p).length = walkLen p + 1 := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ rest ih => simp [walkVerts, walkLen, ih]

def splitWalkAt {n : Nat} {edges : List (ConvEdge n α)} {s t : Fin n}
    (p : Walk edges s t) (x : Fin n) (hx : x ∈ walkVerts p) :
    Σ' (p1 : Walk edges s x) (p2 : Walk edges x t),
      walkLen p1 + walkLen p2 = walkLen p ∧
      walkCost p1 ⊠ walkCost p2 = walkCost p :=
  match p with
  | .nil s =>
    have hxs : s = x := (by simpa [walkVerts] using hx : x = s).symm
    hxs ▸ ⟨.nil s, .nil s, rfl, F.one_mul 𝟙⟩
  | .cons (s := s') e he hu hv rest =>
    if hxs : s' = x then
      hxs ▸ ⟨.nil s', .cons e he hu hv rest, by simp [walkLen], F.one_mul _⟩
    else
      have hmem : x ∈ walkVerts rest := by
        simp only [walkVerts, List.mem_cons] at hx
        cases hx with
        | inl h => exact False.elim (hxs h.symm)
        | inr h => exact h
      match splitWalkAt rest x hmem with
      | ⟨p1, p2, hlen, hcost⟩ =>
        ⟨.cons e he hu hv p1, p2, by simp [walkLen]; omega, by simp only [walkCost, F.mul_assoc, hcost]⟩

theorem filter_ne_length_lt {β : Type} [DecidableEq β] (u : List β) (x : β) (hx : x ∈ u) :
    (u.filter (fun y => decide (y ≠ x))).length < u.length := by
  induction u with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      have hfilt : ((y :: ys).filter (fun z => decide (z ≠ y))) = ys.filter (fun z => decide (z ≠ y)) := by simp
      rw [hfilt]
      have hle : (ys.filter (fun z => decide (z ≠ y))).length ≤ ys.length := List.length_filter_le _ _
      simp only [List.length_cons]
      omega
    · have hfilt : ((y :: ys).filter (fun z => decide (z ≠ x))) = y :: (ys.filter (fun z => decide (z ≠ x))) := by
        simp [hyx]
      rw [hfilt]
      simp only [List.length_cons]
      cases hx with
      | head => exact False.elim (hyx rfl)
      | tail _ hmem =>
        have := ih hmem
        omega

theorem pigeonhole_dup {β : Type} [DecidableEq β] :
    ∀ (l u : List β), (∀ x ∈ l, x ∈ u) → u.length < l.length →
      ∃ x, ∃ (a b : List β), l = a ++ [x] ++ b ∧ x ∈ b := by
  intro l
  induction l with
  | nil => intro u _ hlt; simp at hlt
  | cons x xs ih =>
    intro u hsub hlt
    by_cases hmem : x ∈ xs
    · exact ⟨x, [], xs, rfl, hmem⟩
    · let u' := u.filter (fun y => decide (y ≠ x))
      have hxu : x ∈ u := hsub x (List.Mem.head _)
      have hu'_lt : u'.length < u.length := filter_ne_length_lt u x hxu
      have hsub' : ∀ y ∈ xs, y ∈ u' := by
        intro y hy
        simp only [u', List.mem_filter, decide_eq_true_eq]
        exact ⟨hsub y (List.Mem.tail _ hy), fun heq => hmem (heq ▸ hy)⟩
      have hlt' : u'.length < xs.length := by
        simp only [List.length_cons] at hlt
        omega
      rcases ih u' hsub' hlt' with ⟨z, a, b, hxs, hzb⟩
      exact ⟨z, x :: a, b, by simp [hxs], hzb⟩

theorem shorten_long_walk {n : Nat} {edges : List (ConvEdge n α)}
    (hE : ∀ e ∈ edges, ValidEdge e)
    (hnoarb : ∀ {x : Fin n} (c : Walk edges x x), walkGain c ≼ 𝟙)
    {s t : Fin n} (p : Walk edges s t) (hlen : n ≤ walkLen p) :
    ∃ (p' : Walk edges s t), walkLen p' < walkLen p ∧ walkCost p' ≼ walkCost p := by
  have hv_len : (List.finRange n).length < (walkVerts p).length := by
    rw [List.length_finRange, walkVerts_length]
    omega
  have hdup : ∃ x a b, walkVerts p = a ++ [x] ++ b ∧ x ∈ b :=
    pigeonhole_dup (walkVerts p) (List.finRange n) (fun x _ => List.mem_finRange x) hv_len
  have hremove : ∀ {s t : Fin n} (w : Walk edges s t),
      (∃ x a b, walkVerts w = a ++ [x] ++ b ∧ x ∈ b) →
      ∃ (w' : Walk edges s t), walkLen w' < walkLen w ∧ walkCost w' ≼ walkCost w := by
    intro s0 t0 w
    induction w with
    | nil s0 =>
      rintro ⟨x, a, b, hEq, hxb⟩
      simp only [walkVerts] at hEq
      have hlen_eq := congrArg List.length hEq
      simp only [List.length_singleton, List.length_append] at hlen_eq
      have hb_pos : 0 < b.length := List.length_pos_of_mem hxb
      omega
    | cons e he hu hv rest ih =>
      rename_i s0 m0 t0
      rintro ⟨x, a, b, hEq, hxb⟩
      cases a with
      | nil =>
        simp only [walkVerts, List.nil_append, List.singleton_append, List.cons.injEq] at hEq
        rcases hEq with ⟨hxs, htail⟩
        subst hxs
        subst htail
        rcases splitWalkAt rest s0 hxb with ⟨c_tail, p2, hclen, hccost⟩
        let cyc : Walk edges s0 s0 := .cons e he hu hv c_tail
        have hcyc_gain : walkGain cyc ≼ 𝟙 := hnoarb cyc
        have hcyc_cost : 𝟙 ≼ walkCost cyc :=
          (walkGain_le_one_iff_one_le_walkCost hE cyc).mp hcyc_gain
        have hp2_pos := walkCost_pos hE p2
        refine ⟨p2, ?_, ?_⟩
        · simp only [walkLen]; omega
        · calc walkCost p2
              = 𝟙 ⊠ walkCost p2 := (F.one_mul _).symm
            _ ≼ walkCost cyc ⊠ walkCost p2 := mul_le_mul_of_nonneg_right hcyc_cost hp2_pos.1
            _ = (edgeCost e ⊠ walkCost c_tail) ⊠ walkCost p2 := rfl
            _ = edgeCost e ⊠ (walkCost c_tail ⊠ walkCost p2) := F.mul_assoc _ _ _
            _ = edgeCost e ⊠ walkCost rest := by rw [hccost]
            _ = walkCost (.cons e he hu hv rest) := rfl
      | cons y ys =>
        simp only [walkVerts, List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, htail⟩
        rcases ih ⟨x, ys, b, htail, hxb⟩ with ⟨rest', hlt', hcost'⟩
        refine ⟨.cons e he hu hv rest', ?_, ?_⟩
        · simp only [walkLen]; omega
        · simp only [walkCost]
          exact mul_le_mul_of_nonneg_left hcost' (edgeCost_pos (hE e he)).1
  exact hremove p hdup

def relaxNode {n : Nat} (edges : List (ConvEdge n α)) (prev : Fin n → α) (m : Fin n) : α :=
  edges.foldl (fun acc e => if e.v = m then fmin acc (edgeCost e ⊠ prev e.u) else acc) (prev m)

def bf {n : Nat} (edges : List (ConvEdge n α)) : Nat → Fin n → α
  | 0, _ => 𝟙
  | k + 1, m => relaxNode edges (bf edges k) m

theorem foldl_min_le_init {n : Nat} (es : List (ConvEdge n α)) (prev : Fin n → α) (m : Fin n) (init : α) :
    es.foldl (fun acc e => if e.v = m then fmin acc (edgeCost e ⊠ prev e.u) else acc) init ≼ init := by
  induction es generalizing init with
  | nil => exact F.le_refl init
  | cons e es ih =>
    simp only [List.foldl_cons]
    split
    · exact F.le_trans (ih _) (fmin_le_left _ _)
    · exact ih _

theorem foldl_min_le_edge {n : Nat} (es : List (ConvEdge n α)) (prev : Fin n → α) (m : Fin n) (init : α)
    (e : ConvEdge n α) (he : e ∈ es) (hv : e.v = m) :
    es.foldl (fun acc e' => if e'.v = m then fmin acc (edgeCost e' ⊠ prev e'.u) else acc) init
    ≼ edgeCost e ⊠ prev e.u := by
  induction es generalizing init with
  | nil => cases he
  | cons e' es ih =>
    simp only [List.foldl_cons]
    cases he with
    | head =>
      simp only [hv, ↓reduceIte]
      exact F.le_trans (foldl_min_le_init es prev m _) (fmin_le_right _ _)
    | tail _ hmem => exact ih _ hmem

theorem foldl_min_witness {n : Nat} (es : List (ConvEdge n α)) (prev : Fin n → α) (m : Fin n) (init : α) :
    es.foldl (fun acc e => if e.v = m then fmin acc (edgeCost e ⊠ prev e.u) else acc) init = init ∨
    ∃ e ∈ es, e.v = m ∧
      es.foldl (fun acc e' => if e'.v = m then fmin acc (edgeCost e' ⊠ prev e'.u) else acc) init
      = edgeCost e ⊠ prev e.u := by
  induction es generalizing init with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    split
    · rename_i hv
      rcases ih (fmin init (edgeCost e ⊠ prev e.u)) with hinit | ⟨e', he', hv', hEq⟩
      · cases LinearOrderedField.decLe init (edgeCost e ⊠ prev e.u) with
        | isTrue hle =>
          rw [fmin_eq_left hle] at hinit ⊢
          exact Or.inl hinit
        | isFalse hnle =>
          have hge : edgeCost e ⊠ prev e.u ≼ init := by
            cases F.le_total init (edgeCost e ⊠ prev e.u) with
            | inl h => exact False.elim (hnle h)
            | inr h => exact h
          rw [fmin_eq_right hge] at hinit ⊢
          exact Or.inr ⟨e, List.Mem.head _, hv, hinit⟩
      · exact Or.inr ⟨e', List.Mem.tail _ he', hv', hEq⟩
    · rcases ih init with hinit | ⟨e', he', hv', hEq⟩
      · exact Or.inl hinit
      · exact Or.inr ⟨e', List.Mem.tail _ he', hv', hEq⟩

theorem bf_le_prev {n : Nat} (edges : List (ConvEdge n α)) (k : Nat) (m : Fin n) :
    bf edges (k + 1) m ≼ bf edges k m :=
  foldl_min_le_init edges (bf edges k) m (bf edges k m)

theorem bf_le_edge {n : Nat} (edges : List (ConvEdge n α)) (k : Nat)
    (e : ConvEdge n α) (he : e ∈ edges) :
    bf edges (k + 1) e.v ≼ edgeCost e ⊠ bf edges k e.u :=
  foldl_min_le_edge edges (bf edges k) e.v (bf edges k e.v) e he rfl

theorem bf_pos {n : Nat} (edges : List (ConvEdge n α)) (hE : ∀ e ∈ edges, ValidEdge e) :
    ∀ (k : Nat) (m : Fin n), 𝟘 ≺ bf edges k m := by
  intro k
  induction k with
  | zero => intro _; exact zero_lt_one
  | succ k ih =>
    intro m
    rcases foldl_min_witness edges (bf edges k) m (bf edges k m) with hEq | ⟨e, he, _, hEq⟩
    · rw [bf, relaxNode, hEq]; exact ih m
    · rw [bf, relaxNode, hEq]; exact mul_pos (edgeCost_pos (hE e he)) (ih e.u)

theorem bf_attained_by_walk {n : Nat} (edges : List (ConvEdge n α)) :
    ∀ (k : Nat) (m : Fin n),
      ∃ (s : Fin n) (p : Walk edges s m), walkLen p ≤ k ∧ walkCost p = bf edges k m := by
  intro k
  induction k with
  | zero => intro m; exact ⟨m, .nil m, Nat.le_refl 0, rfl⟩
  | succ k ih =>
    intro m
    rcases foldl_min_witness edges (bf edges k) m (bf edges k m) with hEq | ⟨e, he, hv, hEq⟩
    · rcases ih m with ⟨s, p, hlen, hcost⟩
      refine ⟨s, p, Nat.le_succ_of_le hlen, ?_⟩
      rw [bf, relaxNode, hEq, hcost]
    · rcases ih e.u with ⟨s, p, hlen, hcost⟩
      let step : Walk edges e.u m := .cons e he rfl hv (.nil m)
      let p' : Walk edges s m := walkAppend p step
      refine ⟨s, p', ?_, ?_⟩
      · rw [walkLen_append]; simp [step, walkLen]; omega
      · rw [bf, relaxNode, hEq, walkCost_append, hcost]
        simp only [step, walkCost, mul_one, F.mul_comm]

theorem bf_le_walkCost {n : Nat} (edges : List (ConvEdge n α)) (hE : ∀ e ∈ edges, ValidEdge e) :
    ∀ (k : Nat) {s t : Fin n} (p : Walk edges s t), walkLen p ≤ k → bf edges k t ≼ walkCost p := by
  intro k
  induction k with
  | zero =>
    intro s t p hlen
    cases p with
    | nil s => exact F.le_refl 𝟙
    | cons _ _ _ _ _ => simp [walkLen] at hlen
  | succ k _ =>
    intro s t p hlen
    cases p with
    | nil s =>
      have hmono : ∀ j, bf edges j s ≼ 𝟙 := by
        intro j
        induction j with
        | zero => exact F.le_refl 𝟙
        | succ j ihj => exact F.le_trans (bf_le_prev edges j s) ihj
      exact hmono (k + 1)
    | cons e he hu hv rest =>
      have hprop : ∀ {u v : Fin n} (q : Walk edges u v) (j : Nat),
          bf edges (j + walkLen q) v ≼ walkCost q ⊠ bf edges j u := by
        intro u v q
        induction q with
        | nil u =>
          intro j
          simp only [walkLen, Nat.add_zero, walkCost, F.one_mul]
          exact F.le_refl _
        | cons e1 he1 hu1 hv1 qrest ihq =>
          intro j
          have hstep1 : bf edges ((j + 1) + walkLen qrest) _ ≼ walkCost qrest ⊠ bf edges (j + 1) _ :=
            ihq (j + 1)
          have hstep2 : bf edges (j + 1) e1.v ≼ edgeCost e1 ⊠ bf edges j e1.u :=
            bf_le_edge edges j e1 he1
          rw [hu1, hv1] at hstep2
          have hstep3 : walkCost qrest ⊠ bf edges (j + 1) _ ≼ walkCost qrest ⊠ (edgeCost e1 ⊠ bf edges j _) :=
            mul_le_mul_of_nonneg_left hstep2 (walkCost_pos hE qrest).1
          have hidx : j + (walkLen qrest + 1) = (j + 1) + walkLen qrest := by omega
          simp only [walkLen, walkCost]
          rw [hidx]
          have hcomb := F.le_trans hstep1 hstep3
          rw [← F.mul_assoc, F.mul_comm (walkCost qrest) (edgeCost e1)] at hcomb
          exact hcomb
      let w : Walk edges s t := Walk.cons e he hu hv rest
      have hw_le : walkLen w ≤ k + 1 := hlen
      let j := (k + 1) - walkLen w
      have hj : j + walkLen w = k + 1 := by omega
      have h1 : bf edges (j + walkLen w) t ≼ walkCost w ⊠ bf edges j s := hprop w j
      rw [hj] at h1
      have hbf_le_one : ∀ r, bf edges r s ≼ 𝟙 := by
        intro r
        induction r with
        | zero => exact F.le_refl 𝟙
        | succ r ihr => exact F.le_trans (bf_le_prev edges r s) ihr
      have h2 : walkCost w ⊠ bf edges j s ≼ walkCost w ⊠ 𝟙 :=
        mul_le_mul_of_nonneg_left (hbf_le_one j) (walkCost_pos hE w).1
      rw [mul_one] at h2
      exact F.le_trans h1 h2

theorem bf_stabilizes {n : Nat} (edges : List (ConvEdge n α))
    (hE : ∀ e ∈ edges, ValidEdge e)
    (hnoarb : ∀ {x : Fin n} (c : Walk edges x x), walkGain c ≼ 𝟙)
    (m : Fin n) :
    bf edges (n + 1) m = bf edges n m := by
  apply F.le_antisymm (bf_le_prev edges n m)
  rcases bf_attained_by_walk edges (n + 1) m with ⟨s, p, hlen, hcost⟩
  rw [← hcost]
  by_cases hlt : walkLen p ≤ n
  · exact bf_le_walkCost edges hE n p hlt
  · have hge : n ≤ walkLen p := by omega
    rcases shorten_long_walk hE hnoarb p hge with ⟨p', hp'lt, hp'cost⟩
    have hp'le : walkLen p' ≤ n := by omega
    exact F.le_trans (bf_le_walkCost edges hE n p' hp'le) hp'cost

/-- Theorem 2D (Constructive Sufficiency). -/
theorem theorem2_sufficiency {n : Nat} (edges : List (ConvEdge n α))
    (hE : ∀ e ∈ edges, ValidEdge e)
    (hnoarb : ∀ {x : Fin n} (c : Walk edges x x), walkGain c ≼ 𝟙) :
    ∃ val : Fin n → α, IsValidValuation edges val := by
  refine ⟨bf edges n, bf_pos edges hE n, ?_⟩
  intro e he
  rw [valuation_edge_iff_cost (hE e he)]
  rw [← bf_stabilizes edges hE hnoarb e.v]
  exact bf_le_edge edges n e he

/-- **Global No-Arbitrage Equivalence**: A Lexicon's conversion graph admits a strictly positive
unit-consistent measure valuation $V : M \to \mathbb{R}_{>0}$ satisfying
$V(v) \cdot \text{rate}(e) \le (1 - \text{loss}(e)) \cdot V(u)$ on every directed conversion edge
$e = (u \to v)$ (with $\text{rate}(e) > 0$ and $0 \le \text{loss}(e) < 1$) **if and only if**
every directed cycle $c$ satisfies:

$$\prod_{e \in c} \frac{\text{rate}(e)}{1 - \text{loss}(e)} \le 1$$

Because every factor $1 - \text{loss}(e) \in (0, 1]$, this implies $\prod_{e \in c} \text{rate}(e) \le \prod_{e \in c} (1 - \text{loss}(e)) \le 1$,
so no cyclic sequence of conversions can create measure out of nothing. Core decides this condition
globally at Lexicon build time via Bellman-Ford relaxation. -/
@[ogmr_spec coreLexicon 40 "Global No-Arbitrage Equivalence"]
theorem theorem2_no_arbitrage_iff {n : Nat} (edges : List (ConvEdge n α))
    (hE : ∀ e ∈ edges, ValidEdge e) :
    (∃ val : Fin n → α, IsValidValuation edges val) ↔
    (∀ {s : Fin n} (c : Walk edges s s), walkGain c ≼ 𝟙) :=
  ⟨theorem2_necessity hE, theorem2_sufficiency edges hE⟩

end LexiconTheorems

/-! ## Executable Exact-Rational Lexicon & Lexicographic APSP Compiler -/

/-- Concept parameter domains are closed, non-empty intervals $[\text{lo}, \text{hi}] \subseteq [-\infty, +\infty]$
allowing single-sided or double-sided unbounded endpoints (`none` denotes $-\infty$ on `lo` and $+\infty$
on `hi`, matching `-INFINITY` / `+INFINITY` in C11 and `null` / omitted bounds in JSON).
Whenever a graph node supplies finite parameter values, Core clamps each parameter into its
concept's validated `ParamRange` during graph compilation. -/
@[ogmr_spec coreLexicon 10 "Parameter Ranges and Clamping"]
structure ParamRange where
  lo : Option Rat := none
  hi : Option Rat := none
  deriving DecidableEq, Repr

def ParamRange.valid (r : ParamRange) : Bool :=
  match r.lo, r.hi with
  | some a, some b => decide (a ≤ b)
  | _, _ => true

def ParamRange.contains (r : ParamRange) (v : Rat) : Prop :=
  (match r.lo with | some a => a ≤ v | none => True) ∧
  (match r.hi with | some b => v ≤ b | none => True)

def ParamRange.clamp (r : ParamRange) (v : Rat) : Rat :=
  let v1 := match r.lo with | some a => if v < a then a else v | none => v
  match r.hi with | some b => if v1 > b then b else v1 | none => v1

theorem ParamRange.clamp_contains (r : ParamRange) (v : Rat) (hv : r.valid = true) :
    r.contains (r.clamp v) := by
  unfold ParamRange.valid at hv
  unfold ParamRange.contains ParamRange.clamp
  cases hlo : r.lo with
  | none =>
    cases hhi : r.hi with
    | none => exact ⟨trivial, trivial⟩
    | some b =>
      dsimp only
      by_cases h : v > b
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact ⟨trivial, Rat.not_lt.mp h⟩
  | some a =>
    cases hhi : r.hi with
    | none =>
      dsimp only
      by_cases h : v < a
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact ⟨Rat.not_lt.mp h, trivial⟩
    | some b =>
      simp only [hlo, hhi, decide_eq_true_eq] at hv
      dsimp only
      by_cases h1 : v < a
      · simp only [h1, ↓reduceIte]
        have hnot : ¬ (a > b) := Rat.not_lt.mpr hv
        simp only [hnot, ↓reduceIte]
        exact ⟨Rat.le_refl, hv⟩
      · simp only [h1, ↓reduceIte]
        have hav : a ≤ v := Rat.not_lt.mp h1
        by_cases h2 : v > b
        · simp only [h2, ↓reduceIte]
          exact ⟨hv, Rat.le_refl⟩
        · simp only [h2, ↓reduceIte]
          exact ⟨hav, Rat.not_lt.mp h2⟩

structure ConceptDef (nM : Nat) where
  name    : String
  measure : Option (Fin nM) := none
  params  : List ParamRange := []
  deriving DecidableEq, Repr

/-- A Lexicon defines the closed vocabulary of scalar **Measures** (each with a unique non-empty
UTF-8 name within the Measure namespace), **Concepts** (each with a unique non-empty UTF-8 name
within the separate Concept namespace, an optional bound Measure, and an ordered list of parameter
ranges), and directed **Conversions** `(u → v, rate > 0, 0 ≤ loss < 1)`.

When a conversion hop transfers $\mu$ units of $u$ to $v$:
- $(1 - \text{loss}) \cdot \mu$ leaves $u$ via `convOut(u)`;
- $\text{loss} \cdot \mu$ dissipates directly as unhandled measure of $u$ (`unhandled(u)`);
- $\text{rate} \cdot \mu$ enters $v$ via `convIn(v)`. -/
@[ogmr_spec coreLexicon 20 "Measures, Concepts, and Conversion Edges"]
structure Lexicon (nM nC : Nat) where
  measureNames : Fin nM → String
  converts     : List (ConvEdge nM Rat)
  concepts     : Fin nC → ConceptDef nM

/-- Exact rational APSP path entry: maximizes `(rateProd, retentionProd, -hops)`! -/
structure ConvRoute (nM : Nat) where
  rateProd      : Rat
  retentionProd : Rat
  hops          : Nat
  edges         : List (ConvEdge nM Rat)
  deriving DecidableEq, Repr

/-- Deterministic lexicographic comparator on vertex-ID lists (4th tie-breaker ensuring
    100% Import-order-independent canonical APSP path selection when `(rateProd, retentionProd, hops)` tie). -/
def lexLtNat : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if y < x then false
    else lexLtNat xs ys

def routeVertKey {nM : Nat} (r : ConvRoute nM) : List Nat :=
  r.edges.map (fun e => e.v.val)

/-- Strictly better under OGMR lexicographic order:
    1. higher `rateProd` (max total efficiency),
    2. higher `retentionProd` (min total loss `1 - retentionProd`),
    3. fewer `hops`,
    4. lexicographically smaller intermediate/target `MeasureId` sequence (canonical tie-breaker). -/
def routeBetter {nM : Nat} (a b : ConvRoute nM) : Bool :=
  if a.rateProd > b.rateProd then true
  else if a.rateProd < b.rateProd then false
  else if a.retentionProd > b.retentionProd then true
  else if a.retentionProd < b.retentionProd then false
  else if a.hops < b.hops then true
  else if b.hops < a.hops then false
  else lexLtNat (routeVertKey a) (routeVertKey b)

def optRouteBetter {nM : Nat} (cand : ConvRoute nM) : Option (ConvRoute nM) → Bool
  | none => true
  | some cur => routeBetter cand cur

def composeRoute {nM : Nat} (p q : ConvRoute nM) : ConvRoute nM :=
  { rateProd := p.rateProd * q.rateProd
  , retentionProd := p.retentionProd * q.retentionProd
  , hops := p.hops + q.hops
  , edges := p.edges ++ q.edges }

/-! ### Memoized `O(nM · |E|)` Bellman-Ford Layer Evaluator + Exact `bf` Equivalence -/

def bfStepVec {n : Nat} (edges : List (ConvEdge n Rat)) (prev : { arr : Array Rat // arr.size = n }) :
    { arr : Array Rat // arr.size = n } :=
  let prevFn : Fin n → Rat := fun u => prev.1[u.val]'(by rw [prev.2]; exact u.isLt)
  ⟨Array.ofFn (n := n) (fun m => relaxNode edges prevFn m), Array.size_ofFn⟩

def bfMemoVec {n : Nat} (edges : List (ConvEdge n Rat)) : Nat → { arr : Array Rat // arr.size = n }
  | 0 => ⟨Array.ofFn (n := n) (fun _ => (1 : Rat)), Array.size_ofFn⟩
  | k + 1 => bfStepVec edges (bfMemoVec edges k)

def bfFast {n : Nat} (edges : List (ConvEdge n Rat)) (k : Nat) (m : Fin n) : Rat :=
  let v := bfMemoVec edges k
  v.1[m.val]'(by rw [v.2]; exact m.isLt)

theorem bfFast_eq_bf {n : Nat} (edges : List (ConvEdge n Rat)) :
    ∀ (k : Nat) (m : Fin n), bfFast edges k m = bf edges k m := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [bfFast, bfMemoVec, bf, Array.getElem_ofFn]
    rfl
  | succ k ih =>
    intro m
    simp only [bfFast, bfMemoVec, bfStepVec, bf, Array.getElem_ofFn, Fin.eta]
    have hfn : (fun u : Fin n => (bfMemoVec edges k).1[u.val]'(by rw [(bfMemoVec edges k).2]; exact u.isLt)) = bf edges k := by
      funext u
      exact ih u
    exact congrArg (fun f => relaxNode edges f m) hfn

/-- Executable registration validator: checks edge domain (`r > 0, 0 ≤ l < 1`)
    and `O(nM · |E|)` memoized multiplicative Bellman-Ford stabilization (`bf (nM+1) == bf nM`)! -/
def validateConversions {nM : Nat} (edges : List (ConvEdge nM Rat)) : Bool :=
  let domainOk := edges.all (fun e => decide (0 < e.rate) && decide (0 ≤ e.loss) && decide (e.loss < 1))
  if !domainOk then false
  else
    let vnArr := bfMemoVec edges nM
    let vn1Arr := bfStepVec edges vnArr
    (List.finRange nM).all (fun m =>
      let v0 := vnArr.1[m.val]'(by rw [vnArr.2]; exact m.isLt)
      let v1 := vn1Arr.1[m.val]'(by rw [vn1Arr.2]; exact m.isLt)
      decide (v0 = v1))

/-- Formal Soundness Bridge: whenever executable `validateConversions edges = true`,
    every conversion edge is valid AND `bf edges nM` is a positive Lyapunov valuation
    satisfying Theorem 2 on every edge (`l * val u + r * val v ≤ val u`)! -/
theorem validateConversions_sound {nM : Nat} (edges : List (ConvEdge nM Rat))
    (hv : validateConversions edges = true) :
    (∀ e ∈ edges, ValidEdge e) ∧
    (∀ m : Fin nM, (0 : Rat) ≺ bf edges nM m) ∧
    (∀ e ∈ edges, (e.loss ⊠ bf edges nM e.u) ⊞ (e.rate ⊠ bf edges nM e.v) ≼ bf edges nM e.u) := by
  unfold validateConversions at hv
  dsimp only at hv
  cases hdom : edges.all (fun e => decide (0 < e.rate) && decide (0 ≤ e.loss) && decide (e.loss < 1))
  · simp [hdom] at hv
  · simp only [hdom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    have hE : ∀ e ∈ edges, ValidEdge e := by
      intro e he
      have hall := List.all_eq_true.mp hdom e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨⟨hr, hl0⟩, hl1⟩
      exact ⟨⟨Rat.le_of_lt hr, fun h => Rat.ne_of_lt hr h⟩, hl0, ⟨Rat.le_of_lt hl1, fun h => Rat.ne_of_lt hl1 h⟩⟩
    have hstab : ∀ m : Fin nM, bf edges (nM + 1) m = bf edges nM m := by
      intro m
      have hfin := List.all_eq_true.mp hv m (List.mem_finRange m)
      simp only [decide_eq_true_eq] at hfin
      have eq0 : (bfMemoVec edges nM).1[m.val]'(by rw [(bfMemoVec edges nM).2]; exact m.isLt) = bf edges nM m :=
        bfFast_eq_bf edges nM m
      have eq1 : (bfStepVec edges (bfMemoVec edges nM)).1[m.val]'(by rw [(bfStepVec edges (bfMemoVec edges nM)).2]; exact m.isLt) = bf edges (nM + 1) m :=
        bfFast_eq_bf edges (nM + 1) m
      rw [← eq1, ← eq0]
      exact hfin.symm
    have hpos : ∀ m : Fin nM, (0 : Rat) ≺ bf edges nM m := fun m => bf_pos edges hE nM m
    refine ⟨hE, hpos, ?_⟩
    intro e he
    have hle := bf_le_edge edges nM e he
    rw [hstab e.v] at hle
    exact (valuation_edge_iff_cost (hE e he) (bf edges nM)).mpr hle

/-- Executable exact-rational Floyd-Warshall APSP compiler (`O(n³)` materialized array!). -/
def compileApsp {nM : Nat} (edges : List (ConvEdge nM Rat)) : Fin nM → Fin nM → Option (ConvRoute nM) :=
  let idx (i j : Nat) : Nat := i * nM + j
  let initArr : Array (Option (ConvRoute nM)) :=
    Array.ofFn (n := nM * nM) (fun p =>
      let i := p.val / nM
      let j := p.val % nM
      let base : Option (ConvRoute nM) :=
        if i = j then some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } else none
      edges.foldl (fun acc e =>
        if e.u.val = i ∧ e.v.val = j then
          let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
          if optRouteBetter cand acc then some cand else acc
        else acc) base)
  let finalArr : Array (Option (ConvRoute nM)) :=
    (List.finRange nM).foldl (fun dist k =>
      Array.ofFn (n := nM * nM) (fun p =>
        let i := p.val / nM
        let j := p.val % nM
        let cur := dist[idx i j]?.join
        match dist[idx i k.val]?.join, dist[idx k.val j]?.join with
        | some pik, some pkj =>
          let cand := composeRoute pik pkj
          if optRouteBetter cand cur then some cand else cur
        | _, _ => cur)) initArr
  fun i j => finalArr[idx i.val j.val]?.join

/-- N1 + 2A: non-empty pairwise-distinct names within a namespace. -/
def allNonEmptyDistinct : List String → Bool
  | [] => true
  | s :: ss => !s.isEmpty && !(ss.contains s) && allNonEmptyDistinct ss

/-- Validates Theorem 2 conversions, concept `ParamRange` bounds (`[lo, hi] ∩ ℝ ≠ ∅`),
    and N1+2A separate non-empty unique namespaces for Measures and Concepts. -/
def validateLexicon {nM nC : Nat} (lex : Lexicon nM nC) : Bool :=
  let mNames := (List.finRange nM).map lex.measureNames
  let cNames := (List.finRange nC).map (fun c => (lex.concepts c).name)
  allNonEmptyDistinct mNames &&
  allNonEmptyDistinct cNames &&
  validateConversions lex.converts &&
  (List.finRange nC).all (fun c => (lex.concepts c).params.all ParamRange.valid)

private theorem rat_mul_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) : (0 : Rat) < a * b := by
  have hp := OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt ha, Rat.ne_of_lt ha⟩ ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩
  exact Rat.lt_iff_le_and_ne.mpr ⟨hp.1, hp.2⟩

theorem compileApsp_rateProd_pos {nM : Nat} (edges : List (ConvEdge nM Rat))
    (hdom : ∀ e ∈ edges, (0 : Rat) < e.rate) (u v : Fin nM) (rt : ConvRoute nM)
    (hrt : compileApsp edges u v = some rt) : (0 : Rat) < rt.rateProd := by
  unfold compileApsp at hrt
  dsimp only at hrt
  let idx (i j : Nat) : Nat := i * nM + j
  let arrPos (arr : Array (Option (ConvRoute nM))) : Prop :=
    ∀ p : Nat, ∀ r : ConvRoute nM, arr[p]?.join = some r → (0 : Rat) < r.rateProd
  have hgetElem? : ∀ {α : Type} (n : Nat) (f : Fin n → α) (p : Nat),
      (Array.ofFn f)[p]? = if h : p < n then some (f ⟨p, h⟩) else none := by
    intro α n f p
    by_cases hp : p < n
    · simp only [hp, ↓reduceDIte]
      rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hp), Array.getElem_ofFn]
    · simp only [hp, ↓reduceDIte]
      exact Array.getElem?_eq_none (by rw [Array.size_ofFn]; omega)
  have hinit : arrPos (Array.ofFn (n := nM * nM) (fun p =>
      let i := p.val / nM
      let j := p.val % nM
      let base : Option (ConvRoute nM) :=
        if i = j then some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } else none
      edges.foldl (fun acc e =>
        if e.u.val = i ∧ e.v.val = j then
          let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
          if optRouteBetter cand acc then some cand else acc
        else acc) base)) := by
    intro p r hr
    rw [hgetElem?] at hr
    by_cases hp : p < nM * nM
    · simp only [hp, ↓reduceDIte] at hr
      replace hr : (edges.foldl (fun acc e =>
        if e.u.val = p / nM ∧ e.v.val = p % nM then
          let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
          if optRouteBetter cand acc then some cand else acc
        else acc) (if p / nM = p % nM then some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } else none)) = some r := hr
      have hfold : ∀ (es : List (ConvEdge nM Rat)) (acc : Option (ConvRoute nM)),
          (∀ e ∈ es, (0 : Rat) < e.rate) →
          (∀ x, acc = some x → (0 : Rat) < x.rateProd) →
          ∀ x, es.foldl (fun a e =>
            if e.u.val = p / nM ∧ e.v.val = p % nM then
              let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
              if optRouteBetter cand a then some cand else a
            else a) acc = some x → (0 : Rat) < x.rateProd := by
        intro es
        induction es with
        | nil => intro acc _ hacc x hx; exact hacc x hx
        | cons e es ih =>
          intro acc hes hacc x hx
          simp only [List.foldl_cons] at hx
          apply ih _ (fun y hy => hes y (List.Mem.tail _ hy)) _ x hx
          intro y hy
          split at hy
          · split at hy
            · cases hy; exact hes e (List.Mem.head _)
            · exact hacc y hy
          · exact hacc y hy
      apply hfold edges _ hdom _ r hr
      intro x hx
      split at hx
      · cases hx; exact show (0 : Rat) < 1 by decide +kernel
      · cases hx
    · simp [hp, Option.join] at hr
  have hstep : ∀ (ks : List (Fin nM)) (dist : Array (Option (ConvRoute nM))),
      arrPos dist →
      arrPos (ks.foldl (fun d k =>
        Array.ofFn (n := nM * nM) (fun p =>
          let i := p.val / nM
          let j := p.val % nM
          let cur := d[idx i j]?.join
          match d[idx i k.val]?.join, d[idx k.val j]?.join with
          | some pik, some pkj =>
            let cand := composeRoute pik pkj
            if optRouteBetter cand cur then some cand else cur
          | _, _ => cur)) dist) := by
    intro ks
    induction ks with
    | nil => intro dist hd; exact hd
    | cons k ks ih =>
      intro dist hd
      simp only [List.foldl_cons]
      apply ih
      intro p r hr
      rw [hgetElem?] at hr
      by_cases hp : p < nM * nM
      · simp only [hp, ↓reduceDIte] at hr
        change (match dist[idx (p / nM) k.val]?.join, dist[idx k.val (p % nM)]?.join with
          | some pik, some pkj =>
            let cand := composeRoute pik pkj
            if optRouteBetter cand (dist[idx (p / nM) (p % nM)]?.join) then some cand else dist[idx (p / nM) (p % nM)]?.join
          | _, _ => dist[idx (p / nM) (p % nM)]?.join) = some r at hr
        cases h1 : dist[idx (p / nM) k.val]?.join with
        | none =>
          rw [h1] at hr; exact hd _ r hr
        | some pik =>
          rw [h1] at hr
          cases h2 : dist[idx k.val (p % nM)]?.join with
          | none =>
            rw [h2] at hr; exact hd _ r hr
          | some pkj =>
            rw [h2] at hr
            dsimp only at hr
            split at hr
            · cases hr
              exact rat_mul_pos (hd _ pik h1) (hd _ pkj h2)
            · exact hd _ r hr
      · simp [hp, Option.join] at hr
  exact hstep (List.finRange nM) _ hinit (idx u.val v.val) rt hrt

/-- Sealed `CompiledLexicon`: private constructor guarantees EVERY instance carries a machine-checked
    proof `valid : validateLexicon lexicon = true` and exact `compileApsp` routing table! -/
structure CompiledLexicon (nM nC : Nat) where
  private mk ::
  lexicon     : Lexicon nM nC
  routes      : Fin nM → Fin nM → Option (ConvRoute nM)
  valid       : validateLexicon lexicon = true
  routes_eq   : routes = compileApsp lexicon.converts

def compileLexicon {nM nC : Nat} (lex : Lexicon nM nC) : Option (CompiledLexicon nM nC) :=
  if h : validateLexicon lex = true then
    some ⟨lex, compileApsp lex.converts, h, rfl⟩
  else
    none

def compileLexiconChecked {nM nC : Nat} (lex : Lexicon nM nC)
    (h : validateLexicon lex = true := by decide +kernel) : CompiledLexicon nM nC :=
  ⟨lex, compileApsp lex.converts, h, rfl⟩

theorem CompiledLexicon.route_rateProd_pos {nM nC : Nat} (clex : CompiledLexicon nM nC)
    (u v : Fin nM) (rt : ConvRoute nM) (hrt : clex.routes u v = some rt) :
    (0 : Rat) < rt.rateProd := by
  have hv := clex.valid
  unfold validateLexicon at hv
  simp only [Bool.and_eq_true] at hv
  have hconv := hv.1.2
  have hsound := (validateConversions_sound clex.lexicon.converts hconv).1
  have hdom : ∀ e ∈ clex.lexicon.converts, (0 : Rat) < e.rate := by
    intro e he
    have hev := hsound e he
    exact Rat.lt_iff_le_and_ne.mpr ⟨hev.1.1, hev.1.2⟩
  rw [clex.routes_eq] at hrt
  exact compileApsp_rateProd_pos clex.lexicon.converts hdom u v rt hrt

/-! ## Formal Soundness of `validateLexicon` (N1 + 2A Dual Namespaces + Param Bounds + Theorem 2) -/

theorem allNonEmptyDistinct_sound (xs : List String) (h : allNonEmptyDistinct xs = true) :
    (∀ s ∈ xs, s ≠ "") ∧ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ hm => (by cases hm), List.Pairwise.nil⟩
  | cons s ss ih =>
    simp only [allNonEmptyDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hne, hnotmem⟩, hrest⟩
    have hih := ih hrest
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, hih.2⟩⟩
    · intro x hx
      cases hx with
      | head =>
        intro heq; subst heq
        simp [String.isEmpty] at hne
      | tail _ hm => exact hih.1 x hm
    · intro hm
      have hc : ss.contains s = true := List.contains_iff_mem.mpr hm
      rw [hc] at hnotmem
      cases hnotmem

private theorem nodup_map_finRange_injective {n : Nat} {β : Type} (f : Fin n → β)
    (hnd : ((List.finRange n).map f).Nodup) : Function.Injective f := by
  have hgen : ∀ (l : List (Fin n)), (l.map f).Nodup →
      ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
    intro l
    induction l with
    | nil => intro _ _ hx; cases hx
    | cons a as ih =>
      intro h x hx y hy hfeq
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
      rcases h with ⟨hnot, has_nd⟩
      cases hx with
      | head =>
        cases hy with
        | head => rfl
        | tail _ hmy => exact False.elim (hnot ⟨y, hmy, hfeq.symm⟩)
      | tail _ hmx =>
        cases hy with
        | head => exact False.elim (hnot ⟨x, hmx, hfeq⟩)
        | tail _ hmy => exact ih has_nd x hmx y hmy hfeq
  intro x y hxy
  exact hgen (List.finRange n) hnd x (List.mem_finRange x) y (List.mem_finRange y) hxy

theorem validateLexicon_sound {nM nC : Nat} (lex : Lexicon nM nC)
    (hv : validateLexicon lex = true) :
    (∀ m : Fin nM, lex.measureNames m ≠ "") ∧
    Function.Injective lex.measureNames ∧
    (∀ c : Fin nC, (lex.concepts c).name ≠ "") ∧
    Function.Injective (fun c : Fin nC => (lex.concepts c).name) ∧
    (∀ c : Fin nC, ∀ r ∈ (lex.concepts c).params, r.valid = true) ∧
    (∀ e ∈ lex.converts, ValidEdge e) ∧
    IsValidValuation lex.converts (bf lex.converts nM) := by
  unfold validateLexicon at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨hmN, hcN⟩, hconv⟩, hparams⟩
  have hmS := allNonEmptyDistinct_sound _ hmN
  have hcS := allNonEmptyDistinct_sound _ hcN
  have hcs := validateConversions_sound lex.converts hconv
  refine ⟨?_, nodup_map_finRange_injective _ hmS.2, ?_, nodup_map_finRange_injective _ hcS.2, ?_, hcs.1, ⟨hcs.2.1, hcs.2.2⟩⟩
  · intro m
    exact hmS.1 (lex.measureNames m) (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
  · intro c
    exact hcS.1 (lex.concepts c).name (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
  · intro c r hr
    have hc_ok := List.all_eq_true.mp hparams c (List.mem_finRange c)
    exact List.all_eq_true.mp hc_ok r hr

/-! ## Complete Formal Verification of `compileApsp`: Walk Soundness, Completeness & Global Lexicographic Optimality -/

def walkEdges {n : Nat} {edges : List (ConvEdge n Rat)} {s t : Fin n} :
    Walk edges s t → List (ConvEdge n Rat)
  | .nil _ => []
  | .cons e _ _ _ rest => e :: walkEdges rest

def routeOfWalk {n : Nat} {edges : List (ConvEdge n Rat)} {s t : Fin n}
    (w : Walk edges s t) : ConvRoute n :=
  { rateProd := walkRateProd w
  , retentionProd := walkRetentionProd w
  , hops := walkLen w
  , edges := walkEdges w }

def IsRouteWalk {n : Nat} (edges : List (ConvEdge n Rat)) (u v : Fin n) (rt : ConvRoute n) : Prop :=
  ∃ w : Walk edges u v, routeOfWalk w = rt

theorem walkRateProd_append {n : Nat} {edges : List (ConvEdge n Rat)} {a b c : Fin n}
    (p : Walk edges a b) (q : Walk edges b c) :
    walkRateProd (walkAppend p q) = walkRateProd p * walkRateProd q := by
  induction p with
  | nil _ => simp only [walkAppend, walkRateProd]; exact (LinearOrderedField.one_mul (walkRateProd q)).symm
  | cons e he hu hv rest ih =>
    simp only [walkAppend, walkRateProd, ih]
    exact (Rat.mul_assoc _ _ _).symm

theorem walkRetentionProd_append {n : Nat} {edges : List (ConvEdge n Rat)} {a b c : Fin n}
    (p : Walk edges a b) (q : Walk edges b c) :
    walkRetentionProd (walkAppend p q) = walkRetentionProd p * walkRetentionProd q := by
  induction p with
  | nil _ => simp only [walkAppend, walkRetentionProd]; exact (LinearOrderedField.one_mul (walkRetentionProd q)).symm
  | cons e he hu hv rest ih =>
    simp only [walkAppend, walkRetentionProd, ih]
    exact (Rat.mul_assoc _ _ _).symm

theorem walkEdges_append {n : Nat} {edges : List (ConvEdge n Rat)} {a b c : Fin n}
    (p : Walk edges a b) (q : Walk edges b c) :
    walkEdges (walkAppend p q) = walkEdges p ++ walkEdges q := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ _ ih => simp [walkAppend, walkEdges, ih]

theorem walkEdges_length {n : Nat} {edges : List (ConvEdge n Rat)} {s t : Fin n}
    (w : Walk edges s t) : (walkEdges w).length = walkLen w := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ rest ih => simp [walkEdges, walkLen, ih]

theorem routeOfWalk_append {n : Nat} {edges : List (ConvEdge n Rat)} {a b c : Fin n}
    (p : Walk edges a b) (q : Walk edges b c) :
    routeOfWalk (walkAppend p q) = composeRoute (routeOfWalk p) (routeOfWalk q) := by
  simp only [routeOfWalk, composeRoute, walkRateProd_append, walkRetentionProd_append,
             walkLen_append, walkEdges_append]

theorem lexLtNat_irrefl (xs : List Nat) : lexLtNat xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold lexLtNat
    have hnl : ¬ (x < x) := Nat.lt_irrefl x
    simp [hnl, ih]

theorem lexLtNat_asymm {a b : List Nat} (h : lexLtNat a b = true) : lexLtNat b a = false := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => cases h
    | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      unfold lexLtNat at h ⊢
      by_cases hxy : x < y
      · have hyx : ¬ (y < x) := fun hy => Nat.lt_asymm hxy hy
        simp [hyx, hxy]
      · simp only [hxy, ↓reduceIte] at h
        by_cases hyx : y < x
        · simp [hyx] at h
        · simp only [hyx, ↓reduceIte] at h ⊢
          have heq : x = y := by omega
          subst heq
          simp [hxy, ih h]

theorem lexLtNat_trans {a b c : List Nat}
    (hab : lexLtNat a b = true) (hbc : lexLtNat b c = true) : lexLtNat a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => cases hab
    | cons _ _ =>
      cases c with
      | nil => cases hbc
      | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => cases hab
    | cons y ys =>
      cases c with
      | nil => cases hbc
      | cons z zs =>
        unfold lexLtNat at hab hbc ⊢
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hyz : y < z
          · have hxz : x < z := Nat.lt_trans hxy hyz
            simp [hxz]
          · simp only [hyz, ↓reduceIte] at hbc
            by_cases hzy : z < y
            · simp [hzy] at hbc
            · have hyz_eq : y = z := by omega
              subst hyz_eq
              simp [hxy]
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hyx : y < x
          · simp [hyx] at hab
          · simp only [hyx, ↓reduceIte] at hab
            have hxy_eq : x = y := by omega
            subst hxy_eq
            by_cases hxz : x < z
            · simp [hxz]
            · simp only [hxz, ↓reduceIte] at hbc ⊢
              by_cases hzx : z < x
              · simp [hzx] at hbc
              · simp only [hzx, ↓reduceIte] at hbc ⊢
                exact ih hab hbc

theorem lexLtNat_eq_of_both_false {a b : List Nat} (hlen : a.length = b.length)
    (hab : lexLtNat a b = false) (hba : lexLtNat b a = false) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      unfold lexLtNat at hab hba
      by_cases hxy : x < y
      · simp [hxy] at hab
      · by_cases hyx : y < x
        · simp [hyx] at hba
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ↓reduceIte] at hab hba
          simp only [List.length_cons] at hlen
          rw [ih (by omega) hab hba]

theorem lexLtNat_append_not_true {a1 b1 a2 b2 : List Nat} (hlen1 : a1.length = b1.length)
    (h1 : lexLtNat a1 b1 = false) (h2 : lexLtNat a2 b2 = false) :
    lexLtNat (a1 ++ a2) (b1 ++ b2) = false := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => exact h2
    | cons _ _ => simp at hlen1
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hlen1
    | cons y ys =>
      simp only [List.cons_append]
      unfold lexLtNat at h1 ⊢
      by_cases hxy : x < y
      · simp [hxy] at h1
      · simp only [hxy, ↓reduceIte] at h1 ⊢
        by_cases hyx : y < x
        · simp [hyx]
        · simp only [hyx, ↓reduceIte] at h1 ⊢
          simp only [List.length_cons] at hlen1
          exact ih (by omega) h1

private theorem rat_lt_irrefl (x : Rat) : ¬ (x < x) := fun h => Rat.ne_of_lt h rfl
private theorem rat_lt_asymm {x y : Rat} (h : x < y) : ¬ (y < x) :=
  fun hyx => Rat.ne_of_lt h (Rat.le_antisymm (Rat.le_of_lt h) (Rat.le_of_lt hyx))
private theorem rat_lt_trans {x y z : Rat} (h1 : x < y) (h2 : y < z) : x < z := by
  have hle : x ≤ z := Rat.le_trans (Rat.le_of_lt h1) (Rat.le_of_lt h2)
  exact Rat.lt_iff_le_and_ne.mpr ⟨hle, fun heq => by
    subst heq
    exact Rat.ne_of_lt h1 (Rat.le_antisymm (Rat.le_of_lt h1) (Rat.le_of_lt h2))⟩
private theorem rat_eq_of_not_lt {x y : Rat} (h1 : ¬ (x < y)) (h2 : ¬ (y < x)) : x = y :=
  Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1)

theorem routeBetter_irrefl {nM : Nat} (a : ConvRoute nM) : routeBetter a a = false := by
  unfold routeBetter
  have hr : ¬ (a.rateProd < a.rateProd) := rat_lt_irrefl _
  have hret : ¬ (a.retentionProd < a.retentionProd) := rat_lt_irrefl _
  have hh : ¬ (a.hops < a.hops) := Nat.lt_irrefl _
  simp [gt_iff_lt, hr, hret, hh, lexLtNat_irrefl]

theorem routeBetter_asymm {nM : Nat} {a b : ConvRoute nM}
    (h : routeBetter a b = true) : routeBetter b a = false := by
  unfold routeBetter at h ⊢
  simp only [gt_iff_lt] at h ⊢
  by_cases hr1 : b.rateProd < a.rateProd
  · simp [hr1, rat_lt_asymm hr1]
  · simp only [hr1, ↓reduceIte] at h
    by_cases hr2 : a.rateProd < b.rateProd
    · simp [hr2] at h
    · simp only [hr2, ↓reduceIte] at h ⊢
      have hreq : a.rateProd = b.rateProd := rat_eq_of_not_lt hr2 hr1
      simp only [hreq, rat_lt_irrefl, ↓reduceIte]
      by_cases ht1 : b.retentionProd < a.retentionProd
      · simp [ht1, rat_lt_asymm ht1]
      · simp only [ht1, ↓reduceIte] at h
        by_cases ht2 : a.retentionProd < b.retentionProd
        · simp [ht2] at h
        · simp only [ht2, ↓reduceIte] at h ⊢
          have hteq : a.retentionProd = b.retentionProd := rat_eq_of_not_lt ht2 ht1
          simp only [hteq, rat_lt_irrefl, ↓reduceIte]
          by_cases hh1 : a.hops < b.hops
          · simp [hh1, Nat.lt_asymm hh1]
          · simp only [hh1, ↓reduceIte] at h
            by_cases hh2 : b.hops < a.hops
            · simp [hh2] at h
            · simp only [hh2, ↓reduceIte] at h ⊢
              have hheq : a.hops = b.hops := by omega
              simp [hheq, Nat.lt_irrefl, lexLtNat_asymm h]

theorem routeBetter_trans {nM : Nat} {a b c : ConvRoute nM}
    (hab : routeBetter a b = true) (hbc : routeBetter b c = true) :
    routeBetter a c = true := by
  unfold routeBetter at hab hbc ⊢
  simp only [gt_iff_lt] at hab hbc ⊢
  by_cases hr_ab : b.rateProd < a.rateProd
  · by_cases hr_bc : c.rateProd < b.rateProd
    · simp [rat_lt_trans hr_bc hr_ab]
    · simp only [hr_bc, ↓reduceIte] at hbc
      by_cases hr_cb : b.rateProd < c.rateProd
      · simp [hr_cb] at hbc
      · have hreq : b.rateProd = c.rateProd := rat_eq_of_not_lt hr_cb hr_bc
        rw [← hreq]; simp [hr_ab]
  · simp only [hr_ab, ↓reduceIte] at hab
    by_cases hr_ba : a.rateProd < b.rateProd
    · simp [hr_ba] at hab
    · simp only [hr_ba, ↓reduceIte] at hab
      have hreq_ab : a.rateProd = b.rateProd := rat_eq_of_not_lt hr_ba hr_ab
      rw [hreq_ab]
      by_cases hr_bc : c.rateProd < b.rateProd
      · simp [hr_bc]
      · simp only [hr_bc, ↓reduceIte] at hbc ⊢
        by_cases hr_cb : b.rateProd < c.rateProd
        · simp [hr_cb] at hbc
        · simp only [hr_cb, ↓reduceIte] at hbc ⊢
          by_cases ht_ab : b.retentionProd < a.retentionProd
          · by_cases ht_bc : c.retentionProd < b.retentionProd
            · simp [rat_lt_trans ht_bc ht_ab]
            · simp only [ht_bc, ↓reduceIte] at hbc
              by_cases ht_cb : b.retentionProd < c.retentionProd
              · simp [ht_cb] at hbc
              · have hteq : b.retentionProd = c.retentionProd := rat_eq_of_not_lt ht_cb ht_bc
                rw [← hteq]; simp [ht_ab]
          · simp only [ht_ab, ↓reduceIte] at hab
            by_cases ht_ba : a.retentionProd < b.retentionProd
            · simp [ht_ba] at hab
            · simp only [ht_ba, ↓reduceIte] at hab
              have hteq_ab : a.retentionProd = b.retentionProd := rat_eq_of_not_lt ht_ba ht_ab
              rw [hteq_ab]
              by_cases ht_bc : c.retentionProd < b.retentionProd
              · simp [ht_bc]
              · simp only [ht_bc, ↓reduceIte] at hbc ⊢
                by_cases ht_cb : b.retentionProd < c.retentionProd
                · simp [ht_cb] at hbc
                · simp only [ht_cb, ↓reduceIte] at hbc ⊢
                  by_cases hh_ab : a.hops < b.hops
                  · by_cases hh_bc : b.hops < c.hops
                    · simp [Nat.lt_trans hh_ab hh_bc]
                    · simp only [hh_bc, ↓reduceIte] at hbc
                      by_cases hh_cb : c.hops < b.hops
                      · simp [hh_cb] at hbc
                      · have hheq : b.hops = c.hops := by omega
                        rw [← hheq]; simp [hh_ab]
                  · simp only [hh_ab, ↓reduceIte] at hab
                    by_cases hh_ba : b.hops < a.hops
                    · simp [hh_ba] at hab
                    · simp only [hh_ba, ↓reduceIte] at hab
                      have hheq_ab : a.hops = b.hops := by omega
                      rw [hheq_ab]
                      by_cases hh_bc : b.hops < c.hops
                      · simp [hh_bc]
                      · simp only [hh_bc, ↓reduceIte] at hbc ⊢
                        by_cases hh_cb : c.hops < b.hops
                        · simp [hh_cb] at hbc
                        · simp only [hh_cb, ↓reduceIte] at hbc ⊢
                          exact lexLtNat_trans hab hbc

private theorem routeBetter_false_step {nM : Nat} {w cur cand : ConvRoute nM}
    (hw : routeBetter w cur = false) (hcand : routeBetter cand cur = true) :
    routeBetter w cand = false := by
  cases hwc : routeBetter w cand
  · rfl
  · have hbad := routeBetter_trans hwc hcand
    rw [hw] at hbad; cases hbad

private def WellFormedRoute {nM : Nat} (r : ConvRoute nM) : Prop :=
  (0 : Rat) < r.rateProd ∧ (0 : Rat) < r.retentionProd ∧ r.edges.length = r.hops

private theorem routeOfWalk_wf {nM : Nat} {edges : List (ConvEdge nM Rat)}
    (hE : ∀ e ∈ edges, ValidEdge e) {u v : Fin nM} (w : Walk edges u v) :
    WellFormedRoute (routeOfWalk w) := by
  have hret := (theorem2_rate_le_retention_le_one hE w).2.1
  have hgain := walkGain_pos hE w
  have hrp_eq := (theorem2_rate_le_retention_le_one hE w).1
  have hrp_pos := OGMR.mul_pos (α := Rat) hgain hret
  rw [← hrp_eq] at hrp_pos
  exact ⟨Rat.lt_iff_le_and_ne.mpr ⟨hrp_pos.1, hrp_pos.2⟩,
         Rat.lt_iff_le_and_ne.mpr ⟨hret.1, hret.2⟩,
         walkEdges_length w⟩

private theorem rat_mul_le_mul_pos {a1 b1 a2 b2 : Rat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (ha1 : (0 : Rat) < a1) (hb2 : (0 : Rat) < b2) :
    a1 * a2 ≤ b1 * b2 := by
  have s1 : a1 * a2 ≤ a1 * b2 := mul_le_mul_of_nonneg_left (α := Rat) h2 (Rat.le_of_lt ha1)
  have s2 : a1 * b2 ≤ b1 * b2 := mul_le_mul_of_nonneg_right (α := Rat) h1 (Rat.le_of_lt hb2)
  exact Rat.le_trans s1 s2

private theorem rat_mul_lt_of_lt_le_pos {a1 b1 a2 b2 : Rat}
    (h1 : a1 < b1) (h2 : a2 ≤ b2) (ha2 : (0 : Rat) < a2) (hb1 : (0 : Rat) < b1) :
    a1 * a2 < b1 * b2 := by
  have s1 : a1 * a2 < b1 * a2 := by
    have hle : a1 * a2 ≤ b1 * a2 := mul_le_mul_of_nonneg_right (α := Rat) (Rat.le_of_lt h1) (Rat.le_of_lt ha2)
    refine Rat.lt_iff_le_and_ne.mpr ⟨hle, fun heq => ?_⟩
    have hinv := OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt ha2, Rat.ne_of_lt ha2⟩
    have hc : (a1 * a2) * a2⁻¹ = (b1 * a2) * a2⁻¹ := congrArg (· * a2⁻¹) heq
    have ha2_ne : a2 ≠ 0 := (Rat.ne_of_lt ha2).symm
    rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel a2 ha2_ne, Rat.mul_one, Rat.mul_one] at hc
    exact Rat.ne_of_lt h1 hc
  have s2 : b1 * a2 ≤ b1 * b2 := mul_le_mul_of_nonneg_left (α := Rat) h2 (Rat.le_of_lt hb1)
  have hle : a1 * a2 ≤ b1 * b2 := Rat.le_trans (Rat.le_of_lt s1) s2
  exact Rat.lt_iff_le_and_ne.mpr ⟨hle, fun heq => by
    rw [heq] at s1
    exact Rat.ne_of_lt s1 (Rat.le_antisymm (Rat.le_of_lt s1) s2)⟩

private theorem not_routeBetter_unpack {nM : Nat} {a b : ConvRoute nM}
    (h : routeBetter a b = false) :
    a.rateProd < b.rateProd ∨
    (a.rateProd = b.rateProd ∧ a.retentionProd < b.retentionProd) ∨
    (a.rateProd = b.rateProd ∧ a.retentionProd = b.retentionProd ∧ b.hops < a.hops) ∨
    (a.rateProd = b.rateProd ∧ a.retentionProd = b.retentionProd ∧ a.hops = b.hops ∧
     lexLtNat (routeVertKey a) (routeVertKey b) = false) := by
  unfold routeBetter at h
  simp only [gt_iff_lt] at h
  by_cases hr1 : b.rateProd < a.rateProd
  · simp [hr1] at h
  · simp only [hr1, ↓reduceIte] at h
    by_cases hr2 : a.rateProd < b.rateProd
    · exact Or.inl hr2
    · simp only [hr2, ↓reduceIte] at h
      have hreq : a.rateProd = b.rateProd := rat_eq_of_not_lt hr2 hr1
      by_cases ht1 : b.retentionProd < a.retentionProd
      · simp [ht1] at h
      · simp only [ht1, ↓reduceIte] at h
        by_cases ht2 : a.retentionProd < b.retentionProd
        · exact Or.inr (Or.inl ⟨hreq, ht2⟩)
        · simp only [ht2, ↓reduceIte] at h
          have hteq : a.retentionProd = b.retentionProd := rat_eq_of_not_lt ht2 ht1
          by_cases hh1 : a.hops < b.hops
          · simp [hh1] at h
          · simp only [hh1, ↓reduceIte] at h
            by_cases hh2 : b.hops < a.hops
            · exact Or.inr (Or.inr (Or.inl ⟨hreq, hteq, hh2⟩))
            · simp only [hh2, ↓reduceIte] at h
              exact Or.inr (Or.inr (Or.inr ⟨hreq, hteq, by omega, h⟩))

private theorem not_routeBetter_composeRoute {nM : Nat} {p1 q1 p2 q2 : ConvRoute nM}
    (hp1 : WellFormedRoute p1) (hq1 : WellFormedRoute q1)
    (hp2 : WellFormedRoute p2) (hq2 : WellFormedRoute q2)
    (h1 : routeBetter p1 q1 = false) (h2 : routeBetter p2 q2 = false) :
    routeBetter (composeRoute p1 p2) (composeRoute q1 q2) = false := by
  have u1 := not_routeBetter_unpack h1
  have u2 := not_routeBetter_unpack h2
  have hr_le1 : p1.rateProd ≤ q1.rateProd := by
    rcases u1 with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Rat.le_of_lt h
    all_goals (rw [h]; exact Rat.le_refl)
  have hr_le2 : p2.rateProd ≤ q2.rateProd := by
    rcases u2 with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Rat.le_of_lt h
    all_goals (rw [h]; exact Rat.le_refl)
  unfold routeBetter composeRoute
  simp only [gt_iff_lt, routeVertKey, List.map_append]
  rcases u1 with hr1_lt | u1_r
  · have hlt := rat_mul_lt_of_lt_le_pos hr1_lt hr_le2 hp2.1 hq1.1
    simp [hlt, rat_lt_asymm hlt]
  · rcases u2 with hr2_lt | u2_r
    · have hlt : p1.rateProd * p2.rateProd < q1.rateProd * q2.rateProd := by
        rw [Rat.mul_comm p1.rateProd, Rat.mul_comm q1.rateProd]
        exact rat_mul_lt_of_lt_le_pos hr2_lt hr_le1 hp1.1 hq2.1
      simp [hlt, rat_lt_asymm hlt]
    · have hreq1 : p1.rateProd = q1.rateProd := by rcases u1_r with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hreq2 : p2.rateProd = q2.rateProd := by rcases u2_r with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      simp only [hreq1, hreq2, rat_lt_irrefl, ↓reduceIte]
      have ht_le1 : p1.retentionProd ≤ q1.retentionProd := by
        rcases u1_r with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
        · exact Rat.le_of_lt h
        all_goals (rw [h]; exact Rat.le_refl)
      have ht_le2 : p2.retentionProd ≤ q2.retentionProd := by
        rcases u2_r with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
        · exact Rat.le_of_lt h
        all_goals (rw [h]; exact Rat.le_refl)
      rcases u1_r with ⟨_, ht1_lt⟩ | u1_t
      · have hlt := rat_mul_lt_of_lt_le_pos ht1_lt ht_le2 hp2.2.1 hq1.2.1
        simp [hlt, rat_lt_asymm hlt]
      · rcases u2_r with ⟨_, ht2_lt⟩ | u2_t
        · have hlt : p1.retentionProd * p2.retentionProd < q1.retentionProd * q2.retentionProd := by
            rw [Rat.mul_comm p1.retentionProd, Rat.mul_comm q1.retentionProd]
            exact rat_mul_lt_of_lt_le_pos ht2_lt ht_le1 hp1.2.1 hq2.2.1
          simp [hlt, rat_lt_asymm hlt]
        · have hteq1 : p1.retentionProd = q1.retentionProd := by rcases u1_t with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
          have hteq2 : p2.retentionProd = q2.retentionProd := by rcases u2_t with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
          simp only [hteq1, hteq2, rat_lt_irrefl, ↓reduceIte]
          rcases u1_t with ⟨_, _, hh1_lt⟩ | ⟨_, _, hh1_eq, hlex1⟩
          · have hge2 : q2.hops ≤ p2.hops := by
              rcases u2_t with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> omega
            have hlt : q1.hops + q2.hops < p1.hops + p2.hops := by omega
            have hnlt : ¬ (p1.hops + p2.hops < q1.hops + q2.hops) := by omega
            simp [hlt, hnlt]
          · rcases u2_t with ⟨_, _, hh2_lt⟩ | ⟨_, _, hh2_eq, hlex2⟩
            · have hlt : q1.hops + q2.hops < p1.hops + p2.hops := by omega
              have hnlt : ¬ (p1.hops + p2.hops < q1.hops + q2.hops) := by omega
              simp [hlt, hnlt]
            · simp only [hh1_eq, hh2_eq, Nat.lt_irrefl, ↓reduceIte]
              have hlen1 : (p1.edges.map (fun e => e.v.val)).length = (q1.edges.map (fun e => e.v.val)).length := by
                simp [List.length_map, hp1.2.2, hq1.2.2, hh1_eq]
              exact lexLtNat_append_not_true hlen1 hlex1 hlex2

/-- Strict intermediate vertices of a walk (excluding endpoints `s` and `t`). -/
def walkInterVerts {n : Nat} {edges : List (ConvEdge n Rat)} {s t : Fin n} :
    Walk edges s t → List (Fin n)
  | .nil _ => []
  | .cons _ _ _ _ (.nil _) => []
  | .cons (m := m) _ _ _ _ (.cons e2 he2 hu2 hv2 r2) =>
      m :: walkInterVerts (.cons e2 he2 hu2 hv2 r2)

def walkInterIn {n : Nat} {edges : List (ConvEdge n Rat)} (allowed : List (Fin n)) {s t : Fin n}
    (w : Walk edges s t) : Prop :=
  ∀ m ∈ walkInterVerts w, m ∈ allowed

private theorem routeOfWalk_single {n : Nat} {edges : List (ConvEdge n Rat)} {i j : Fin n}
    (e : ConvEdge n Rat) (he : e ∈ edges) (hu : e.u = i) (hv : e.v = j) :
    routeOfWalk (Walk.cons e he hu hv (.nil j)) =
    { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] } := by
  simp only [routeOfWalk, walkRateProd, walkRetentionProd, walkLen, walkEdges, mul_one]
  rfl

private theorem apsp_idx_lt {nM : Nat} (i j : Fin nM) : i.val * nM + j.val < nM * nM := by
  calc i.val * nM + j.val
      < i.val * nM + nM := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * nM := (Nat.succ_mul i.val nM).symm
    _ ≤ nM * nM := Nat.mul_le_mul_right nM (Nat.succ_le_of_lt i.isLt)

private theorem apsp_ofFn_join {nM : Nat} {β : Type} (f : Nat → Nat → Option β) (i j : Fin nM) :
    (Array.ofFn (n := nM * nM) (fun p => f (p.val / nM) (p.val % nM)))[i.val * nM + j.val]?.join =
    f i.val j.val := by
  have hlt := apsp_idx_lt i j
  have hn : 0 < nM := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hdiv : (i.val * nM + j.val) / nM = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i.val * nM + j.val) % nM = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hlt), Array.getElem_ofFn]
  simp only [Option.join, Option.bind_some, id_eq, hdiv, hmod]

private theorem routeBetter_congr_left {nM : Nat} {a b : ConvRoute nM} (c : ConvRoute nM)
    (hr : a.rateProd = b.rateProd) (ht : a.retentionProd = b.retentionProd)
    (hh : a.hops = b.hops) (hk : routeVertKey a = routeVertKey b) :
    routeBetter a c = routeBetter b c := by
  unfold routeBetter
  rw [hr, ht, hh, hk]

private theorem routeBetter_false_trans {nM : Nat} {a b c : ConvRoute nM}
    (ha : a.edges.length = a.hops) (hb : b.edges.length = b.hops)
    (hab : routeBetter a b = false) (hbc : routeBetter b c = false) :
    routeBetter a c = false := by
  cases hba : routeBetter b a
  · rcases not_routeBetter_unpack hab with hr | ⟨hreq, ht⟩ | ⟨hreq, hteq, hh⟩ | ⟨hreq, hteq, hheq, hlex1⟩
    · rcases not_routeBetter_unpack hba with hr2 | ⟨hr2, _⟩ | ⟨hr2, _⟩ | ⟨hr2, _⟩
      · exact False.elim (rat_lt_asymm hr hr2)
      all_goals (rw [hr2] at hr; exact False.elim (rat_lt_irrefl _ hr))
    · rcases not_routeBetter_unpack hba with hr2 | ⟨_, ht2⟩ | ⟨_, ht2, _⟩ | ⟨_, ht2, _⟩
      · rw [hreq] at hr2; exact False.elim (rat_lt_irrefl _ hr2)
      · exact False.elim (rat_lt_asymm ht ht2)
      all_goals (rw [ht2] at ht; exact False.elim (rat_lt_irrefl _ ht))
    · rcases not_routeBetter_unpack hba with hr2 | ⟨_, ht2⟩ | ⟨_, _, hh2⟩ | ⟨_, _, hh2, _⟩
      · rw [hreq] at hr2; exact False.elim (rat_lt_irrefl _ hr2)
      · rw [hteq] at ht2; exact False.elim (rat_lt_irrefl _ ht2)
      · omega
      · omega
    · rcases not_routeBetter_unpack hba with hr2 | ⟨_, ht2⟩ | ⟨_, _, hh2⟩ | ⟨_, _, _, hlex2⟩
      · rw [hreq] at hr2; exact False.elim (rat_lt_irrefl _ hr2)
      · rw [hteq] at ht2; exact False.elim (rat_lt_irrefl _ ht2)
      · omega
      · have hlen : (routeVertKey a).length = (routeVertKey b).length := by
          simp [routeVertKey, List.length_map, ha, hb, hheq]
        have hkeq : routeVertKey a = routeVertKey b := lexLtNat_eq_of_both_false hlen hlex1 hlex2
        rw [routeBetter_congr_left c hreq hteq hheq hkeq]
        exact hbc
  · cases hac : routeBetter a c
    · rfl
    · have hbad := routeBetter_trans hba hac
      rw [hbc] at hbad; cases hbad

private theorem walkAppend_assoc {n : Nat} {edges : List (ConvEdge n Rat)} {a b c d : Fin n}
    (p : Walk edges a b) (q : Walk edges b c) (r : Walk edges c d) :
    walkAppend (walkAppend p q) r = walkAppend p (walkAppend q r) := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ _ ih => simp [walkAppend, ih]

private def splitFirstInter {n : Nat} {edges : List (ConvEdge n Rat)} {s t : Fin n}
    (w : Walk edges s t) (k : Fin n) (hk : k ∈ walkInterVerts w) :
    Σ' (w1 : Walk edges s k) (w2 : Walk edges k t),
      1 ≤ walkLen w1 ∧ 1 ≤ walkLen w2 ∧
      k ∉ walkInterVerts w1 ∧
      (∀ m ∈ walkInterVerts w1, m ∈ walkInterVerts w) ∧
      (∀ m ∈ walkInterVerts w2, m ∈ walkInterVerts w) ∧
      walkAppend w1 w2 = w :=
  match w with
  | .nil _ => False.elim (by simp [walkInterVerts] at hk)
  | .cons _ _ _ _ (.nil _) => False.elim (by simp [walkInterVerts] at hk)
  | .cons (m := m) e he hu hv (.cons e2 he2 hu2 hv2 r2) =>
    if hmk : m = k then
      hmk ▸ (⟨.cons e he hu hv (.nil m), .cons e2 he2 hu2 hv2 r2,
             by simp [walkLen], by simp [walkLen],
             fun h => by simp [walkInterVerts] at h,
             fun _ hx => by simp [walkInterVerts] at hx,
             fun _ hx => List.Mem.tail _ hx,
             rfl⟩ :
        Σ' (w1 : Walk edges s m) (w2 : Walk edges m t),
          1 ≤ walkLen w1 ∧ 1 ≤ walkLen w2 ∧
          m ∉ walkInterVerts w1 ∧
          (∀ m' ∈ walkInterVerts w1, m' ∈ walkInterVerts (.cons e he hu hv (.cons e2 he2 hu2 hv2 r2))) ∧
          (∀ m' ∈ walkInterVerts w2, m' ∈ walkInterVerts (.cons e he hu hv (.cons e2 he2 hu2 hv2 r2))) ∧
          walkAppend w1 w2 = .cons e he hu hv (.cons e2 he2 hu2 hv2 r2))
    else
      have hmem_rest : k ∈ walkInterVerts (.cons e2 he2 hu2 hv2 r2) := by
        simp only [walkInterVerts, List.mem_cons] at hk
        exact hk.resolve_left (fun h => hmk h.symm)
      match splitFirstInter (.cons e2 he2 hu2 hv2 r2) k hmem_rest with
      | ⟨w1, w2, hl1, hl2, hnot1, hsub1, hsub2, happ⟩ =>
        ⟨.cons e he hu hv w1, w2,
         by simp [walkLen], hl2,
         by
           intro hmem
           cases hw1 : w1 with
           | nil _ => rw [hw1] at hl1; simp [walkLen] at hl1
           | cons _ _ _ _ _ =>
             rw [hw1] at hmem
             simp only [walkInterVerts, List.mem_cons] at hmem
             cases hmem with
             | inl h1 => exact hmk h1.symm
             | inr h2 => exact hnot1 (by rw [hw1]; exact h2),
         by
           intro x hx
           cases hw1 : w1 with
           | nil _ => rw [hw1] at hx; simp [walkInterVerts] at hx
           | cons _ _ _ _ _ =>
             rw [hw1] at hx
             simp only [walkInterVerts] at hx ⊢
             rw [List.mem_cons] at hx ⊢
             cases hx with
             | inl h1 => exact Or.inl h1
             | inr h2 => exact Or.inr (hsub1 x (by rw [hw1]; exact h2)),
         fun x hx => List.Mem.tail _ (hsub2 x hx),
         by simp [walkAppend, happ]⟩

private def eraseStartCycles : ∀ (fuel : Nat) {n : Nat} {edges : List (ConvEdge n Rat)} {k t : Fin n}
    (w : Walk edges k t), walkLen w ≤ fuel → 1 ≤ walkLen w →
    Σ' (cyc : Walk edges k k) (tail : Walk edges k t),
      1 ≤ walkLen tail ∧
      k ∉ walkInterVerts tail ∧
      (∀ m ∈ walkInterVerts tail, m ∈ walkInterVerts w) ∧
      walkAppend cyc tail = w
  | 0, _, _, _, _, _, hle, h1 => False.elim (by omega)
  | fuel + 1, _, _, k, _, w, hle, h1 =>
    if hk : k ∈ walkInterVerts w then
      match splitFirstInter w k hk with
      | ⟨c1, w2, hlc1, hlw2, _, _, hsub2, happ⟩ =>
        have hlen_eq : walkLen c1 + walkLen w2 = walkLen w := by rw [← happ, walkLen_append]
        have hlt_fuel : walkLen w2 ≤ fuel := by omega
        match eraseStartCycles fuel w2 hlt_fuel hlw2 with
        | ⟨c2, tail, hltail, hnot, hsub_t, happ2⟩ =>
          ⟨walkAppend c1 c2, tail, hltail, hnot,
           fun m hm => hsub2 m (hsub_t m hm),
           by rw [walkAppend_assoc, happ2, happ]⟩
    else
      ⟨.nil k, w, h1, hk, fun _ hm => hm, rfl⟩

/-- Cycle Erasure Strict Improvement Lemma: under `validateConversions edges = true`,
    splicing out a non-empty cycle `cyc : Walk edges k k` (`1 ≤ walkLen cyc`) strictly improves
    the route (`routeBetter (routeOfWalk (walkAppend w1 tail)) (routeOfWalk w) = true`)! -/
private theorem cycle_erasure_not_worse {n : Nat} {edges : List (ConvEdge n Rat)}
    (hv : validateConversions edges = true)
    {s k t : Fin n} (w : Walk edges s t) (w1 : Walk edges s k) (cyc : Walk edges k k) (tail : Walk edges k t)
    (happ : walkAppend w1 (walkAppend cyc tail) = w)
    (hcyc_pos : 1 ≤ walkLen cyc) :
    routeBetter (routeOfWalk (walkAppend w1 tail)) (routeOfWalk w) = true := by
  have hs := validateConversions_sound edges hv
  have hnoarb : walkGain cyc ≤ 1 :=
    theorem2_necessity hs.1 ⟨bf edges n, hs.2.1, hs.2.2⟩ cyc
  have hcyc_rate_le1 : walkRateProd cyc ≤ 1 := theorem2_apsp_no_gain_cycle hs.1 cyc hnoarb
  have hcyc_ret_le1 : walkRetentionProd cyc ≤ 1 := (theorem2_rate_le_retention_le_one hs.1 cyc).2.2
  have hw1_wf := routeOfWalk_wf hs.1 w1
  have htail_wf := routeOfWalk_wf hs.1 tail
  have hrate : walkRateProd w1 * (walkRateProd cyc * walkRateProd tail) = walkRateProd w := by
    rw [← happ, walkRateProd_append, walkRateProd_append]
  have hret : walkRetentionProd w1 * (walkRetentionProd cyc * walkRetentionProd tail) = walkRetentionProd w := by
    rw [← happ, walkRetentionProd_append, walkRetentionProd_append]
  have hlen : walkLen w1 + (walkLen cyc + walkLen tail) = walkLen w := by
    rw [← happ, walkLen_append, walkLen_append]
  have hnew_rate : walkRateProd (walkAppend w1 tail) = walkRateProd w1 * walkRateProd tail := walkRateProd_append w1 tail
  have hnew_ret : walkRetentionProd (walkAppend w1 tail) = walkRetentionProd w1 * walkRetentionProd tail := walkRetentionProd_append w1 tail
  have hnew_len : walkLen (walkAppend w1 tail) = walkLen w1 + walkLen tail := walkLen_append w1 tail
  have hr_ge : walkRateProd w ≤ walkRateProd (walkAppend w1 tail) := by
    rw [← hrate, hnew_rate]
    have h1 : walkRateProd cyc * walkRateProd tail ≤ 1 * walkRateProd tail :=
      mul_le_mul_of_nonneg_right (α := Rat) hcyc_rate_le1 (Rat.le_of_lt htail_wf.1)
    rw [Rat.one_mul] at h1
    exact mul_le_mul_of_nonneg_left (α := Rat) h1 (Rat.le_of_lt hw1_wf.1)
  have ht_ge : walkRetentionProd w ≤ walkRetentionProd (walkAppend w1 tail) := by
    rw [← hret, hnew_ret]
    have h1 : walkRetentionProd cyc * walkRetentionProd tail ≤ 1 * walkRetentionProd tail :=
      mul_le_mul_of_nonneg_right (α := Rat) hcyc_ret_le1 (Rat.le_of_lt htail_wf.2.1)
    rw [Rat.one_mul] at h1
    exact mul_le_mul_of_nonneg_left (α := Rat) h1 (Rat.le_of_lt hw1_wf.2.1)
  have hlen_lt : walkLen (walkAppend w1 tail) < walkLen w := by omega
  unfold routeBetter routeOfWalk
  simp only [gt_iff_lt]
  by_cases hr_lt : walkRateProd w < walkRateProd (walkAppend w1 tail)
  · simp [hr_lt]
  · have hr_eq : walkRateProd (walkAppend w1 tail) = walkRateProd w :=
      Rat.le_antisymm (Rat.not_lt.mp hr_lt) hr_ge
    simp only [hr_eq, rat_lt_irrefl, ↓reduceIte]
    by_cases ht_lt : walkRetentionProd w < walkRetentionProd (walkAppend w1 tail)
    · simp [ht_lt]
    · have ht_eq : walkRetentionProd (walkAppend w1 tail) = walkRetentionProd w :=
        Rat.le_antisymm (Rat.not_lt.mp ht_lt) ht_ge
      simp only [ht_eq, rat_lt_irrefl, ↓reduceIte, hlen_lt]

/-- Theorem: `compileApsp` Walk Soundness (every returned route is realized by a valid `Walk edges u v`!). -/
theorem compileApsp_sound {nM : Nat} (edges : List (ConvEdge nM Rat))
    (u v : Fin nM) (rt : ConvRoute nM) (hrt : compileApsp edges u v = some rt) :
    IsRouteWalk edges u v rt := by
  unfold compileApsp at hrt
  dsimp only at hrt
  let idx (i j : Nat) : Nat := i * nM + j
  let arrSound (arr : Array (Option (ConvRoute nM))) : Prop :=
    ∀ (i j : Fin nM) (r : ConvRoute nM), arr[idx i.val j.val]?.join = some r → IsRouteWalk edges i j r
  have hinit : arrSound (Array.ofFn (n := nM * nM) (fun p =>
      let i := p.val / nM
      let j := p.val % nM
      let base : Option (ConvRoute nM) :=
        if i = j then some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } else none
      edges.foldl (fun acc e =>
        if e.u.val = i ∧ e.v.val = j then
          let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
          if optRouteBetter cand acc then some cand else acc
        else acc) base)) := by
    intro i j r hr
    dsimp only [idx] at hr
    rw [apsp_ofFn_join (fun ii jj =>
      edges.foldl (fun acc e =>
        if e.u.val = ii ∧ e.v.val = jj then
          let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
          if optRouteBetter cand acc then some cand else acc
        else acc) (if ii = jj then some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } else none)) i j] at hr
    have hfold : ∀ (es : List (ConvEdge nM Rat)) (acc : Option (ConvRoute nM)),
        (∀ e ∈ es, e ∈ edges) →
        (∀ x, acc = some x → IsRouteWalk edges i j x) →
        ∀ x, es.foldl (fun a e =>
          if e.u.val = i.val ∧ e.v.val = j.val then
            let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
            if optRouteBetter cand a then some cand else a
          else a) acc = some x → IsRouteWalk edges i j x := by
      intro es; induction es with
      | nil => intro acc _ hacc x hx; exact hacc x hx
      | cons e es ih =>
        intro acc hes hacc x hx; simp only [List.foldl_cons] at hx
        apply ih _ (fun y hy => hes y (List.Mem.tail _ hy)) _ x hx
        intro y hy; split at hy
        · rename_i huv; split at hy
          · cases hy
            exact ⟨.cons e (hes e (List.Mem.head _)) (Fin.ext huv.1) (Fin.ext huv.2) (.nil j),
                   routeOfWalk_single e _ _ _⟩
          · exact hacc y hy
        · exact hacc y hy
    apply hfold edges _ (fun _ h => h) _ r hr
    intro x hx; split at hx
    · rename_i hij; cases hx; have heq : i = j := Fin.ext hij; subst heq
      exact ⟨.nil i, by simp [routeOfWalk, walkRateProd, walkRetentionProd, walkLen, walkEdges]; rfl⟩
    · cases hx
  have hstep : ∀ (ks : List (Fin nM)) (dist : Array (Option (ConvRoute nM))),
      arrSound dist →
      arrSound (ks.foldl (fun d k =>
        Array.ofFn (n := nM * nM) (fun p =>
          let i := p.val / nM
          let j := p.val % nM
          let cur := d[idx i j]?.join
          match d[idx i k.val]?.join, d[idx k.val j]?.join with
          | some pik, some pkj =>
            let cand := composeRoute pik pkj
            if optRouteBetter cand cur then some cand else cur
          | _, _ => cur)) dist) := by
    intro ks; induction ks with
    | nil => intro dist hd; exact hd
    | cons k ks ih =>
      intro dist hd; simp only [List.foldl_cons]; apply ih
      intro i j r hr
      dsimp only [idx] at hr
      rw [apsp_ofFn_join (fun ii jj =>
        match dist[idx ii k.val]?.join, dist[idx k.val jj]?.join with
        | some pik, some pkj =>
          let cand := composeRoute pik pkj
          if optRouteBetter cand (dist[idx ii jj]?.join) then some cand else dist[idx ii jj]?.join
        | _, _ => dist[idx ii jj]?.join) i j] at hr
      cases h1 : dist[idx i.val k.val]?.join with
      | none => rw [h1] at hr; exact hd i j r hr
      | some pik =>
        rw [h1] at hr
        cases h2 : dist[idx k.val j.val]?.join with
        | none => rw [h2] at hr; exact hd i j r hr
        | some pkj =>
          rw [h2] at hr; dsimp only at hr; split at hr
          · cases hr
            rcases hd i k pik h1 with ⟨w1, rfl⟩
            rcases hd k j pkj h2 with ⟨w2, rfl⟩
            exact ⟨walkAppend w1 w2, routeOfWalk_append w1 w2⟩
          · exact hd i j r hr
  exact hstep (List.finRange nM) _ hinit u v rt hrt

/-- Once a Lexicon passes the global no-arbitrage check, Core precomputes a canonical optimal
conversion route between every reachable ordered pair of measures $(u, v)$ by maximizing the
4-tuple lexicographic objective over all directed walks:

1. **Maximum cumulative conversion rate** $\prod_e \text{rate}(e)$ (primary);
2. **Minimum total dissipation loss** — equivalently, maximum cumulative retention $\prod_e (1 - \text{loss}(e))$;
3. **Minimum hop count** $|w|$;
4. **Lexicographically smallest measure-ID vertex sequence** (guaranteeing import-order-independent
   determinism when metrics tie).

Self-routes $(m, m)$ are always the zero-hop identity (`rateProd = 1`, `retentionProd = 1`, `hops = 0`). -/
@[ogmr_spec coreLexicon 60 "Canonical 4-Tuple All-Pairs Conversion Routing"]
theorem compileApsp_complete_and_optimal {nM : Nat} (edges : List (ConvEdge nM Rat))
    (hv : validateConversions edges = true) (u v : Fin nM) :
    ((compileApsp edges u v).isSome = true ↔ Nonempty (Walk edges u v)) ∧
    (∀ (w : Walk edges u v), ∃ rt, compileApsp edges u v = some rt ∧
      routeBetter (routeOfWalk w) rt = false) := by
  have hE := (validateConversions_sound edges hv).1
  let idx (i j : Nat) : Nat := i * nM + j
  let fwInv (allowed : List (Fin nM)) (arr : Array (Option (ConvRoute nM))) : Prop :=
    (∀ (i j : Fin nM) (r : ConvRoute nM), arr[idx i.val j.val]?.join = some r → IsRouteWalk edges i j r) ∧
    (∀ (i j : Fin nM) (w : Walk edges i j), walkInterIn allowed w →
      ∃ rt, arr[idx i.val j.val]?.join = some rt ∧ routeBetter (routeOfWalk w) rt = false)
  let initArr : Array (Option (ConvRoute nM)) :=
    Array.ofFn (n := nM * nM) (fun p =>
      let i := p.val / nM
      let j := p.val % nM
      let base : Option (ConvRoute nM) :=
        if i = j then some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } else none
      edges.foldl (fun acc e =>
        if e.u.val = i ∧ e.v.val = j then
          let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
          if optRouteBetter cand acc then some cand else acc
        else acc) base)
  have hinit : fwInv [] initArr := by
    refine ⟨?_, ?_⟩
    · intro i j r hr
      dsimp only [initArr, idx] at hr
      rw [apsp_ofFn_join (fun ii jj =>
        edges.foldl (fun acc e =>
          if e.u.val = ii ∧ e.v.val = jj then
            let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
            if optRouteBetter cand acc then some cand else acc
          else acc) (if ii = jj then some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } else none)) i j] at hr
      have hfold : ∀ (es : List (ConvEdge nM Rat)) (acc : Option (ConvRoute nM)),
          (∀ e ∈ es, e ∈ edges) →
          (∀ x, acc = some x → IsRouteWalk edges i j x) →
          ∀ x, es.foldl (fun a e =>
            if e.u.val = i.val ∧ e.v.val = j.val then
              let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
              if optRouteBetter cand a then some cand else a
            else a) acc = some x → IsRouteWalk edges i j x := by
        intro es; induction es with
        | nil => intro acc _ hacc x hx; exact hacc x hx
        | cons e es ih =>
          intro acc hes hacc x hx; simp only [List.foldl_cons] at hx
          apply ih _ (fun y hy => hes y (List.Mem.tail _ hy)) _ x hx
          intro y hy; split at hy
          · rename_i huv; split at hy
            · cases hy
              exact ⟨.cons e (hes e (List.Mem.head _)) (Fin.ext huv.1) (Fin.ext huv.2) (.nil j),
                     routeOfWalk_single e _ _ _⟩
            · exact hacc y hy
          · exact hacc y hy
      apply hfold edges _ (fun _ h => h) _ r hr
      intro x hx; split at hx
      · rename_i hij; cases hx; have heq : i = j := Fin.ext hij; subst heq
        exact ⟨.nil i, by simp [routeOfWalk, walkRateProd, walkRetentionProd, walkLen, walkEdges]; rfl⟩
      · cases hx
    · intro i j w hw0
      dsimp only [initArr, idx]
      rw [apsp_ofFn_join (fun ii jj =>
        edges.foldl (fun acc e =>
          if e.u.val = ii ∧ e.v.val = jj then
            let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
            if optRouteBetter cand acc then some cand else acc
          else acc) (if ii = jj then some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } else none)) i j]
      have hmono : ∀ (es : List (ConvEdge nM Rat)) (acc : Option (ConvRoute nM)) (target : ConvRoute nM),
          (∃ r0, acc = some r0 ∧ routeBetter target r0 = false) →
          ∃ rf, es.foldl (fun a e =>
            if e.u.val = i.val ∧ e.v.val = j.val then
              let cand : ConvRoute nM := { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] }
              if optRouteBetter cand a then some cand else a
            else a) acc = some rf ∧ routeBetter target rf = false := by
        intro es; induction es with
        | nil => intro acc _ h; exact h
        | cons e es ih =>
          intro acc target ⟨r0, hr0, hnb⟩
          simp only [List.foldl_cons]; apply ih
          rw [hr0]
          split
          · dsimp only [optRouteBetter]
            by_cases hcb : routeBetter { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] } r0 = true
            · simp only [hcb, ↓reduceIte]
              exact ⟨_, rfl, routeBetter_false_step hnb hcb⟩
            · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
              exact ⟨r0, rfl, hnb⟩
          · exact ⟨r0, rfl, hnb⟩
      cases w with
      | nil _ =>
        simp only [↓reduceIte]
        apply hmono
        refine ⟨_, rfl, ?_⟩
        have : routeOfWalk (Walk.nil i (edges := edges)) = { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } := by
          simp [routeOfWalk, walkRateProd, walkRetentionProd, walkLen, walkEdges]; rfl
        rw [this]; exact routeBetter_irrefl _
      | cons e he hu hv rest =>
        cases rest with
        | nil _ =>
          have hmem_fold : ∀ (es : List (ConvEdge nM Rat)) (acc : Option (ConvRoute nM)),
              e ∈ es →
              ∃ rf, es.foldl (fun a e' =>
                if e'.u.val = i.val ∧ e'.v.val = j.val then
                  let cand : ConvRoute nM := { rateProd := e'.rate, retentionProd := 1 - e'.loss, hops := 1, edges := [e'] }
                  if optRouteBetter cand a then some cand else a
                else a) acc = some rf ∧
                routeBetter { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] } rf = false := by
            intro es; induction es with
            | nil => intro _ hm; cases hm
            | cons e' es ih =>
              intro acc hm; simp only [List.foldl_cons]
              cases hm with
              | head =>
                have huv : e.u.val = i.val ∧ e.v.val = j.val := ⟨congrArg Fin.val hu, congrArg Fin.val hv⟩
                simp only [huv.1, huv.2, and_self, ↓reduceIte]
                apply hmono
                cases acc with
                | none => exact ⟨_, rfl, routeBetter_irrefl _⟩
                | some a0 =>
                  dsimp only [optRouteBetter]
                  by_cases hca : routeBetter { rateProd := e.rate, retentionProd := 1 - e.loss, hops := 1, edges := [e] } a0 = true
                  · simp only [hca, ↓reduceIte]
                    exact ⟨_, rfl, routeBetter_irrefl _⟩
                  · simp only [hca, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨a0, rfl, Bool.eq_false_iff.mpr hca⟩
              | tail _ hrest => exact ih _ hrest
          rcases hmem_fold edges _ he with ⟨rf, hrf, hnb⟩
          refine ⟨rf, hrf, ?_⟩
          rw [routeOfWalk_single e he hu hv]; exact hnb
        | cons e2 he2 hu2 hv2 r2 =>
          have hbad := hw0 _ (List.Mem.head _)
          cases hbad
  let fwStep (dist : Array (Option (ConvRoute nM))) (k : Fin nM) : Array (Option (ConvRoute nM)) :=
    Array.ofFn (n := nM * nM) (fun p =>
      let i := p.val / nM
      let j := p.val % nM
      let cur := dist[idx i j]?.join
      match dist[idx i k.val]?.join, dist[idx k.val j]?.join with
      | some pik, some pkj =>
        let cand := composeRoute pik pkj
        if optRouteBetter cand cur then some cand else cur
      | _, _ => cur)
  have hstep_one : ∀ (k : Fin nM) (allowed : List (Fin nM)) (dist : Array (Option (ConvRoute nM))),
      fwInv allowed dist → fwInv (k :: allowed) (fwStep dist k) := by
    intro k allowed dist hinv
    refine ⟨?_, ?_⟩
    · intro i j r hr
      dsimp only [fwStep, idx] at hr
      rw [apsp_ofFn_join (fun ii jj =>
        match dist[ii * nM + k.val]?.join, dist[k.val * nM + jj]?.join with
        | some pik, some pkj =>
          let cand := composeRoute pik pkj
          if optRouteBetter cand (dist[ii * nM + jj]?.join) then some cand else dist[ii * nM + jj]?.join
        | _, _ => dist[ii * nM + jj]?.join) i j] at hr
      cases h1 : dist[i.val * nM + k.val]?.join with
      | none => rw [h1] at hr; exact hinv.1 i j r hr
      | some pik =>
        rw [h1] at hr
        cases h2 : dist[k.val * nM + j.val]?.join with
        | none => rw [h2] at hr; exact hinv.1 i j r hr
        | some pkj =>
          rw [h2] at hr; dsimp only at hr; split at hr
          · cases hr
            rcases hinv.1 i k pik h1 with ⟨w1, rfl⟩
            rcases hinv.1 k j pkj h2 with ⟨w2, rfl⟩
            exact ⟨walkAppend w1 w2, routeOfWalk_append w1 w2⟩
          · exact hinv.1 i j r hr
    · intro i j w hwk1
      dsimp only [fwStep, idx]
      rw [apsp_ofFn_join (fun ii jj =>
        match dist[ii * nM + k.val]?.join, dist[k.val * nM + jj]?.join with
        | some pik, some pkj =>
          let cand := composeRoute pik pkj
          if optRouteBetter cand (dist[ii * nM + jj]?.join) then some cand else dist[ii * nM + jj]?.join
        | _, _ => dist[ii * nM + jj]?.join) i j]
      by_cases hkin : k ∈ walkInterVerts w
      · rcases splitFirstInter w k hkin with ⟨w1, w2, _, hlw2, hnot1, hsub1, hsub2, happ⟩
        rcases eraseStartCycles (walkLen w2) w2 (Nat.le_refl _) hlw2 with
          ⟨cyc, tail, _, hnot_t, hsub_t, happ2⟩
        have hwk_w1 : walkInterIn allowed w1 := by
          intro m hm
          have h1 := hwk1 m (hsub1 m hm)
          simp only [List.mem_cons] at h1
          exact h1.resolve_left (fun he => hnot1 (he ▸ hm))
        have hwk_t : walkInterIn allowed tail := by
          intro m hm
          have h1 := hwk1 m (hsub2 m (hsub_t m hm))
          simp only [List.mem_cons] at h1
          exact h1.resolve_left (fun he => hnot_t (he ▸ hm))
        rcases hinv.2 i k w1 hwk_w1 with ⟨pik, hpik, hnb1⟩
        rcases hinv.2 k j tail hwk_t with ⟨pkj, hpkj, hnb2⟩
        rcases hinv.1 i k pik hpik with ⟨wp1, hwp1⟩
        rcases hinv.1 k j pkj hpkj with ⟨wp2, hwp2⟩
        have hwf_pik : WellFormedRoute pik := by rw [← hwp1]; exact routeOfWalk_wf hE wp1
        have hwf_pkj : WellFormedRoute pkj := by rw [← hwp2]; exact routeOfWalk_wf hE wp2
        have hwf_comp : (composeRoute pik pkj).edges.length = (composeRoute pik pkj).hops := by
          simp [composeRoute, hwf_pik.2.2, hwf_pkj.2.2]
        have hnb_comp : routeBetter (routeOfWalk (walkAppend w1 tail)) (composeRoute pik pkj) = false := by
          rw [routeOfWalk_append]
          exact not_routeBetter_composeRoute (routeOfWalk_wf hE w1) hwf_pik (routeOfWalk_wf hE tail) hwf_pkj hnb1 hnb2
        have hnb_w_comp : routeBetter (routeOfWalk w) (composeRoute pik pkj) = false := by
          cases cyc with
          | nil _ =>
            simp only [walkAppend] at happ2
            rw [← happ, ← happ2]
            exact hnb_comp
          | cons ec hec huc hvc crest =>
            have hcpos : 1 ≤ walkLen (Walk.cons ec hec huc hvc crest) := by simp [walkLen]
            have happ_tot : walkAppend w1 (walkAppend (Walk.cons ec hec huc hvc crest) tail) = w := by
              rw [happ2, happ]
            have himp := cycle_erasure_not_worse hv w w1 _ tail happ_tot hcpos
            exact routeBetter_false_trans (walkEdges_length w) (walkEdges_length (walkAppend w1 tail))
              (routeBetter_asymm himp) hnb_comp
        dsimp only [idx] at hpik hpkj
        rw [hpik, hpkj]
        cases hcur : dist[i.val * nM + j.val]?.join with
        | none =>
          dsimp only [optRouteBetter]
          exact ⟨_, rfl, hnb_w_comp⟩
        | some cur =>
          dsimp only [optRouteBetter]
          by_cases hcb : routeBetter (composeRoute pik pkj) cur = true
          · simp only [hcb, ↓reduceIte]
            exact ⟨_, rfl, hnb_w_comp⟩
          · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
            refine ⟨cur, rfl, ?_⟩
            exact routeBetter_false_trans (walkEdges_length w) hwf_comp hnb_w_comp (Bool.eq_false_iff.mpr hcb)
      · have hwk : walkInterIn allowed w := by
          intro m hm
          have h1 := hwk1 m hm
          simp only [List.mem_cons] at h1
          exact h1.resolve_left (fun he => hkin (he ▸ hm))
        rcases hinv.2 i j w hwk with ⟨r0, hr0, hnb⟩
        dsimp only [idx] at hr0
        rw [hr0]
        cases dist[i.val * nM + k.val]?.join with
        | none => exact ⟨r0, rfl, hnb⟩
        | some pik =>
          cases dist[k.val * nM + j.val]?.join with
          | none => exact ⟨r0, rfl, hnb⟩
          | some pkj =>
            dsimp only [optRouteBetter]
            by_cases hcb : routeBetter (composeRoute pik pkj) r0 = true
            · simp only [hcb, ↓reduceIte]
              exact ⟨_, rfl, routeBetter_false_step hnb hcb⟩
            · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
              exact ⟨r0, rfl, hnb⟩
  have hfold_ks : ∀ (ks allowed : List (Fin nM)) (dist : Array (Option (ConvRoute nM))),
      fwInv allowed dist → fwInv (ks.reverse ++ allowed) (ks.foldl fwStep dist) := by
    intro ks
    induction ks with
    | nil => intro allowed dist hd; simpa using hd
    | cons k ks ih =>
      intro allowed dist hd
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (k :: allowed) (fwStep dist k) (hstep_one k allowed dist hd)
  have hfinal := hfold_ks (List.finRange nM) [] initArr hinit
  have hopt : ∀ (w : Walk edges u v), ∃ rt, compileApsp edges u v = some rt ∧
      routeBetter (routeOfWalk w) rt = false := by
    intro w
    have hall : walkInterIn ((List.finRange nM).reverse ++ []) w := by
      intro m _
      simp only [List.append_nil, List.mem_reverse]
      exact List.mem_finRange m
    exact hfinal.2 u v w hall
  refine ⟨⟨?_, ?_⟩, hopt⟩
  · intro hsome
    cases hc : compileApsp edges u v with
    | none => rw [hc] at hsome; simp at hsome
    | some rt =>
      rcases compileApsp_sound edges u v rt hc with ⟨w, _⟩
      exact ⟨w⟩
  · rintro ⟨w⟩
    rcases hopt w with ⟨rt, hrt, _⟩
    rw [hrt]; rfl

/-- Self-Conversion Identity Theorem: under `validateConversions edges = true`,
    every measure `u` routes to itself in `0` hops with `rateProd = 1, retentionProd = 1, edges = []`! -/
theorem compileApsp_self_identity {nM : Nat} (edges : List (ConvEdge nM Rat))
    (hv : validateConversions edges = true) (u : Fin nM) :
    compileApsp edges u u = some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } := by
  have hs := validateConversions_sound edges hv
  have hE := hs.1
  rcases (compileApsp_complete_and_optimal edges hv u u).2 (.nil u) with ⟨rt, hrt, hnb⟩
  rcases compileApsp_sound edges u u rt hrt with ⟨w, rfl⟩
  have hnoarb : walkGain w ≤ 1 := theorem2_necessity hE ⟨bf edges nM, hs.2.1, hs.2.2⟩ w
  have hrate_le1 : walkRateProd w ≤ 1 := theorem2_apsp_no_gain_cycle hE w hnoarb
  have hret_le1 : walkRetentionProd w ≤ 1 := (theorem2_rate_le_retention_le_one hE w).2.2
  have hnil_eq : routeOfWalk (Walk.nil u (edges := edges)) =
      { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } := by
    simp [routeOfWalk, walkRateProd, walkRetentionProd, walkLen, walkEdges]; rfl
  rw [hnil_eq] at hnb
  cases w with
  | nil _ => rw [hnil_eq] at hrt; exact hrt
  | cons ec hec huc hvc crest =>
    rcases not_routeBetter_unpack hnb with hr_lt | ⟨_, ht_lt⟩ | ⟨_, _, hh_lt⟩ | ⟨_, _, hh_eq, _⟩
    · have : (1 : Rat) < 1 := rat_lt_of_lt_le_helper hr_lt hrate_le1
      exact False.elim (rat_lt_irrefl 1 this)
    · have : (1 : Rat) < 1 := rat_lt_of_lt_le_helper ht_lt hret_le1
      exact False.elim (rat_lt_irrefl 1 this)
    · dsimp only [routeOfWalk, walkLen] at hh_lt; omega
    · dsimp only [routeOfWalk, walkLen] at hh_eq; omega
where
  rat_lt_of_lt_le_helper {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
    have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) h2
    exact Rat.lt_iff_le_and_ne.mpr ⟨hle, fun heq => by
      subst heq
      exact Rat.ne_of_lt h1 (Rat.le_antisymm (Rat.le_of_lt h1) h2)⟩

/-! ## Multi-Source `LexiconBuilder` & Context-Unique `Import` Formalization (`ogmrLexiconBuilderImport`) -/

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

structure RawMeasureDef where
  id   : Nat
  name : String
  deriving DecidableEq, Repr

structure RawConceptDef where
  id      : Nat
  name    : String
  measure : Option Nat := none
  params  : List ParamRange := []
  deriving DecidableEq, Repr

structure RawConvDef where
  fromId : Nat
  toId   : Nat
  rate   : Rat
  loss   : Rat
  deriving DecidableEq, Repr

structure LexiconBuilderState where
  contextId : Nat
  measures  : List RawMeasureDef := []
  concepts  : List RawConceptDef := []
  converts  : List RawConvDef := []
  deriving DecidableEq, Repr

def hasMeasureNameCollision (dst src : List RawMeasureDef) : Bool :=
  src.any (fun sm => dst.any (fun dm => decide (dm.name = sm.name ∧ dm.id ≠ sm.id)))

def hasConceptNameCollision (dst src : List RawConceptDef) : Bool :=
  src.any (fun sc => dst.any (fun dc => decide (dc.name = sc.name ∧ dc.id ≠ sc.id)))

/-- Models `ogmrLexiconBuilderImport(builder, sourceLexicon)`:
    - Rejects cross-Context imports with `.invalidArgument`.
    - Enforces 2A separate Measure and Concept per-Lexicon namespaces:
      different IDs with the same name in the SAME namespace fail with `.alreadyExists` (atomic, builder unchanged!).
    - Deduplicates diamond imports of the SAME `MeasureId`, `ConceptId`, or identical `RawConvDef` idempotently. -/
def lexiconBuilderImport (dst src : LexiconBuilderState) : Except ApiStatus LexiconBuilderState :=
  if dst.contextId ≠ src.contextId then
    .error .invalidArgument
  else if hasMeasureNameCollision dst.measures src.measures || hasConceptNameCollision dst.concepts src.concepts then
    .error .alreadyExists
  else
    let measures' := src.measures.foldl (fun acc m =>
      if acc.any (fun x => decide (x.id = m.id)) then acc else acc ++ [m]) dst.measures
    let concepts' := src.concepts.foldl (fun acc c =>
      if acc.any (fun x => decide (x.id = c.id)) then acc else acc ++ [c]) dst.concepts
    let converts' := src.converts.foldl (fun acc e =>
      if acc.contains e then acc else acc ++ [e]) dst.converts
    .ok { dst with measures := measures', concepts := concepts', converts := converts' }

theorem lexiconBuilderImport_cross_context_err (dst src : LexiconBuilderState)
    (hctx : dst.contextId ≠ src.contextId) :
    lexiconBuilderImport dst src = .error .invalidArgument := by
  unfold lexiconBuilderImport
  simp [hctx]

theorem lexiconBuilderImport_collision_iff (dst src : LexiconBuilderState)
    (hctx : dst.contextId = src.contextId) :
    (lexiconBuilderImport dst src = .error .alreadyExists) ↔
    ((∃ sm ∈ src.measures, ∃ dm ∈ dst.measures, dm.name = sm.name ∧ dm.id ≠ sm.id) ∨
     (∃ sc ∈ src.concepts, ∃ dc ∈ dst.concepts, dc.name = sc.name ∧ dc.id ≠ sc.id)) := by
  unfold lexiconBuilderImport hasMeasureNameCollision hasConceptNameCollision
  simp only [hctx, ne_eq, not_true_eq_false, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h; split at h
    · assumption
    · cases h
  · intro h; split
    · rfl
    · rename_i hn; exact False.elim (hn h)

def WellFormedBuilder (b : LexiconBuilderState) : Prop :=
  (∀ m1 ∈ b.measures, ∀ m2 ∈ b.measures, m1.name = m2.name → m1.id = m2.id) ∧
  (∀ c1 ∈ b.concepts, ∀ c2 ∈ b.concepts, c1.name = c2.name → c1.id = c2.id)

private theorem foldl_dedup_by_id_noop {α : Type} (idOf : α → Nat) (xs : List α) :
    ∀ (sub : List α), (∀ s ∈ sub, ∃ y ∈ xs, idOf y = idOf s) →
      sub.foldl (fun acc x => if acc.any (fun y => decide (idOf y = idOf x)) then acc else acc ++ [x]) xs = xs := by
  intro sub
  induction sub with
  | nil => intro _; rfl
  | cons s ss ih =>
    intro hsub
    simp only [List.foldl_cons]
    rcases hsub s (List.Mem.head _) with ⟨y, hy, hid⟩
    have hany : xs.any (fun z => decide (idOf z = idOf s)) = true :=
      List.any_eq_true.mpr ⟨y, hy, decide_eq_true hid⟩
    rw [hany]
    simp only [↓reduceIte]
    exact ih (fun z hz => hsub z (List.Mem.tail _ hz))

private theorem foldl_dedup_eq_noop {α : Type} [DecidableEq α] (xs : List α) :
    ∀ (sub : List α), (∀ x ∈ sub, x ∈ xs) →
      sub.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) xs = xs := by
  intro sub
  induction sub with
  | nil => intro _; rfl
  | cons s ss ih =>
    intro hsub
    simp only [List.foldl_cons]
    have hcont : xs.contains s = true := List.contains_iff_mem.mpr (hsub s (List.Mem.head _))
    rw [hcont]
    simp only [↓reduceIte]
    exact ih (fun y hy => hsub y (List.Mem.tail _ hy))

/-- Self-Import Idempotency Theorem: importing a well-formed Lexicon into itself is a strict identity! -/
theorem lexiconBuilderImport_self_idempotent (b : LexiconBuilderState)
    (hwf : WellFormedBuilder b) :
    lexiconBuilderImport b b = .ok b := by
  unfold lexiconBuilderImport
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hmc : hasMeasureNameCollision b.measures b.measures = false := by
    cases h : hasMeasureNameCollision b.measures b.measures
    · rfl
    · unfold hasMeasureNameCollision at h
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨sm, hsm, dm, hdm, hname, hne⟩
      exact False.elim (hne (hwf.1 dm hdm sm hsm hname))
  have hcc : hasConceptNameCollision b.concepts b.concepts = false := by
    cases h : hasConceptNameCollision b.concepts b.concepts
    · rfl
    · unfold hasConceptNameCollision at h
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨sc, hsc, dc, hdc, hname, hne⟩
      exact False.elim (hne (hwf.2 dc hdc sc hsc hname))
  rw [hmc, hcc]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [foldl_dedup_by_id_noop (·.id) b.measures b.measures (fun m hm => ⟨m, hm, rfl⟩),
      foldl_dedup_by_id_noop (·.id) b.concepts b.concepts (fun c hc => ⟨c, hc, rfl⟩),
      foldl_dedup_eq_noop b.converts b.converts (fun _ h => h)]

/-- Cross-domain Lexicon composition works by importing existing Lexicons from the same Context
into a merged Lexicon builder and adding bridge conversions:

- **Diamond Idempotency**: importing the same Lexicon (and therefore the same Context-unique
  Measure/Concept IDs) through multiple diamond branches is an exact idempotent merge.
- **Namespace Conflict Rejection**: distinct Context IDs colliding on the same name within the
  Measure namespace or within the Concept namespace are rejected atomically (`ALREADY_EXISTS`),
  leaving the builder unmodified.
- **Exact Name Resolution**: because names are unique per namespace, exact UTF-8 symbol lookups
  (`ogmrLexiconFindMeasure` / `ogmrLexiconFindConcept`) uniquely resolve every registered symbol. -/
@[ogmr_spec coreLexicon 30 "Multi-Source Import and Symbol Resolution"]
theorem lexiconBuilderImport_diamond_idempotent (dst base merged : LexiconBuilderState)
    (h1 : lexiconBuilderImport dst base = .ok merged)
    (hwf : WellFormedBuilder merged)
    (hIdM : ∀ m1 ∈ merged.measures, ∀ m2 ∈ base.measures, m1.id = m2.id → m1.name = m2.name)
    (hIdC : ∀ c1 ∈ merged.concepts, ∀ c2 ∈ base.concepts, c1.id = c2.id → c1.name = c2.name) :
    lexiconBuilderImport merged base = .ok merged := by
  unfold lexiconBuilderImport at h1
  by_cases hctx : dst.contextId ≠ base.contextId
  · simp [hctx] at h1
  · have hctx_eq : dst.contextId = base.contextId := Classical.byContradiction hctx
    simp only [hctx_eq, ne_eq, not_true_eq_false, ↓reduceIte] at h1
    split at h1
    · cases h1
    · cases h1
      have hsubId : ∀ {α : Type} (idOf : α → Nat) (src acc : List α),
          ∀ s ∈ src, ∃ x ∈ src.foldl (fun a s0 => if a.any (fun y => decide (idOf y = idOf s0)) then a else a ++ [s0]) acc,
            idOf x = idOf s := by
        intro α idOf src
        induction src with
        | nil => intro _ _ hs; cases hs
        | cons s ss ih =>
          intro acc x hx; simp only [List.foldl_cons]
          have hpres : ∀ (l a : List α) (k : Nat),
              (∃ y ∈ a, idOf y = k) →
              ∃ y ∈ l.foldl (fun a0 s0 => if a0.any (fun z => decide (idOf z = idOf s0)) then a0 else a0 ++ [s0]) a,
                idOf y = k := by
            intro l; induction l with
            | nil => intro _ _ h; exact h
            | cons z zs ihz =>
              intro a k ⟨y, hy, hyk⟩; simp only [List.foldl_cons]; apply ihz
              split
              · exact ⟨y, hy, hyk⟩
              · exact ⟨y, List.mem_append_left _ hy, hyk⟩
          cases hx with
          | head =>
            split
            · rename_i hany
              simp only [List.any_eq_true, decide_eq_true_eq] at hany
              exact hpres ss acc (idOf s) hany
            · exact hpres ss (acc ++ [s]) (idOf s) ⟨s, List.mem_append_right _ (List.Mem.head _), rfl⟩
          | tail _ hrest => exact ih _ x hrest
      have hsubEq : ∀ (src acc : List RawConvDef),
          ∀ e ∈ src, e ∈ src.foldl (fun a e0 => if a.contains e0 then a else a ++ [e0]) acc := by
        intro src; induction src with
        | nil => intro _ _ he; cases he
        | cons s ss ih =>
          intro acc e he; simp only [List.foldl_cons]
          have hpres : ∀ (l a : List RawConvDef) (e1 : RawConvDef), e1 ∈ a →
              e1 ∈ l.foldl (fun a0 e0 => if a0.contains e0 then a0 else a0 ++ [e0]) a := by
            intro l; induction l with
            | nil => intro _ _ h; exact h
            | cons z zs ihz =>
              intro a e1 h; simp only [List.foldl_cons]; apply ihz
              split
              · exact h
              · exact List.mem_append_left _ h
          cases he with
          | head =>
            split
            · rename_i hc; exact hpres ss acc s (List.contains_iff_mem.mp hc)
            · exact hpres ss (acc ++ [s]) s (List.mem_append_right _ (List.Mem.head _))
          | tail _ hrest => exact ih _ e hrest
      let mm := base.measures.foldl (fun acc m => if acc.any (fun x => decide (x.id = m.id)) then acc else acc ++ [m]) dst.measures
      let mc := base.concepts.foldl (fun acc c => if acc.any (fun x => decide (x.id = c.id)) then acc else acc ++ [c]) dst.concepts
      let me := base.converts.foldl (fun acc e => if acc.contains e then acc else acc ++ [e]) dst.converts
      unfold lexiconBuilderImport
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hmc : hasMeasureNameCollision mm base.measures = false := by
        cases h : hasMeasureNameCollision mm base.measures
        · rfl
        · unfold hasMeasureNameCollision at h
          simp only [List.any_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨sm, hsm, dm, hdm, hname, hne⟩
          rcases hsubId (·.id) base.measures dst.measures sm hsm with ⟨xm, hxm, hxid⟩
          have hxname : xm.name = sm.name := hIdM xm hxm sm hsm hxid
          have hdx_id : dm.id = xm.id := hwf.1 dm hdm xm hxm (hname.trans hxname.symm)
          exact False.elim (hne (hdx_id.trans hxid))
      have hcc : hasConceptNameCollision mc base.concepts = false := by
        cases h : hasConceptNameCollision mc base.concepts
        · rfl
        · unfold hasConceptNameCollision at h
          simp only [List.any_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨sc, hsc, dc, hdc, hname, hne⟩
          rcases hsubId (·.id) base.concepts dst.concepts sc hsc with ⟨xc, hxc, hxid⟩
          have hxname : xc.name = sc.name := hIdC xc hxc sc hsc hxid
          have hdc_id : dc.id = xc.id := hwf.2 dc hdc xc hxc (hname.trans hxname.symm)
          exact False.elim (hne (hdc_id.trans hxid))
      rw [hmc, hcc]
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_dedup_by_id_noop (·.id) mm base.measures (hsubId (·.id) base.measures dst.measures),
          foldl_dedup_by_id_noop (·.id) mc base.concepts (hsubId (·.id) base.concepts dst.concepts),
          foldl_dedup_eq_noop me base.converts (hsubEq base.converts dst.converts)]

/-- Models `ogmrLexiconFindMeasure(lexicon, name, outMeasureId)`:
    - Rejects empty `name` with `.invalidArgument`.
    - Returns `.ok id` when found, `.error .notFound` when absent. -/
def lexiconFindMeasure (b : LexiconBuilderState) (name : String) : Except ApiStatus Nat :=
  if name.isEmpty then .error .invalidArgument
  else match b.measures.find? (fun m => decide (m.name = name)) with
    | some m => .ok m.id
    | none => .error .notFound

/-- Models `ogmrLexiconFindConcept(lexicon, name, outConceptId)`:
    - Rejects empty `name` with `.invalidArgument`.
    - Returns `.ok id` when found, `.error .notFound` when absent. -/
def lexiconFindConcept (b : LexiconBuilderState) (name : String) : Except ApiStatus Nat :=
  if name.isEmpty then .error .invalidArgument
  else match b.concepts.find? (fun c => decide (c.name = name)) with
    | some c => .ok c.id
    | none => .error .notFound

theorem lexiconFindMeasure_unique_spec (b : LexiconBuilderState) (hwf : WellFormedBuilder b)
    (m : RawMeasureDef) (hm : m ∈ b.measures) (hne : m.name ≠ "") :
    lexiconFindMeasure b m.name = .ok m.id := by
  unfold lexiconFindMeasure
  have hemp : m.name.isEmpty = false := by
    cases h : m.name.isEmpty
    · rfl
    · simp [String.isEmpty] at h; exact False.elim (hne h)
  rw [hemp]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hf : b.measures.find? (fun x => decide (x.name = m.name)) with
  | none =>
    have hnone := (List.find?_eq_none.mp hf) m hm
    simp at hnone
  | some found =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := of_decide_eq_true (List.find?_some (p := fun (x : RawMeasureDef) => decide (x.name = m.name)) hf)
    rw [hwf.1 found hmem m hm hpred]

theorem lexiconFindConcept_unique_spec (b : LexiconBuilderState) (hwf : WellFormedBuilder b)
    (c : RawConceptDef) (hc : c ∈ b.concepts) (hne : c.name ≠ "") :
    lexiconFindConcept b c.name = .ok c.id := by
  unfold lexiconFindConcept
  have hemp : c.name.isEmpty = false := by
    cases h : c.name.isEmpty
    · rfl
    · simp [String.isEmpty] at h; exact False.elim (hne h)
  rw [hemp]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hf : b.concepts.find? (fun x => decide (x.name = c.name)) with
  | none =>
    have hnone := (List.find?_eq_none.mp hf) c hc
    simp at hnone
  | some found =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := of_decide_eq_true (List.find?_some (p := fun (x : RawConceptDef) => decide (x.name = c.name)) hf)
    rw [hwf.2 found hmem c hc hpred]

end OGMR
