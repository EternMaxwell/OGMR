import OGMR.Theory.Field
import OGMR.Spec.Attr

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

/-- Over any linearly ordered field $\alpha$, let $(M, E_{\text{conv}})$ be a conversion
multigraph with $\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$ on every edge, and let
$V : M \to \alpha_{>0}$ be a no-arbitrage valuation satisfying
$V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$ on every edge $e = (u \to v) \in E_{\text{conv}}$.
For any directed walk $p = (e_1, \dots, e_k)$ from $s$ to $t$ and any input $\mu \ge 0$, letting
$\mu_0 = \mu$ and $\mu_j = \text{rate}_{e_j}\,\mu_{j-1}$ so that $\mu_{\text{out}} = \mu_k$ and
cumulative valued dissipation is
$\text{waste}_V(p, \mu) = \sum_{j=1}^k \text{loss}_{e_j}\,V(u_j)\,\mu_{j-1}$, we have:

$$\text{waste}_V(p, \mu) + V(t)\,\mu_{\text{out}} \le V(s)\,\mu.$$

Total Lyapunov value is non-increasing along every directed walk, with equality permitted. -/
@[ogmr_prop lexicon_no_arb 20 "Multi-Hop Lyapunov Monotonicity"]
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

/-- Over any linearly ordered field $\alpha$, let $(M, E_{\text{conv}})$ be a finite directed
conversion multigraph in which every edge $e = (u \to v) \in E_{\text{conv}}$ satisfies
$\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$. Then $(M, E_{\text{conv}})$ admits a positive
valuation $V : M \to \alpha_{>0}$ satisfying
$V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$ (equivalently,
$\text{loss}_e\,V(u) + \text{rate}_e\,V(v) \le V(u)$) on every edge
$e = (u \to v) \in E_{\text{conv}}$ if and only if every directed closed walk (in particular,
every directed cycle) $c$ obeys:

$$\prod_{e \in c} \frac{\text{rate}_e}{1 - \text{loss}_e} \le 1.$$

Since $1 - \text{loss}_e \in (0, 1]$ on every edge, this condition implies
$\prod_{e \in c} \text{rate}_e \le \prod_{e \in c} (1 - \text{loss}_e) \le 1$, so no cyclic
sequence of conversions can create net measure. Finite multiplicative Bellman-Ford relaxation
constructs a witness valuation in $|M|$ rounds whenever the cycle condition holds. -/
@[ogmr_unit theoryLexicon 20 lexicon_no_arb "No-Arbitrage and Lyapunov Conversion Laws"]
theorem theorem2_no_arbitrage_iff {n : Nat} (edges : List (ConvEdge n α))
    (hE : ∀ e ∈ edges, ValidEdge e) :
    (∃ val : Fin n → α, IsValidValuation edges val) ↔
    (∀ {s : Fin n} (c : Walk edges s s), walkGain c ≼ 𝟙) :=
  ⟨theorem2_necessity hE, theorem2_sufficiency edges hE⟩

end LexiconTheorems

/-! ## Executable Exact-Rational Lexicon & Lexicographic APSP Compiler -/

/-- Concept parameter domains are closed, non-empty intervals $[\text{lo}, \text{hi}] \subseteq [-\infty, +\infty]$
with an optional descriptive name (`name = ""` denotes an unnamed positional parameter),
allowing single-sided or double-sided unbounded endpoints (`none` denotes $-\infty$ on `lo` and $+\infty$
on `hi`). Whenever a graph node supplies finite parameter values, Core clamps each parameter into its
concept's validated `ParamRange` during graph compilation. -/
structure ParamRange where
  name : String := ""
  lo   : Option Rat := none
  hi   : Option Rat := none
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

/-- For any non-empty closed interval $I = [lo, hi] \subseteq [-\infty, +\infty]$ (with
$lo \le hi$ whenever both endpoints are finite) and any rational scalar $v \in \mathbb{Q}$, the
interval projection $\operatorname{proj}_I(v)$ lies in $I$. -/
@[ogmr_prop lexicon_vocab 20 "Closed Interval Projection Inclusion"]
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

/-- For any closed interval $I = [lo, hi] \subseteq [-\infty, +\infty]$ and any rational scalar
$v \in I$, the interval projection leaves $v$ unchanged: $\operatorname{proj}_I(v) = v$. -/
@[ogmr_prop lexicon_vocab 30 "In-Range Projection Identity"]
theorem ParamRange.clamp_eq_of_contains (r : ParamRange) (v : Rat) (hc : r.contains v) :
    r.clamp v = v := by
  unfold ParamRange.contains at hc
  unfold ParamRange.clamp
  cases hlo : r.lo with
  | none =>
    cases hhi : r.hi with
    | none => rfl
    | some b =>
      simp only [hlo, hhi] at hc
      have hnot : ¬ (v > b) := Rat.not_lt.mpr hc.2
      simp [hnot]
  | some a =>
    cases hhi : r.hi with
    | none =>
      simp only [hlo, hhi] at hc
      have hnot : ¬ (v < a) := Rat.not_lt.mpr hc.1
      simp [hnot]
    | some b =>
      simp only [hlo, hhi] at hc
      have hnot1 : ¬ (v < a) := Rat.not_lt.mpr hc.1
      have hnot2 : ¬ (v > b) := Rat.not_lt.mpr hc.2
      simp [hnot1, hnot2]

/-- For any non-empty closed interval $I = [lo, hi] \subseteq [-\infty, +\infty]$ (with
$lo \le hi$ whenever both endpoints are finite) and any rational scalar $v \in \mathbb{Q}$,
interval projection is idempotent:
$\operatorname{proj}_I(\operatorname{proj}_I(v)) = \operatorname{proj}_I(v)$. -/
@[ogmr_prop lexicon_vocab 40 "Closed Interval Projection Idempotence"]
theorem ParamRange.clamp_idempotent (r : ParamRange) (v : Rat) (hv : r.valid = true) :
    r.clamp (r.clamp v) = r.clamp v :=
  ParamRange.clamp_eq_of_contains r (r.clamp v) (ParamRange.clamp_contains r v hv)

/-- Non-empty pairwise-distinct names within a namespace. -/
def allNonEmptyDistinct : List String → Bool
  | [] => true
  | s :: ss => !s.isEmpty && !(ss.contains s) && allNonEmptyDistinct ss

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

/-- Checks that no two non-empty parameter names collide within a concept's parameter list
    (empty names `""` denote unnamed positional parameters and may repeat freely). -/
def uniqueNonEmptyParamNames (ps : List ParamRange) : Bool :=
  allNonEmptyDistinct (ps.filterMap (fun p => if p.name.isEmpty then none else some p.name))

theorem uniqueNonEmptyParamNames_sound (ps : List ParamRange)
    (h : uniqueNonEmptyParamNames ps = true) :
    (ps.filterMap (fun p => if p.name.isEmpty then none else some p.name)).Nodup :=
  (allNonEmptyDistinct_sound _ h).2

structure ConceptDef (nM : Nat) where
  name            : String
  allowedMeasures : List (Fin nM) := []
  params          : List ParamRange := []
  deriving DecidableEq, Repr

/-- Returns `true` iff measure `m` is permitted by concept `c`:
    empty `allowedMeasures` accepts any measure; non-empty restricts to the static whitelist. -/
def ConceptDef.acceptsMeasure {nM : Nat} (c : ConceptDef nM) (m : Fin nM) : Bool :=
  c.allowedMeasures.isEmpty || c.allowedMeasures.contains m

/-- Returns `some m` iff concept `c` binds a unique measure (`allowedMeasures = [m]`),
    enabling automatic measure inheritance on graph nodes; `none` for polymorphic (`[]`)
    or multi-measure whitelist (`≥ 2`) concepts. -/
def ConceptDef.uniqueMeasure {nM : Nat} (c : ConceptDef nM) : Option (Fin nM) :=
  match c with
  | { allowedMeasures := [m], .. } => some m
  | _ => none

/-- Concept structural validity: non-empty name, duplicate-free `allowedMeasures` whitelist,
    valid closed `ParamRange` intervals, and collision-free non-empty parameter names. -/
def ConceptDef.valid {nM : Nat} (c : ConceptDef nM) : Bool :=
  c.name != "" &&
  c.allowedMeasures.eraseDups.length == c.allowedMeasures.length &&
  c.params.all ParamRange.valid &&
  uniqueNonEmptyParamNames c.params

theorem ConceptDef.acceptsMeasure_iff {nM : Nat} (c : ConceptDef nM) (m : Fin nM) :
    c.acceptsMeasure m = true ↔ c.allowedMeasures = [] ∨ m ∈ c.allowedMeasures := by
  unfold ConceptDef.acceptsMeasure
  rw [Bool.or_eq_true, List.isEmpty_iff, List.contains_iff_mem]

theorem ConceptDef.acceptsMeasure_of_uniqueMeasure {nM : Nat} (c : ConceptDef nM) (m cm : Fin nM)
    (hu : c.uniqueMeasure = some cm) :
    c.acceptsMeasure m = true ↔ m = cm := by
  rcases c with ⟨name, ms, ps⟩
  cases ms with
  | nil => cases hu
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [ConceptDef.uniqueMeasure, Option.some.injEq] at hu
      subst hu
      simp [ConceptDef.acceptsMeasure]
    | cons _ _ => cases hu

private theorem eraseDupsBy_loop_length_le {β : Type} (r : β → β → Bool) :
    ∀ (as bs : List β), (List.eraseDupsBy.loop r as bs).length ≤ as.length + bs.length
  | [], bs => by simp [List.eraseDupsBy.loop]
  | a :: as, bs => by
    unfold List.eraseDupsBy.loop
    cases bs.any (r a) with
    | true =>
      have h := eraseDupsBy_loop_length_le r as bs
      simp only [List.length_cons]; omega
    | false =>
      have h := eraseDupsBy_loop_length_le r as (a :: bs)
      simp only [List.length_cons] at h ⊢; omega

private theorem eraseDupsBy_loop_nodup_of_len {β : Type} [DecidableEq β] :
    ∀ (as bs : List β),
      (List.eraseDupsBy.loop (fun x y : β => x == y) as bs).length = as.length + bs.length →
      as.Nodup ∧ ∀ a ∈ as, a ∉ bs
  | [], _, _ => ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | a :: as, bs, hlen => by
    unfold List.eraseDupsBy.loop at hlen
    cases hany : bs.any (fun b => a == b) with
    | true =>
      rw [hany] at hlen
      have hle := eraseDupsBy_loop_length_le (fun x y : β => x == y) as bs
      simp only [List.length_cons] at hlen
      omega
    | false =>
      rw [hany] at hlen
      have hnotb : a ∉ bs := by
        intro hmem
        have ht : bs.any (fun b => a == b) = true :=
          List.any_eq_true.mpr ⟨a, hmem, beq_self_eq_true a⟩
        rw [ht] at hany; cases hany
      have hlen' : (List.eraseDupsBy.loop (fun x y : β => x == y) as (a :: bs)).length =
          as.length + (a :: bs).length := by
        simp only [List.length_cons] at hlen ⊢; omega
      rcases eraseDupsBy_loop_nodup_of_len as (a :: bs) hlen' with ⟨hnd, hdisj⟩
      refine ⟨List.nodup_cons.mpr ⟨fun ham => hdisj a ham (List.Mem.head _), hnd⟩, ?_⟩
      intro x hx
      cases hx with
      | head => exact hnotb
      | tail _ hxm => exact fun hxb => hdisj x hxm (List.Mem.tail _ hxb)

private theorem nodup_of_eraseDups_length_eq {β : Type} [DecidableEq β] (l : List β)
    (hlen : l.eraseDups.length = l.length) : l.Nodup :=
  (eraseDupsBy_loop_nodup_of_len l [] (by simpa [List.eraseDups, List.eraseDupsBy] using hlen)).1

theorem ConceptDef.valid_sound {nM : Nat} (c : ConceptDef nM) (hv : c.valid = true) :
    c.name ≠ "" ∧
    c.allowedMeasures.Nodup ∧
    (∀ r ∈ c.params, r.valid = true) ∧
    (c.params.filterMap (fun p => if p.name.isEmpty then none else some p.name)).Nodup := by
  unfold ConceptDef.valid at hv
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨hne, hlen⟩, hparams⟩, hnames⟩
  exact ⟨hne, nodup_of_eraseDups_length_eq c.allowedMeasures hlen,
         fun r hr => List.all_eq_true.mp hparams r hr,
         uniqueNonEmptyParamNames_sound c.params hnames⟩

/-- A closed measure lexicon specifies three mathematical components:

- A finite set of measures $M = \{0, \dots, n_M - 1\}$ with pairwise-distinct non-empty
  identifiers.
- A finite directed conversion multigraph $(M, E_{\text{conv}})$, where each directed edge
  $e = (u \to v, \text{rate}_e, \text{loss}_e) \in E_{\text{conv}}$ carries a conversion rate
  $\text{rate}_e > 0$ and a fractional dissipation loss $\text{loss}_e \in [0, 1)$.
- A finite set of interaction concepts $C = \{0, \dots, n_C - 1\}$ with pairwise-distinct
  non-empty identifiers, where each concept $c \in C$ is associated with a permitted measure
  subset $M_c \subseteq M$ and an ordered tuple of positional parameters. Each parameter carries
  an optional identifier and a closed scalar interval $I = [lo, hi] \subseteq [-\infty, +\infty]$
  (with $lo \le hi$ whenever both endpoints are finite); unnamed positional parameters are
  permitted, and all non-empty parameter identifiers within a concept are pairwise distinct.

When a single conversion edge $e = (u \to v, \text{rate}_e, \text{loss}_e)$ processes a flux
$\mu \ge 0$ of measure $u$:
- $(1 - \text{loss}_e)\,\mu$ leaves $u$ as conversion outflow $\Phi_{\text{convOut}, u}$;
- $\text{loss}_e\,\mu$ leaves $u$ as open-system dissipation $\Phi_{\text{diss}, u}$;
- $\text{rate}_e\,\mu$ enters $v$ as conversion inflow $\Phi_{\text{convIn}, v}$. -/
@[ogmr_def theoryLexicon 10 lexicon_vocab "Measure Set, Conversion Multigraph, and Closed Scalar Intervals"]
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

/-- Shared Tier 0 decidable edge-parameter domain validator (`rate > 0`, `0 ≤ loss < 1`),
    reused identically by `validateConversions` and Tier 2 authoring builders. -/
def validConvEdgeParams (rate loss : Rat) : Bool :=
  decide (0 < rate) && decide (0 ≤ loss) && decide (loss < 1)

/-- For any directed conversion edge $e = (u \to v, \text{rate}_e, \text{loss}_e)$ with
rational parameters, edge-parameter admissibility is decidably equivalent to
$\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$. -/
@[ogmr_prop lexicon_vocab 50 "Conversion Edge Parameter Domain Decidability"]
theorem validConvEdgeParams_iff {nM : Nat} (e : ConvEdge nM Rat) :
    validConvEdgeParams e.rate e.loss = true ↔ ValidEdge e := by
  unfold validConvEdgeParams ValidEdge
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hr, hl0⟩, hl1⟩
    exact ⟨⟨Rat.le_of_lt hr, fun h => Rat.ne_of_lt hr h⟩, hl0,
           ⟨Rat.le_of_lt hl1, fun h => Rat.ne_of_lt hl1 h⟩⟩
  · rintro ⟨hr, hl0, hl1⟩
    exact ⟨⟨Rat.lt_iff_le_and_ne.mpr ⟨hr.1, hr.2⟩, hl0⟩,
           Rat.lt_iff_le_and_ne.mpr ⟨hl1.1, hl1.2⟩⟩

/-- Executable registration validator: checks edge domain (`r > 0, 0 ≤ l < 1`)
    and `O(nM · |E|)` memoized multiplicative Bellman-Ford stabilization (`bf (nM+1) == bf nM`)! -/
def validateConversions {nM : Nat} (edges : List (ConvEdge nM Rat)) : Bool :=
  let domainOk := edges.all (fun e => validConvEdgeParams e.rate e.loss)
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
  cases hdom : edges.all (fun e => validConvEdgeParams e.rate e.loss)
  · simp [hdom] at hv
  · simp only [hdom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    have hE : ∀ e ∈ edges, ValidEdge e := fun e he =>
      (validConvEdgeParams_iff e).mp (List.all_eq_true.mp hdom e he)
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

/-- Formal Completeness Bridge: whenever every edge satisfies `ValidEdge` and a valid valuation exists
    (equivalently, no arbitrage cycle exists), executable `validateConversions edges` returns `true`. -/
theorem validateConversions_complete {nM : Nat} (edges : List (ConvEdge nM Rat))
    (hE : ∀ e ∈ edges, ValidEdge e)
    (hval : ∃ val : Fin nM → Rat, IsValidValuation edges val) :
    validateConversions edges = true := by
  have hnoarb : ∀ {x : Fin nM} (c : Walk edges x x), walkGain c ≼ 𝟙 :=
    theorem2_necessity hE hval
  have hdom : edges.all (fun e => validConvEdgeParams e.rate e.loss) = true := by
    rw [List.all_eq_true]
    intro e he
    exact (validConvEdgeParams_iff e).mpr (hE e he)
  unfold validateConversions
  simp only [hdom, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [List.all_eq_true]
  intro m _
  simp only [decide_eq_true_eq]
  have eq0 : (bfMemoVec edges nM).1[m.val]'(by rw [(bfMemoVec edges nM).2]; exact m.isLt) = bf edges nM m :=
    bfFast_eq_bf edges nM m
  have eq1 : (bfStepVec edges (bfMemoVec edges nM)).1[m.val]'(by rw [(bfStepVec edges (bfMemoVec edges nM)).2]; exact m.isLt) = bf edges (nM + 1) m :=
    bfFast_eq_bf edges (nM + 1) m
  rw [eq0, eq1]
  exact (bf_stabilizes edges hE hnoarb m).symm

/-- Over exact rational edge parameters ($\alpha = \mathbb{Q}$), finite multiplicative
Bellman-Ford relaxation with edge-domain checking is sound and complete: it accepts a finite
conversion multigraph $(M, E_{\text{conv}})$ if and only if every edge $e \in E_{\text{conv}}$
satisfies $\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$ and there exists a positive
rational valuation $V : M \to \mathbb{Q}_{>0}$ satisfying
$V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$ on every edge
$e = (u \to v) \in E_{\text{conv}}$. -/
@[ogmr_prop lexicon_no_arb 10 "Bellman-Ford No-Arbitrage Decidability"]
theorem validateConversions_iff {nM : Nat} (edges : List (ConvEdge nM Rat)) :
    validateConversions edges = true ↔
      (∀ e ∈ edges, ValidEdge e) ∧ (∃ val : Fin nM → Rat, IsValidValuation edges val) :=
  ⟨fun hv => let hs := validateConversions_sound edges hv; ⟨hs.1, bf edges nM, hs.2.1, hs.2.2⟩,
   fun ⟨hE, hval⟩ => validateConversions_complete edges hE hval⟩

private def apspInitArr {nM : Nat} (edges : List (ConvEdge nM Rat)) : Array (Option (ConvRoute nM)) :=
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

private def apspFwStep {nM : Nat} (dist : Array (Option (ConvRoute nM))) (k : Fin nM) :
    Array (Option (ConvRoute nM)) :=
  Array.ofFn (n := nM * nM) (fun p =>
    let i := p.val / nM
    let j := p.val % nM
    let cur := dist[i * nM + j]?.join
    match dist[i * nM + k.val]?.join, dist[k.val * nM + j]?.join with
    | some pik, some pkj =>
      let cand := composeRoute pik pkj
      if optRouteBetter cand cur then some cand else cur
    | _, _ => cur)

/-- Executable exact-rational Floyd-Warshall APSP matrix (`O(n³)` materialized array). -/
def compileApspArr {nM : Nat} (edges : List (ConvEdge nM Rat)) : Array (Option (ConvRoute nM)) :=
  (List.finRange nM).foldl apspFwStep (apspInitArr edges)

/-- Executable exact-rational Floyd-Warshall APSP compiler (`O(1)` lookup on materialized matrix). -/
def compileApsp {nM : Nat} (edges : List (ConvEdge nM Rat)) : Fin nM → Fin nM → Option (ConvRoute nM) :=
  let finalArr := compileApspArr edges
  fun i j => finalArr[i.val * nM + j.val]?.join

/-- Validates Theorem 2 conversions, Concept definitions (duplicate-free `allowedMeasures`,
    valid `ParamRange` bounds `[lo, hi] ∩ ℝ ≠ ∅`, collision-free non-empty parameter names),
    and separate non-empty unique namespaces for Measures and Concepts. -/
def validateLexicon {nM nC : Nat} (lex : Lexicon nM nC) : Bool :=
  let mNames := (List.finRange nM).map lex.measureNames
  let cNames := (List.finRange nC).map (fun c => (lex.concepts c).name)
  allNonEmptyDistinct mNames &&
  allNonEmptyDistinct cNames &&
  validateConversions lex.converts &&
  (List.finRange nC).all (fun c => (lex.concepts c).valid)

/-- Sealed `CompiledLexicon`: private constructor guarantees EVERY instance carries a machine-checked
    proof `valid : validateLexicon lexicon = true` and materialized `O(1)` APSP routing table! -/
structure CompiledLexicon (nM nC : Nat) where
  private mk ::
  lexicon     : Lexicon nM nC
  routesArr   : Array (Option (ConvRoute nM))
  valid       : validateLexicon lexicon = true
  routesArr_eq : routesArr = compileApspArr lexicon.converts

@[inline] def CompiledLexicon.routes {nM nC : Nat} (clex : CompiledLexicon nM nC)
    (i j : Fin nM) : Option (ConvRoute nM) :=
  clex.routesArr[i.val * nM + j.val]?.join

theorem CompiledLexicon.routes_eq {nM nC : Nat} (clex : CompiledLexicon nM nC) :
    clex.routes = compileApsp clex.lexicon.converts := by
  funext i j
  simp only [CompiledLexicon.routes, compileApsp, clex.routesArr_eq]

def compileLexicon {nM nC : Nat} (lex : Lexicon nM nC) : Option (CompiledLexicon nM nC) :=
  if h : validateLexicon lex = true then
    some ⟨lex, compileApspArr lex.converts, h, rfl⟩
  else
    none

def compileLexiconChecked {nM nC : Nat} (lex : Lexicon nM nC)
    (h : validateLexicon lex = true := by decide +kernel) : CompiledLexicon nM nC :=
  ⟨lex, compileApspArr lex.converts, h, rfl⟩

/-! ## Formal Soundness of `validateLexicon` (Dual Namespaces + Concept Validity + Theorem 2) -/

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

/-- Every admissible measure lexicon satisfies all structural and algebraic well-formedness
conditions: measure identifiers in $M$ are non-empty and pairwise distinct; concept identifiers
in $C$ are non-empty and pairwise distinct; each concept carries duplicate-free permitted
measures and positional parameters with optional identifiers, where every parameter interval is
a non-empty closed interval ($lo \le hi$ whenever both endpoints are finite) and all non-empty
parameter identifiers within a concept are pairwise distinct; every conversion edge
$e \in E_{\text{conv}}$ satisfies $\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$; and the
conversion multigraph admits a positive rational valuation $V : M \to \mathbb{Q}_{>0}$
satisfying $V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$ on every edge
$e = (u \to v) \in E_{\text{conv}}$. -/
@[ogmr_prop lexicon_vocab 10 "Lexicon Well-Formedness Soundness"]
theorem validateLexicon_sound {nM nC : Nat} (lex : Lexicon nM nC)
    (hv : validateLexicon lex = true) :
    (∀ m : Fin nM, lex.measureNames m ≠ "") ∧
    Function.Injective lex.measureNames ∧
    (∀ c : Fin nC, (lex.concepts c).name ≠ "") ∧
    Function.Injective (fun c : Fin nC => (lex.concepts c).name) ∧
    (∀ c : Fin nC, (lex.concepts c).valid = true) ∧
    (∀ c : Fin nC, (lex.concepts c).allowedMeasures.Nodup) ∧
    (∀ c : Fin nC, ∀ r ∈ (lex.concepts c).params, r.valid = true) ∧
    (∀ c : Fin nC, ((lex.concepts c).params.filterMap (fun p => if p.name.isEmpty then none else some p.name)).Nodup) ∧
    (∀ e ∈ lex.converts, ValidEdge e) ∧
    IsValidValuation lex.converts (bf lex.converts nM) := by
  unfold validateLexicon at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨hmN, hcN⟩, hconv⟩, hconcepts⟩
  have hmS := allNonEmptyDistinct_sound _ hmN
  have hcS := allNonEmptyDistinct_sound _ hcN
  have hcs := validateConversions_sound lex.converts hconv
  have hcv : ∀ c : Fin nC, (lex.concepts c).valid = true := fun c =>
    List.all_eq_true.mp hconcepts c (List.mem_finRange c)
  refine ⟨?_, nodup_map_finRange_injective _ hmS.2, ?_, nodup_map_finRange_injective _ hcS.2,
          hcv, ?_, ?_, ?_, hcs.1, ⟨hcs.2.1, hcs.2.2⟩⟩
  · intro m
    exact hmS.1 (lex.measureNames m) (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
  · intro c
    exact hcS.1 (lex.concepts c).name (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
  · intro c
    exact (ConceptDef.valid_sound (lex.concepts c) (hcv c)).2.1
  · intro c r hr
    exact (ConceptDef.valid_sound (lex.concepts c) (hcv c)).2.2.1 r hr
  · intro c
    exact (ConceptDef.valid_sound (lex.concepts c) (hcv c)).2.2.2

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

private def ApspArrSound {nM : Nat} (edges : List (ConvEdge nM Rat))
    (arr : Array (Option (ConvRoute nM))) : Prop :=
  ∀ (i j : Fin nM) (r : ConvRoute nM), arr[i.val * nM + j.val]?.join = some r → IsRouteWalk edges i j r

private theorem apspInitArr_sound {nM : Nat} (edges : List (ConvEdge nM Rat)) :
    ApspArrSound edges (apspInitArr edges) := by
  intro i j r hr
  unfold apspInitArr at hr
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

private theorem apspFwStep_sound {nM : Nat} (edges : List (ConvEdge nM Rat))
    (dist : Array (Option (ConvRoute nM))) (hd : ApspArrSound edges dist) (k : Fin nM) :
    ApspArrSound edges (apspFwStep dist k) := by
  intro i j r hr
  unfold apspFwStep at hr
  rw [apsp_ofFn_join (fun ii jj =>
    match dist[ii * nM + k.val]?.join, dist[k.val * nM + jj]?.join with
    | some pik, some pkj =>
      let cand := composeRoute pik pkj
      if optRouteBetter cand (dist[ii * nM + jj]?.join) then some cand else dist[ii * nM + jj]?.join
    | _, _ => dist[ii * nM + jj]?.join) i j] at hr
  cases h1 : dist[i.val * nM + k.val]?.join with
  | none => rw [h1] at hr; exact hd i j r hr
  | some pik =>
    rw [h1] at hr
    cases h2 : dist[k.val * nM + j.val]?.join with
    | none => rw [h2] at hr; exact hd i j r hr
    | some pkj =>
      rw [h2] at hr; dsimp only at hr; split at hr
      · cases hr
        rcases hd i k pik h1 with ⟨w1, rfl⟩
        rcases hd k j pkj h2 with ⟨w2, rfl⟩
        exact ⟨walkAppend w1 w2, routeOfWalk_append w1 w2⟩
      · exact hd i j r hr

/-- Theorem: `compileApsp` Walk Soundness (every returned route is realized by a valid `Walk edges u v`!). -/
theorem compileApsp_sound {nM : Nat} (edges : List (ConvEdge nM Rat))
    (u v : Fin nM) (rt : ConvRoute nM) (hrt : compileApsp edges u v = some rt) :
    IsRouteWalk edges u v rt := by
  unfold compileApsp compileApspArr at hrt
  exact foldl_preserves (ApspArrSound edges) apspFwStep
    (fun d k hd => apspFwStep_sound edges d hd k)
    (List.finRange nM) (apspInitArr edges) (apspInitArr_sound edges) u v rt hrt

/-- Once a Lexicon passes the global no-arbitrage check, Core precomputes a canonical optimal
conversion route between every reachable ordered pair of measures $(u, v)$ by maximizing the
4-tuple lexicographic objective over all directed walks:

1. **Maximum cumulative conversion rate** $\prod_e \text{rate}(e)$ (primary);
2. **Minimum total dissipation loss** — equivalently, maximum cumulative retention $\prod_e (1 - \text{loss}(e))$;
3. **Minimum hop count** $|w|$;
4. **Lexicographically smallest measure-ID vertex sequence** (guaranteeing import-order-independent
   determinism when metrics tie).

Self-routes $(m, m)$ are always the zero-hop identity (`rateProd = 1`, `retentionProd = 1`, `hops = 0`). -/
theorem compileApsp_complete_and_optimal {nM : Nat} (edges : List (ConvEdge nM Rat))
    (hv : validateConversions edges = true) (u v : Fin nM) :
    ((compileApsp edges u v).isSome = true ↔ Nonempty (Walk edges u v)) ∧
    (∀ (w : Walk edges u v), ∃ rt, compileApsp edges u v = some rt ∧
      routeBetter (routeOfWalk w) rt = false) := by
  have hE := (validateConversions_sound edges hv).1
  let fwInv (allowed : List (Fin nM)) (arr : Array (Option (ConvRoute nM))) : Prop :=
    ApspArrSound edges arr ∧
    (∀ (i j : Fin nM) (w : Walk edges i j), walkInterIn allowed w →
      ∃ rt, arr[i.val * nM + j.val]?.join = some rt ∧ routeBetter (routeOfWalk w) rt = false)
  have hinit : fwInv [] (apspInitArr edges) := by
    refine ⟨apspInitArr_sound edges, ?_⟩
    · intro i j w hw0
      unfold apspInitArr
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
  have hstep_one : ∀ (k : Fin nM) (allowed : List (Fin nM)) (dist : Array (Option (ConvRoute nM))),
      fwInv allowed dist → fwInv (k :: allowed) (apspFwStep dist k) := by
    intro k allowed dist hinv
    refine ⟨apspFwStep_sound edges dist hinv.1 k, ?_⟩
    · intro i j w hwk1
      unfold apspFwStep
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
      fwInv allowed dist → fwInv (ks.reverse ++ allowed) (ks.foldl apspFwStep dist) := by
    intro ks
    induction ks with
    | nil => intro allowed dist hd; simpa using hd
    | cons k ks ih =>
      intro allowed dist hd
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (k :: allowed) (apspFwStep dist k) (hstep_one k allowed dist hd)
  have hfinal := hfold_ks (List.finRange nM) [] (apspInitArr edges) hinit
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

/-- In any arbitrage-free conversion multigraph $(M, E_{\text{conv}})$ with rational edge
parameters, the canonical optimal self-path from any measure $u \in M$ to itself is the empty
zero-hop walk, with cumulative rate $1$, cumulative retention $1$, and hop count $0$. -/
@[ogmr_prop lexicon_apsp 10 "Zero-Hop Self-Conversion Identity"]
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

theorem compileApsp_rateProd_pos {nM : Nat} (edges : List (ConvEdge nM Rat))
    (hdom : ∀ e ∈ edges, (0 : Rat) < e.rate) (u v : Fin nM) (rt : ConvRoute nM)
    (hrt : compileApsp edges u v = some rt) : (0 : Rat) < rt.rateProd := by
  rcases compileApsp_sound edges u v rt hrt with ⟨w, rfl⟩
  have hwp : ∀ {s t : Fin nM} (q : Walk edges s t), (0 : Rat) < walkRateProd q := by
    intro s t q; induction q with
    | nil _ => exact show (0 : Rat) < 1 by decide +kernel
    | cons e he _ _ rest ih => exact rat_mul_pos (hdom e he) ih
  exact hwp w

/-- In any admissible measure lexicon, every optimal conversion path $w$ between reachable
measures $u, v \in M$ has positive cumulative conversion rate
$\prod_{e \in w} \text{rate}_e > 0$. -/
@[ogmr_prop lexicon_apsp 20 "Positivity of Optimal Path Rates"]
theorem CompiledLexicon.route_rateProd_pos {nM nC : Nat} (clex : CompiledLexicon nM nC)
    (u v : Fin nM) (rt : ConvRoute nM) (hrt : clex.routes u v = some rt) :
    (0 : Rat) < rt.rateProd := by
  have hv := clex.valid
  unfold validateLexicon at hv
  simp only [Bool.and_eq_true] at hv
  have hsound := (validateConversions_sound clex.lexicon.converts hv.1.2).1
  have hdom : ∀ e ∈ clex.lexicon.converts, (0 : Rat) < e.rate := fun e he =>
    let hev := hsound e he; Rat.lt_iff_le_and_ne.mpr ⟨hev.1.1, hev.1.2⟩
  rw [clex.routes_eq] at hrt
  exact compileApsp_rateProd_pos clex.lexicon.converts hdom u v rt hrt

/-! ### Full Canonical Uniqueness (Including Parallel Edges) & Edge-Permutation Invariance -/

private theorem routeBetter_of_rate_gt {nM : Nat} {a b : ConvRoute nM} (h : a.rateProd > b.rateProd) :
    routeBetter a b = true := by
  unfold routeBetter; simp [h]

private theorem routeBetter_of_ret_gt {nM : Nat} {a b : ConvRoute nM}
    (hr : a.rateProd = b.rateProd) (ht : a.retentionProd > b.retentionProd) :
    routeBetter a b = true := by
  unfold routeBetter
  simp only [hr, rat_lt_irrefl, ↓reduceIte, ht]

private theorem routeBetter_cons_strict {nM : Nat} {edges : List (ConvEdge nM Rat)}
    (hE : ∀ e ∈ edges, ValidEdge e) {u mid v : Fin nM}
    (e : ConvEdge nM Rat) (he : e ∈ edges) (hu : e.u = u) (hv : e.v = mid)
    (r1 r2 : Walk edges mid v)
    (hbet : routeBetter (routeOfWalk r1) (routeOfWalk r2) = true) :
    routeBetter (routeOfWalk (Walk.cons e he hu hv r1)) (routeOfWalk (Walk.cons e he hu hv r2)) = true := by
  have hev := hE e he
  have hre : (0 : Rat) < e.rate := rat_lt_of_fpos hev.1
  have hte : (0 : Rat) < 1 - e.loss := rat_lt_of_fpos (one_sub_loss_pos hev)
  have hmul_lt_l : ∀ {a b c : Rat}, (0 : Rat) < c → a < b → c * a < c * b :=
    fun hc hab => (rat_mul_lt_mul_iff_left hc).mpr hab
  unfold routeBetter at hbet
  dsimp only [routeOfWalk, routeVertKey] at hbet
  by_cases hr1 : walkRateProd r1 > walkRateProd r2
  · exact routeBetter_of_rate_gt (hmul_lt_l hre hr1)
  · simp only [hr1, ↓reduceIte] at hbet
    by_cases hr2 : walkRateProd r1 < walkRateProd r2
    · simp [hr2] at hbet
    · have hreq : walkRateProd r1 = walkRateProd r2 := rat_eq_of_not_lt hr2 hr1
      simp only [hr2, ↓reduceIte] at hbet
      by_cases ht1 : walkRetentionProd r1 > walkRetentionProd r2
      · exact routeBetter_of_ret_gt (by dsimp only [routeOfWalk, walkRateProd]; rw [hreq]) (hmul_lt_l hte ht1)
      · simp only [ht1, ↓reduceIte] at hbet
        by_cases ht2 : walkRetentionProd r1 < walkRetentionProd r2
        · simp [ht2] at hbet
        · have hteq : walkRetentionProd r1 = walkRetentionProd r2 := rat_eq_of_not_lt ht2 ht1
          simp only [ht2, ↓reduceIte] at hbet
          have hreq' : (routeOfWalk (Walk.cons e he hu hv r1)).rateProd = (routeOfWalk (Walk.cons e he hu hv r2)).rateProd := by
            dsimp only [routeOfWalk, walkRateProd]; rw [hreq]
          have hteq' : (routeOfWalk (Walk.cons e he hu hv r1)).retentionProd = (routeOfWalk (Walk.cons e he hu hv r2)).retentionProd := by
            dsimp only [routeOfWalk, walkRetentionProd]; rw [hteq]
          unfold routeBetter
          simp only [hreq', hteq', rat_lt_irrefl, ↓reduceIte]
          dsimp only [routeOfWalk, walkLen, walkEdges, routeVertKey]
          by_cases hh1 : walkLen r1 < walkLen r2
          · have : walkLen r1 + 1 < walkLen r2 + 1 := by omega
            simp [this]
          · simp only [hh1, ↓reduceIte] at hbet
            by_cases hh2 : walkLen r2 < walkLen r1
            · simp [hh2] at hbet
            · have hheq : walkLen r1 = walkLen r2 := by omega
              simp only [hh2, ↓reduceIte] at hbet
              simp only [hheq, Nat.lt_irrefl, ↓reduceIte, List.map_cons, lexLtNat]
              exact hbet

/-- Full Canonical Uniqueness (even with arbitrary parallel edges): any two globally optimal walks
    between `(u, v)` produce the **identically equal** `ConvRoute` (same metrics, hops, AND exact edge list). -/
theorem compileApsp_unique {nM : Nat} (edges : List (ConvEdge nM Rat))
    (hE : ∀ e ∈ edges, ValidEdge e) {u v : Fin nM} (w1 w2 : Walk edges u v)
    (hopt1 : ∀ w : Walk edges u v, routeBetter (routeOfWalk w) (routeOfWalk w1) = false)
    (hopt2 : ∀ w : Walk edges u v, routeBetter (routeOfWalk w) (routeOfWalk w2) = false) :
    routeOfWalk w1 = routeOfWalk w2 := by
  have hkeys : ∀ {s t : Fin nM} (p q : Walk edges s t),
      routeBetter (routeOfWalk p) (routeOfWalk q) = false →
      routeBetter (routeOfWalk q) (routeOfWalk p) = false →
      walkRateProd p = walkRateProd q ∧ walkRetentionProd p = walkRetentionProd q ∧
      walkLen p = walkLen q ∧ routeVertKey (routeOfWalk p) = routeVertKey (routeOfWalk q) := by
    intro s t p q h12 h21
    rcases not_routeBetter_unpack h12 with hr | ⟨hreq, ht⟩ | ⟨hreq, hteq, hh⟩ | ⟨hreq, hteq, hheq, hlex12⟩
    · rcases not_routeBetter_unpack h21 with hr' | ⟨hreq', _⟩ | ⟨hreq', _, _⟩ | ⟨hreq', _, _, _⟩
      · exact False.elim (rat_lt_asymm hr hr')
      · rw [hreq'] at hr; exact False.elim (rat_lt_irrefl _ hr)
      · rw [hreq'] at hr; exact False.elim (rat_lt_irrefl _ hr)
      · rw [hreq'] at hr; exact False.elim (rat_lt_irrefl _ hr)
    · rcases not_routeBetter_unpack h21 with hr' | ⟨_, ht'⟩ | ⟨_, hteq', _⟩ | ⟨_, hteq', _, _⟩
      · rw [hreq] at hr'; exact False.elim (rat_lt_irrefl _ hr')
      · exact False.elim (rat_lt_asymm ht ht')
      · rw [hteq'] at ht; exact False.elim (rat_lt_irrefl _ ht)
      · rw [hteq'] at ht; exact False.elim (rat_lt_irrefl _ ht)
    · rcases not_routeBetter_unpack h21 with hr' | ⟨_, ht'⟩ | ⟨_, _, hh'⟩ | ⟨_, _, hheq', _⟩
      · rw [hreq] at hr'; exact False.elim (rat_lt_irrefl _ hr')
      · rw [hteq] at ht'; exact False.elim (rat_lt_irrefl _ ht')
      · omega
      · omega
    · rcases not_routeBetter_unpack h21 with hr' | ⟨_, ht'⟩ | ⟨_, _, hh'⟩ | ⟨_, _, _, hlex21⟩
      · rw [hreq] at hr'; exact False.elim (rat_lt_irrefl _ hr')
      · rw [hteq] at ht'; exact False.elim (rat_lt_irrefl _ ht')
      · omega
      · have hlen : (routeVertKey (routeOfWalk p)).length = (routeVertKey (routeOfWalk q)).length := by
          unfold routeVertKey routeOfWalk; dsimp only
          rw [List.length_map, List.length_map, walkEdges_length p, walkEdges_length q]
          exact hheq
        exact ⟨hreq, hteq, hheq, lexLtNat_eq_of_both_false hlen hlex12 hlex21⟩
  have hmul_lt_l : ∀ {a b c : Rat}, (0 : Rat) < c → a < b → c * a < c * b :=
    fun hc hab => (rat_mul_lt_mul_iff_left hc).mpr hab
  have hfactor_lt : ∀ {a1 a2 b1 b2 : Rat}, (0 : Rat) < a1 → (0 : Rat) < b2 →
      a1 * b1 = a2 * b2 → a2 < a1 → b1 < b2 := by
    intro a1 a2 b1 b2 ha1 hb2 heq hgt
    by_cases hle : b2 ≤ b1
    · have h1 := rat_mul_lt_of_lt_le_pos hgt hle hb2 ha1
      rw [heq] at h1; exact False.elim (rat_lt_irrefl _ h1)
    · exact Rat.not_le.mp hle
  have hind : ∀ {s t : Fin nM} (p q : Walk edges s t),
      (∀ w : Walk edges s t, routeBetter (routeOfWalk w) (routeOfWalk p) = false) →
      (∀ w : Walk edges s t, routeBetter (routeOfWalk w) (routeOfWalk q) = false) →
      walkEdges p = walkEdges q := by
    intro s t p
    induction p with
    | nil s =>
      intro q hp hq
      have hk := hkeys (.nil s) q (hq (.nil s)) (hp q)
      cases q with
      | nil _ => rfl
      | cons _ _ _ _ _ => dsimp only [walkLen] at hk; omega
    | cons e1 he1 hu1 hv1 r1 ih =>
      rename_i a b c
      intro q hp hq
      have hk := hkeys (.cons e1 he1 hu1 hv1 r1) q (hq _) (hp q)
      cases q with
      | nil _ => dsimp only [walkLen] at hk; omega
      | cons e2 he2 hu2 hv2 r2 =>
        rename_i mid2
        have hv12_val : e1.v.val = e2.v.val := by
          have hk4 := hk.2.2.2
          simp only [routeVertKey, routeOfWalk, walkEdges, List.map_cons] at hk4
          injection hk4
        have hv12 : e1.v = e2.v := Fin.ext hv12_val
        have hmid : b = mid2 := hv1.symm.trans (hv12.trans hv2)
        subst hmid
        have he1v := hE e1 he1
        have he2v := hE e2 he2
        have hr1_pos : (0 : Rat) < e1.rate := Rat.lt_iff_le_and_ne.mpr ⟨he1v.1.1, he1v.1.2⟩
        have hr2_pos : (0 : Rat) < e2.rate := Rat.lt_iff_le_and_ne.mpr ⟨he2v.1.1, he2v.1.2⟩
        have ht1_pos : (0 : Rat) < 1 - e1.loss :=
          let h := one_sub_loss_pos he1v; Rat.lt_iff_le_and_ne.mpr ⟨h.1, h.2⟩
        have ht2_pos : (0 : Rat) < 1 - e2.loss :=
          let h := one_sub_loss_pos he2v; Rat.lt_iff_le_and_ne.mpr ⟨h.1, h.2⟩
        have hwr1_pos : (0 : Rat) < walkRateProd r1 := (routeOfWalk_wf hE r1).1
        have hwr2_pos : (0 : Rat) < walkRateProd r2 := (routeOfWalk_wf hE r2).1
        have hwt1_pos : (0 : Rat) < walkRetentionProd r1 := (routeOfWalk_wf hE r1).2.1
        have hwt2_pos : (0 : Rat) < walkRetentionProd r2 := (routeOfWalk_wf hE r2).2.1
        have hreq_prod : e1.rate * walkRateProd r1 = e2.rate * walkRateProd r2 := hk.1
        have hteq_prod : (1 - e1.loss) * walkRetentionProd r1 = (1 - e2.loss) * walkRetentionProd r2 := hk.2.1
        have hrate_eq : e1.rate = e2.rate := by
          by_cases hgt : e2.rate < e1.rate
          · have hcross : routeBetter (routeOfWalk (Walk.cons e1 he1 hu1 hv1 r2))
                            (routeOfWalk (Walk.cons e1 he1 hu1 hv1 r1)) = true :=
              routeBetter_of_rate_gt (hmul_lt_l hr1_pos (hfactor_lt hr1_pos hwr2_pos hreq_prod hgt))
            have hbad := hp (Walk.cons e1 he1 hu1 hv1 r2)
            rw [hcross] at hbad; cases hbad
          · by_cases hlt : e1.rate < e2.rate
            · have hcross : routeBetter (routeOfWalk (Walk.cons e2 he2 hu2 hv2 r1))
                              (routeOfWalk (Walk.cons e2 he2 hu2 hv2 r2)) = true :=
                routeBetter_of_rate_gt (hmul_lt_l hr2_pos (hfactor_lt hr2_pos hwr1_pos hreq_prod.symm hlt))
              have hbad := hq (Walk.cons e2 he2 hu2 hv2 r1)
              rw [hcross] at hbad; cases hbad
            · exact rat_eq_of_not_lt hlt hgt
        have hwr_eq : walkRateProd r1 = walkRateProd r2 := by
          rw [hrate_eq] at hreq_prod
          have hne : e2.rate ≠ 0 := (Rat.ne_of_lt hr2_pos).symm
          have h1 := congrArg (fun z => e2.rate⁻¹ * z) hreq_prod
          rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel e2.rate hne, Rat.one_mul, Rat.one_mul] at h1
          exact h1
        have hret_eq : 1 - e1.loss = 1 - e2.loss := by
          by_cases hgt : 1 - e2.loss < 1 - e1.loss
          · have hcross : routeBetter (routeOfWalk (Walk.cons e1 he1 hu1 hv1 r2))
                            (routeOfWalk (Walk.cons e1 he1 hu1 hv1 r1)) = true :=
              routeBetter_of_ret_gt (by dsimp only [routeOfWalk, walkRateProd]; rw [hwr_eq])
                (hmul_lt_l ht1_pos (hfactor_lt ht1_pos hwt2_pos hteq_prod hgt))
            have hbad := hp (Walk.cons e1 he1 hu1 hv1 r2)
            rw [hcross] at hbad; cases hbad
          · by_cases hlt : 1 - e1.loss < 1 - e2.loss
            · have hcross : routeBetter (routeOfWalk (Walk.cons e2 he2 hu2 hv2 r1))
                              (routeOfWalk (Walk.cons e2 he2 hu2 hv2 r2)) = true :=
                routeBetter_of_ret_gt (by dsimp only [routeOfWalk, walkRateProd]; rw [hwr_eq])
                  (hmul_lt_l ht2_pos (hfactor_lt ht2_pos hwt1_pos hteq_prod.symm hlt))
              have hbad := hq (Walk.cons e2 he2 hu2 hv2 r1)
              rw [hcross] at hbad; cases hbad
            · exact rat_eq_of_not_lt hlt hgt
        have hloss_eq : e1.loss = e2.loss := by
          have h1 : (1 : Rat) - (1 - e1.loss) = (1 : Rat) - (1 - e2.loss) := congrArg (1 - ·) hret_eq
          have hcancel : ∀ x : Rat, (1 : Rat) - (1 - x) = x := sub_sub_cancel_left (α := Rat) 1
          rwa [hcancel, hcancel] at h1
        have he_eq : e1 = e2 := by
          cases e1; cases e2
          dsimp only at hu1 hu2 hv12 hrate_eq hloss_eq
          have hu12 : _ = _ := hu1.trans hu2.symm
          subst hu12; subst hv12; subst hrate_eq; subst hloss_eq; rfl
        have hr1_opt : ∀ w : Walk edges b c, routeBetter (routeOfWalk w) (routeOfWalk r1) = false := by
          intro w
          cases hbw : routeBetter (routeOfWalk w) (routeOfWalk r1)
          · rfl
          · have hbad := routeBetter_cons_strict hE e1 he1 hu1 hv1 w r1 hbw
            rw [hp (Walk.cons e1 he1 hu1 hv1 w)] at hbad; cases hbad
        have hr2_opt : ∀ w : Walk edges b c, routeBetter (routeOfWalk w) (routeOfWalk r2) = false := by
          intro w
          cases hbw : routeBetter (routeOfWalk w) (routeOfWalk r2)
          · rfl
          · have hbad := routeBetter_cons_strict hE e2 he2 hu2 hv2 w r2 hbw
            rw [hq (Walk.cons e2 he2 hu2 hv2 w)] at hbad; cases hbad
        simp only [walkEdges, he_eq, ih r2 hr1_opt hr2_opt]
  have hk := hkeys w1 w2 (hopt2 w1) (hopt1 w2)
  have hedges := hind w1 w2 hopt1 hopt2
  unfold routeOfWalk
  rw [hk.1, hk.2.1, hk.2.2.1, hedges]

private def mapWalkSubset {nM : Nat} {e1 e2 : List (ConvEdge nM Rat)}
    (hsub : ∀ e ∈ e1, e ∈ e2) {s t : Fin nM} : Walk e1 s t → Walk e2 s t
  | .nil s => .nil s
  | .cons e he hu hv rest => .cons e (hsub e he) hu hv (mapWalkSubset hsub rest)

private theorem routeOfWalk_mapWalkSubset {nM : Nat} {e1 e2 : List (ConvEdge nM Rat)}
    (hsub : ∀ e ∈ e1, e ∈ e2) {s t : Fin nM} (w : Walk e1 s t) :
    routeOfWalk (mapWalkSubset hsub w) = routeOfWalk w := by
  induction w with
  | nil _ => rfl
  | cons e he hu hv rest ih =>
    unfold routeOfWalk at ih ⊢
    simp only [mapWalkSubset, walkRateProd, walkRetentionProd, walkLen, walkEdges]
    have h1 : walkRateProd (mapWalkSubset hsub rest) = walkRateProd rest := congrArg ConvRoute.rateProd ih
    have h2 : walkRetentionProd (mapWalkSubset hsub rest) = walkRetentionProd rest := congrArg ConvRoute.retentionProd ih
    have h3 : walkLen (mapWalkSubset hsub rest) = walkLen rest := congrArg ConvRoute.hops ih
    have h4 : walkEdges (mapWalkSubset hsub rest) = walkEdges rest := congrArg ConvRoute.edges ih
    rw [h1, h2, h3, h4]

/-- Edge-Order Permutation Invariance: any permutation `List.Perm edges1 edges2` of a valid
    conversion list passes `validateConversions` identically and produces the **identically equal**
    APSP routing table `compileApsp edges1 = compileApsp edges2`. -/
theorem compileApsp_perm_invariant {nM : Nat} {edges1 edges2 : List (ConvEdge nM Rat)}
    (hperm : List.Perm edges1 edges2) (hv1 : validateConversions edges1 = true) :
    validateConversions edges2 = true ∧ compileApsp edges1 = compileApsp edges2 := by
  have hs1 := validateConversions_sound edges1 hv1
  have hsub12 : ∀ e ∈ edges1, e ∈ edges2 := fun e he => hperm.subset he
  have hsub21 : ∀ e ∈ edges2, e ∈ edges1 := fun e he => hperm.symm.subset he
  have hv2 : validateConversions edges2 = true := by
    apply validateConversions_complete edges2 (fun e he => hs1.1 e (hsub21 e he))
    exact ⟨bf edges1 nM, hs1.2.1, fun e he => hs1.2.2 e (hsub21 e he)⟩
  refine ⟨hv2, ?_⟩
  funext u v
  cases h1 : compileApsp edges1 u v with
  | none =>
    cases h2 : compileApsp edges2 u v with
    | none => rfl
    | some r2 =>
      rcases compileApsp_sound edges2 u v r2 h2 with ⟨w2, _⟩
      have hsome1 : (compileApsp edges1 u v).isSome = true :=
        (compileApsp_complete_and_optimal edges1 hv1 u v).1.mpr ⟨mapWalkSubset hsub21 w2⟩
      rw [h1] at hsome1; cases hsome1
  | some r1 =>
    rcases compileApsp_sound edges1 u v r1 h1 with ⟨w1, hr1⟩
    rcases (compileApsp_complete_and_optimal edges2 hv2 u v).2 (mapWalkSubset hsub12 w1) with ⟨r2, h2, _⟩
    rcases compileApsp_sound edges2 u v r2 h2 with ⟨w2, hr2⟩
    have hopt1 : ∀ w : Walk edges1 u v, routeBetter (routeOfWalk w) (routeOfWalk w1) = false := by
      intro w
      rcases (compileApsp_complete_and_optimal edges1 hv1 u v).2 w with ⟨r1', h1', hnb⟩
      rw [h1] at h1'; injection h1' with heq; rw [hr1, heq]; exact hnb
    have hopt2_in_1 : ∀ w : Walk edges1 u v, routeBetter (routeOfWalk w) (routeOfWalk (mapWalkSubset hsub21 w2)) = false := by
      intro w
      rcases (compileApsp_complete_and_optimal edges2 hv2 u v).2 (mapWalkSubset hsub12 w) with ⟨r2', h2', hnb⟩
      rw [h2] at h2'; injection h2' with heq
      rw [routeOfWalk_mapWalkSubset hsub12 w, ← heq, ← hr2] at hnb
      rw [routeOfWalk_mapWalkSubset hsub21 w2]
      exact hnb
    have heq_r := compileApsp_unique edges1 hs1.1 w1 (mapWalkSubset hsub21 w2) hopt1 hopt2_in_1
    rw [routeOfWalk_mapWalkSubset hsub21 w2] at heq_r
    rw [h2, ← hr1, ← hr2, heq_r]

/-- Over an arbitrage-free finite conversion multigraph $(M, E_{\text{conv}})$ with rational
edge parameters ($\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$ on every edge, and fixed
vertex indexing $M = \{0, \dots, n_M - 1\}$), candidate directed walks $w = (e_1, \dots, e_k)$
from $u$ to $v$ are ordered lexicographically by four criteria in priority order:

1. maximum cumulative conversion rate $\prod_{e \in w} \text{rate}_e$;
2. maximum cumulative retention $\prod_{e \in w} (1 - \text{loss}_e)$;
3. minimum hop count $|w|$;
4. lexicographically smallest target-vertex index sequence $(v_1, \dots, v_k)$ along $w$.

Under this ranking, all-pairs optimal conversion paths satisfy four laws:

1. **Existence and global optimality**: an optimal path from $u$ to $v$ exists if and only if
   a directed walk from $u$ to $v$ exists, and no walk from $u$ to $v$ outranks it.
2. **Canonical uniqueness**: any two globally optimal walks from $u$ to $v$ yield the same
   cumulative rate, cumulative retention, hop count, and edge sequence, even in the presence of
   parallel edges.
3. **Zero-hop self-identity**: for every measure $u \in M$, the optimal self-path from $u$ to
   $u$ is the empty zero-hop walk (cumulative rate $1$, cumulative retention $1$, $0$ hops).
4. **Edge-order permutation invariance**: any permutation of the multiset representation of
   $E_{\text{conv}}$ preserves no-arbitrage admissibility and induces the same all-pairs
   optimal path table. -/
@[ogmr_unit theoryLexicon 30 lexicon_apsp "Canonical Optimal All-Pairs Conversion Paths"]
theorem compileApsp_canonical_optimal_and_invariant {nM : Nat} (edges : List (ConvEdge nM Rat))
    (hv : validateConversions edges = true) :
    (∀ u v : Fin nM,
      ((compileApsp edges u v).isSome = true ↔ Nonempty (Walk edges u v)) ∧
      (∀ (w : Walk edges u v), ∃ rt, compileApsp edges u v = some rt ∧
        routeBetter (routeOfWalk w) rt = false)) ∧
    (∀ {u v : Fin nM} (w1 w2 : Walk edges u v),
      (∀ w : Walk edges u v, routeBetter (routeOfWalk w) (routeOfWalk w1) = false) →
      (∀ w : Walk edges u v, routeBetter (routeOfWalk w) (routeOfWalk w2) = false) →
      routeOfWalk w1 = routeOfWalk w2) ∧
    (∀ u : Fin nM,
      compileApsp edges u u = some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] }) ∧
    (∀ edges2 : List (ConvEdge nM Rat), List.Perm edges edges2 →
      validateConversions edges2 = true ∧ compileApsp edges = compileApsp edges2) :=
  ⟨fun u v => compileApsp_complete_and_optimal edges hv u v,
   fun w1 w2 h1 h2 => compileApsp_unique edges (validateConversions_sound edges hv).1 w1 w2 h1 h2,
   fun u => compileApsp_self_identity edges hv u,
   fun _ hperm => compileApsp_perm_invariant hperm hv⟩

end OGMR
