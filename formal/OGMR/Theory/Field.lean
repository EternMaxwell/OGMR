import Init.Data.Rat
import OGMR.Spec.Attr

/-!
  # OGMR.Theory.Field — Linearly Ordered Field & Continuous Exponential Semigroup

  Zero external dependencies, zero `sorry`, zero extra axioms.
  Provides:
  1. `LinearOrderedField α` with built-in exact `Rat` soundness witness;
  2. `natCast` and order/algebra lemmas for exact rational and continuous-field reasoning;
  3. `ExpSemigroup α` axiomatizing the continuous exponential decay semigroup `α(x) = exp(-x)`
     on `x ≥ 0` together with the exact third-order Taylor / Padé `[0/3]` inequalities.
-/

namespace OGMR

class LinearOrderedField (α : Type) where
  zero : α
  one : α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  inv : α → α
  neg : α → α
  le : α → α → Prop
  decLe : ∀ a b : α, Decidable (le a b)
  decEq : DecidableEq α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_neg_cancel : ∀ a : α, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b : α, sub a b = add a (neg b)
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : α, mul a b = mul b a
  one_mul : ∀ a : α, mul one a = a
  mul_add : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : α, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a : α, le a a
  le_trans : ∀ {a b c : α}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : α}, le a b → le b a → a = b
  le_total : ∀ a b : α, le a b ∨ le b a
  add_le_add_left : ∀ {a b : α} (c : α), le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b : α}, le zero a → le zero b → le zero (mul a b)

def fdiv {α : Type} [LinearOrderedField α] (a b : α) : α :=
  LinearOrderedField.mul a (LinearOrderedField.inv b)

def flt {α : Type} [LinearOrderedField α] (a b : α) : Prop :=
  LinearOrderedField.le a b ∧ a ≠ b

def fmin {α : Type} [LinearOrderedField α] (a b : α) : α :=
  @ite _ (LinearOrderedField.le a b) (LinearOrderedField.decLe a b) a b

def fmax {α : Type} [LinearOrderedField α] (a b : α) : α :=
  @ite _ (LinearOrderedField.le a b) (LinearOrderedField.decLe a b) b a

def fclamp {α : Type} [LinearOrderedField α] (x lo hi : α) : α :=
  fmin hi (fmax lo x)

def natCast {α : Type} [LinearOrderedField α] : Nat → α
  | 0 => LinearOrderedField.zero
  | n + 1 => LinearOrderedField.add (natCast n) LinearOrderedField.one

namespace FieldOps
scoped notation "𝟘" => LinearOrderedField.zero
scoped notation "𝟙" => LinearOrderedField.one
scoped infixl:65 " ⊞ " => LinearOrderedField.add
scoped infixl:65 " ⊟ " => LinearOrderedField.sub
scoped infixl:70 " ⊠ " => LinearOrderedField.mul
scoped prefix:75 "⊝" => LinearOrderedField.neg
scoped infix:50 " ≼ " => LinearOrderedField.le
scoped infixl:70 " ⊘ " => fdiv
scoped infix:50 " ≺ " => flt
end FieldOps

open scoped FieldOps

section FieldLemmas

variable {α : Type} [F : LinearOrderedField α]

instance : Trans (LinearOrderedField.le (α := α)) (LinearOrderedField.le (α := α)) (LinearOrderedField.le (α := α)) where
  trans := F.le_trans

theorem add_zero (a : α) : a ⊞ 𝟘 = a := by
  rw [F.add_comm, F.zero_add]

theorem neg_add_cancel (a : α) : (⊝a) ⊞ a = 𝟘 := by
  rw [F.add_comm, F.add_neg_cancel]

theorem mul_one (a : α) : a ⊠ 𝟙 = a := by
  rw [F.mul_comm, F.one_mul]

theorem add_mul (a b c : α) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem sub_add_cancel (a b : α) : (a ⊟ b) ⊞ b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : α) : (a ⊞ b) ⊟ b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.add_neg_cancel, add_zero]

theorem sub_self (a : α) : a ⊟ a = 𝟘 := by
  rw [F.sub_eq_add_neg, F.add_neg_cancel]

theorem add_left_cancel {a b c : α} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 : (⊝c) ⊞ (c ⊞ a) = (⊝c) ⊞ (c ⊞ b) := congrArg (fun x => (⊝c) ⊞ x) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

theorem sub_sub_eq_sub_add (x y z : α) : (x ⊟ y) ⊟ z = x ⊟ (y ⊞ z) := by
  have hadd : ((x ⊟ y) ⊟ z) ⊞ (y ⊞ z) = (x ⊟ (y ⊞ z)) ⊞ (y ⊞ z) := by
    rw [sub_add_cancel, F.add_comm y z, ← F.add_assoc, sub_add_cancel, sub_add_cancel]
  rw [F.add_comm _ (y ⊞ z), F.add_comm (x ⊟ (y ⊞ z)) (y ⊞ z)] at hadd
  exact add_left_cancel hadd

theorem mul_zero (a : α) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = (a ⊠ 𝟘) ⊞ 𝟘 := by
    rw [← F.mul_add, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : α) : 𝟘 ⊠ a = 𝟘 := by
  rw [F.mul_comm, mul_zero]

theorem mul_neg (a b : α) : a ⊠ (⊝b) = ⊝(a ⊠ b) := by
  have h : (a ⊠ b) ⊞ (a ⊠ (⊝b)) = (a ⊠ b) ⊞ (⊝(a ⊠ b)) := by
    rw [← F.mul_add, F.add_neg_cancel, mul_zero, F.add_neg_cancel]
  exact add_left_cancel h

theorem neg_mul (a b : α) : (⊝a) ⊠ b = ⊝(a ⊠ b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem mul_sub (a b c : α) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  rw [F.sub_eq_add_neg, F.mul_add, mul_neg, ← F.sub_eq_add_neg]

theorem sub_mul (a b c : α) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  rw [F.mul_comm, mul_sub, F.mul_comm c a, F.mul_comm c b]

theorem inv_mul_cancel (a : α) (h : a ≠ 𝟘) : LinearOrderedField.inv a ⊠ a = 𝟙 := by
  rw [F.mul_comm, F.mul_inv_cancel a h]

theorem div_mul_cancel (a b : α) (hb : b ≠ 𝟘) : (a ⊘ b) ⊠ b = a := by
  unfold fdiv
  rw [F.mul_assoc, inv_mul_cancel b hb, mul_one]

theorem mul_div_cancel (a b : α) (hb : b ≠ 𝟘) : (a ⊠ b) ⊘ b = a := by
  unfold fdiv
  rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one]

theorem add_le_add_right {a b : α} (c : α) (h : a ≼ b) : (a ⊞ c) ≼ (b ⊞ c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left c h

theorem add_le_add {a b c d : α} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  F.le_trans (add_le_add_right c h1) (F.add_le_add_left b h2)

theorem sub_nonneg_of_le {a b : α} (h : a ≼ b) : 𝟘 ≼ (b ⊟ a) := by
  have h1 := add_le_add_right (⊝a) h
  rw [F.add_neg_cancel, ← F.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : α} (h : 𝟘 ≼ (b ⊟ a)) : a ≼ b := by
  have h1 := add_le_add_right a h
  rw [F.zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_le_sub_right {a b : α} (c : α) (h : a ≼ b) : (a ⊟ c) ≼ (b ⊟ c) := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg]
  exact add_le_add_right (⊝c) h

theorem sub_le_sub_left {a b : α} (c : α) (h : a ≼ b) : (c ⊟ b) ≼ (c ⊟ a) := by
  have h1 : 𝟘 ≼ (b ⊟ a) := sub_nonneg_of_le h
  have h2 := F.add_le_add_left (c ⊟ b) h1
  rw [add_zero] at h2
  have heq : (c ⊟ b) ⊞ (b ⊟ a) = c ⊟ a := by
    rw [F.sub_eq_add_neg c b, F.sub_eq_add_neg b a, F.add_assoc, ← F.add_assoc (⊝b) b,
        neg_add_cancel, F.zero_add, ← F.sub_eq_add_neg]
  rwa [heq] at h2

theorem neg_nonneg_of_nonpos {a : α} (h : a ≼ 𝟘) : 𝟘 ≼ (⊝a) := by
  have h1 := sub_nonneg_of_le h
  rw [F.sub_eq_add_neg, F.zero_add] at h1
  exact h1

theorem neg_neg (a : α) : ⊝(⊝a) = a := by
  have h : (⊝a) ⊞ (⊝(⊝a)) = (⊝a) ⊞ a := by
    rw [F.add_neg_cancel, neg_add_cancel]
  exact add_left_cancel h

theorem neg_mul_neg (a b : α) : (⊝a) ⊠ (⊝b) = a ⊠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem zero_le_one : (𝟘 : α) ≼ 𝟙 := by
  cases F.le_total 𝟘 𝟙 with
  | inl h => exact h
  | inr h =>
    have hn : 𝟘 ≼ (⊝𝟙) := neg_nonneg_of_nonpos h
    have hsq : 𝟘 ≼ ((⊝𝟙) ⊠ (⊝𝟙)) := F.mul_nonneg hn hn
    rw [neg_mul_neg, F.one_mul] at hsq
    exact hsq

theorem zero_lt_one : (𝟘 : α) ≺ 𝟙 := ⟨zero_le_one, F.zero_ne_one⟩

theorem add_pos_of_nonneg_of_pos {a b : α} (ha : 𝟘 ≼ a) (hb : 𝟘 ≺ b) : 𝟘 ≺ (a ⊞ b) := by
  have hle : 𝟘 ≼ a ⊞ b := by
    have := add_le_add ha hb.1
    rwa [F.zero_add] at this
  refine ⟨hle, ?_⟩
  intro h0
  have hb_le0 : b ≼ 𝟘 := by
    have h1 := add_le_add_right b ha
    rw [F.zero_add, ← h0] at h1
    exact h1
  exact hb.2 (F.le_antisymm hb.1 hb_le0)

theorem add_pos_of_pos_of_nonneg {a b : α} (ha : 𝟘 ≺ a) (hb : 𝟘 ≼ b) : 𝟘 ≺ (a ⊞ b) := by
  rw [F.add_comm]
  exact add_pos_of_nonneg_of_pos hb ha

theorem natCast_nonneg (n : Nat) : (𝟘 : α) ≼ natCast n := by
  induction n with
  | zero => exact F.le_refl 𝟘
  | succ k ih =>
    simp only [natCast]
    have := add_le_add ih zero_le_one
    rwa [F.zero_add] at this

theorem natCast_succ_pos (n : Nat) : (𝟘 : α) ≺ natCast (n + 1) :=
  add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one

theorem mul_le_mul_of_nonneg_right {a b c : α} (h : a ≼ b) (hc : 𝟘 ≼ c) : (a ⊠ c) ≼ (b ⊠ c) := by
  have hsub : 𝟘 ≼ ((b ⊟ a) ⊠ c) := F.mul_nonneg (sub_nonneg_of_le h) hc
  rw [sub_mul] at hsub
  exact le_of_sub_nonneg hsub

theorem mul_le_mul_of_nonneg_left {a b c : α} (h : a ≼ b) (hc : 𝟘 ≼ c) : (c ⊠ a) ≼ (c ⊠ b) := by
  rw [F.mul_comm c a, F.mul_comm c b]
  exact mul_le_mul_of_nonneg_right h hc

theorem mul_pos {a b : α} (ha : 𝟘 ≺ a) (hb : 𝟘 ≺ b) : 𝟘 ≺ (a ⊠ b) := by
  refine ⟨F.mul_nonneg ha.1 hb.1, ?_⟩
  intro hzero
  have ha0 : a ≠ 𝟘 := fun h => ha.2 h.symm
  have hb0 : b ≠ 𝟘 := fun h => hb.2 h.symm
  have h1 : LinearOrderedField.inv a ⊠ (a ⊠ b) = LinearOrderedField.inv a ⊠ 𝟘 :=
    congrArg (fun x => LinearOrderedField.inv a ⊠ x) hzero.symm
  rw [← F.mul_assoc, inv_mul_cancel a ha0, F.one_mul, mul_zero] at h1
  exact hb0 h1

theorem inv_pos {a : α} (ha : 𝟘 ≺ a) : 𝟘 ≺ LinearOrderedField.inv a := by
  have ha0 : a ≠ 𝟘 := fun h => ha.2 h.symm
  have hinv_ne : LinearOrderedField.inv a ≠ 𝟘 := by
    intro h0
    have h1 := F.mul_inv_cancel a ha0
    rw [h0, mul_zero] at h1
    exact F.zero_ne_one h1
  cases F.le_total 𝟘 (LinearOrderedField.inv a) with
  | inl h => exact ⟨h, fun heq => hinv_ne heq.symm⟩
  | inr h =>
    have hn : 𝟘 ≼ (⊝LinearOrderedField.inv a) := neg_nonneg_of_nonpos h
    have hp : 𝟘 ≼ (a ⊠ (⊝LinearOrderedField.inv a)) := F.mul_nonneg ha.1 hn
    rw [mul_neg, F.mul_inv_cancel a ha0] at hp
    have hle0 : (𝟙 : α) ≼ 𝟘 := by
      have h2 := add_le_add_right (𝟙 : α) hp
      rw [F.zero_add, neg_add_cancel] at h2
      exact h2
    have h01 := F.le_antisymm zero_le_one hle0
    exact False.elim (F.zero_ne_one h01)

theorem div_pos {a b : α} (ha : 𝟘 ≺ a) (hb : 𝟘 ≺ b) : 𝟘 ≺ (a ⊘ b) :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : α} (ha : 𝟘 ≼ a) (hb : 𝟘 ≺ b) : 𝟘 ≼ (a ⊘ b) :=
  F.mul_nonneg ha (inv_pos hb).1

theorem le_of_mul_le_mul_right {a b c : α} (h : (a ⊠ c) ≼ (b ⊠ c)) (hc : 𝟘 ≺ c) : a ≼ b := by
  have hc0 : c ≠ 𝟘 := fun he => hc.2 he.symm
  have hinv := inv_pos hc
  have h1 := mul_le_mul_of_nonneg_right h hinv.1
  rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel c hc0, mul_one, mul_one] at h1
  exact h1

theorem div_le_div_of_nonneg_right {a b c : α} (h : a ≼ b) (hc : 𝟘 ≺ c) : (a ⊘ c) ≼ (b ⊘ c) :=
  mul_le_mul_of_nonneg_right h (inv_pos hc).1

theorem div_le_self_of_ge_one {a c : α} (ha : 𝟘 ≼ a) (hc : 𝟙 ≼ c) : (a ⊘ c) ≼ a := by
  have hcpos : 𝟘 ≺ c := ⟨F.le_trans zero_le_one hc, fun h0 => zero_lt_one.2 (F.le_antisymm zero_le_one (h0 ▸ hc))⟩
  have hmul : (a ⊘ c) ⊠ c ≼ a ⊠ c := by
    rw [div_mul_cancel a c (fun h => hcpos.2 h.symm)]
    have := mul_le_mul_of_nonneg_left hc ha
    rwa [mul_one] at this
  exact le_of_mul_le_mul_right hmul hcpos

theorem inv_lt_inv_of_lt {a b : α} (ha : 𝟘 ≺ a) (hab : a ≺ b) :
    LinearOrderedField.inv b ≺ LinearOrderedField.inv a := by
  have hb : 𝟘 ≺ b := ⟨F.le_trans ha.1 hab.1, fun h0 => ha.2 (F.le_antisymm ha.1 (h0 ▸ hab.1))⟩
  have ha0 : a ≠ 𝟘 := fun h => ha.2 h.symm
  have hb0 : b ≠ 𝟘 := fun h => hb.2 h.symm
  have hle : LinearOrderedField.inv b ≼ LinearOrderedField.inv a := by
    have h1 : LinearOrderedField.inv b ⊠ (a ⊠ LinearOrderedField.inv a) ≼
              LinearOrderedField.inv b ⊠ (b ⊠ LinearOrderedField.inv a) := by
      apply mul_le_mul_of_nonneg_left _ (inv_pos hb).1
      exact mul_le_mul_of_nonneg_right hab.1 (inv_pos ha).1
    rw [F.mul_inv_cancel a ha0, mul_one, ← F.mul_assoc, inv_mul_cancel b hb0, F.one_mul] at h1
    exact h1
  refine ⟨hle, ?_⟩
  intro heq
  have h1 : b ⊠ LinearOrderedField.inv b = b ⊠ LinearOrderedField.inv a := congrArg (fun x => b ⊠ x) heq
  rw [F.mul_inv_cancel b hb0] at h1
  have h2 : a = (b ⊠ LinearOrderedField.inv a) ⊠ a := by rw [← h1, F.one_mul]
  rw [F.mul_assoc, inv_mul_cancel a ha0, mul_one] at h2
  exact hab.2 h2

theorem neg_zero : ⊝(𝟘 : α) = 𝟘 := by
  have h := F.add_neg_cancel (𝟘 : α)
  rwa [F.zero_add] at h

theorem sub_zero (a : α) : a ⊟ 𝟘 = a := by
  rw [F.sub_eq_add_neg, neg_zero, add_zero]

theorem add_sub_add_left (c a b : α) : (c ⊞ a) ⊟ (c ⊞ b) = a ⊟ b := by
  have h : ((c ⊞ a) ⊟ (c ⊞ b)) ⊞ (c ⊞ b) = (a ⊟ b) ⊞ (c ⊞ b) := by
    rw [sub_add_cancel]
    symm
    calc (a ⊟ b) ⊞ (c ⊞ b)
        = (a ⊟ b) ⊞ (b ⊞ c) := by rw [F.add_comm c b]
      _ = ((a ⊟ b) ⊞ b) ⊞ c := (F.add_assoc _ _ _).symm
      _ = a ⊞ c := by rw [sub_add_cancel]
      _ = c ⊞ a := F.add_comm a c
  rw [F.add_comm _ (c ⊞ b), F.add_comm (a ⊟ b) (c ⊞ b)] at h
  exact add_left_cancel h

theorem lt_irrefl (a : α) : ¬ (a ≺ a) :=
  fun h => h.2 rfl

theorem lt_of_lt_of_le {a b c : α} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c :=
  ⟨F.le_trans h1.1 h2, fun hac => h1.2 (F.le_antisymm h1.1 (hac ▸ h2))⟩

theorem lt_of_le_of_lt {a b c : α} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c :=
  ⟨F.le_trans h1 h2.1, fun hac => h2.2 (F.le_antisymm h2.1 (hac ▸ h1))⟩

theorem lt_trans {a b c : α} (h1 : a ≺ b) (h2 : b ≺ c) : a ≺ c :=
  lt_of_lt_of_le h1 h2.1

theorem sub_pos_of_lt {a b : α} (h : a ≺ b) : 𝟘 ≺ (b ⊟ a) := by
  refine ⟨sub_nonneg_of_le h.1, ?_⟩
  intro h0
  have h1 := sub_add_cancel b a
  rw [← h0, F.zero_add] at h1
  exact h.2 h1

theorem mul_lt_mul_of_pos_right {a b c : α} (h : a ≺ b) (hc : 𝟘 ≺ c) : (a ⊠ c) ≺ (b ⊠ c) := by
  have hsub : 𝟘 ≺ ((b ⊟ a) ⊠ c) := mul_pos (sub_pos_of_lt h) hc
  rw [sub_mul] at hsub
  refine ⟨le_of_sub_nonneg hsub.1, ?_⟩
  intro heq
  rw [heq, sub_self] at hsub
  exact hsub.2 rfl

theorem mul_lt_mul_of_pos_left {a b c : α} (h : a ≺ b) (hc : 𝟘 ≺ c) : (c ⊠ a) ≺ (c ⊠ b) := by
  rw [F.mul_comm c a, F.mul_comm c b]
  exact mul_lt_mul_of_pos_right h hc

theorem natCast_add (m n : Nat) : (natCast (m + n) : α) = natCast m ⊞ natCast n := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ k ih =>
    change natCast ((m + k) + 1) = natCast m ⊞ (natCast k ⊞ 𝟙)
    simp only [natCast, ih, F.add_assoc]

theorem natCast_mul (m n : Nat) : (natCast (m * n) : α) = natCast m ⊠ natCast n := by
  induction n with
  | zero => simp [natCast, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih]
    simp only [natCast, F.mul_add, mul_one]

theorem div_add_div_same (a b c : α) : (a ⊘ c) ⊞ (b ⊘ c) = (a ⊞ b) ⊘ c := by
  unfold fdiv; rw [← add_mul]

theorem div_sub_div_same (a b c : α) : (a ⊘ c) ⊟ (b ⊘ c) = (a ⊟ b) ⊘ c := by
  unfold fdiv; rw [← sub_mul]

theorem mul_div_mul_right (a b c : α) (hb : b ≠ 𝟘) (hc : c ≠ 𝟘) : (a ⊠ c) ⊘ (b ⊠ c) = a ⊘ b := by
  unfold fdiv
  have hbc : b ⊠ c ≠ 𝟘 := by
    intro h0
    have h1 : LinearOrderedField.inv b ⊠ (b ⊠ c) = LinearOrderedField.inv b ⊠ 𝟘 := congrArg _ h0
    rw [← F.mul_assoc, inv_mul_cancel b hb, F.one_mul, mul_zero] at h1
    exact hc h1
  have hinv : LinearOrderedField.inv (b ⊠ c) = LinearOrderedField.inv c ⊠ LinearOrderedField.inv b := by
    have hmul : (b ⊠ c) ⊠ (LinearOrderedField.inv c ⊠ LinearOrderedField.inv b) = 𝟙 := by
      rw [F.mul_assoc b c, ← F.mul_assoc c, F.mul_inv_cancel c hc, F.one_mul, F.mul_inv_cancel b hb]
    have h2 := congrArg (fun x => LinearOrderedField.inv (b ⊠ c) ⊠ x) hmul
    rw [← F.mul_assoc, inv_mul_cancel (b ⊠ c) hbc, F.one_mul, mul_one] at h2
    exact h2.symm
  rw [hinv, F.mul_assoc a c, ← F.mul_assoc c, F.mul_inv_cancel c hc, F.one_mul]

theorem fmin_le_left (a b : α) : fmin a b ≼ a := by
  unfold fmin
  split
  · exact F.le_refl a
  · rename_i h
    cases F.le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem fmin_le_right (a b : α) : fmin a b ≼ b := by
  unfold fmin
  split
  · assumption
  · exact F.le_refl b

theorem le_fmin {c a b : α} (ha : c ≼ a) (hb : c ≼ b) : c ≼ fmin a b := by
  unfold fmin
  split
  · exact ha
  · exact hb

theorem fmin_eq_left {a b : α} (h : a ≼ b) : fmin a b = a := by
  unfold fmin
  split
  · rfl
  · rename_i hn; exact False.elim (hn h)

theorem fmin_eq_right {a b : α} (h : b ≼ a) : fmin a b = b := by
  unfold fmin
  split
  · rename_i hab; exact F.le_antisymm hab h
  · rfl

theorem fmin_le_fmin {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≼ a₂) (hb : b₁ ≼ b₂) :
    fmin a₁ b₁ ≼ fmin a₂ b₂ :=
  le_fmin (F.le_trans (fmin_le_left a₁ b₁) ha) (F.le_trans (fmin_le_right a₁ b₁) hb)

theorem fmin_sub_fmin_le {a₁ a₂ b : α} (h : a₁ ≼ a₂) :
    fmin a₂ b ⊟ fmin a₁ b ≼ a₂ ⊟ a₁ := by
  cases F.le_total a₁ b with
  | inl ha1b =>
    rw [fmin_eq_left ha1b]
    exact sub_le_sub_right a₁ (fmin_le_left a₂ b)
  | inr hba1 =>
    have hba2 : b ≼ a₂ := F.le_trans hba1 h
    rw [fmin_eq_right hba1, fmin_eq_right hba2, sub_self]
    exact sub_nonneg_of_le h

theorem le_fmax_left (a b : α) : a ≼ fmax a b := by
  unfold fmax
  split
  · assumption
  · exact F.le_refl a

theorem le_fmax_right (a b : α) : b ≼ fmax a b := by
  unfold fmax
  split
  · exact F.le_refl b
  · rename_i h
    cases F.le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem fmax_eq_left {a b : α} (h : b ≼ a) : fmax a b = a := by
  unfold fmax
  split
  · rename_i hab; exact F.le_antisymm h hab
  · rfl

theorem fmax_eq_right {a b : α} (h : a ≼ b) : fmax a b = b := by
  unfold fmax
  split
  · rfl
  · rename_i hn; exact False.elim (hn h)

theorem fclamp_bounds {x lo hi : α} (hlo : lo ≼ hi) :
    (lo ≼ fclamp x lo hi) ∧ (fclamp x lo hi ≼ hi) := by
  unfold fclamp
  exact ⟨le_fmin hlo (le_fmax_left lo x), fmin_le_left hi (fmax lo x)⟩

theorem fclamp_eq_self {x lo hi : α} (h1 : lo ≼ x) (h2 : x ≼ hi) :
    fclamp x lo hi = x := by
  unfold fclamp
  rw [fmax_eq_right h1, fmin_eq_right h2]

def fclampNonneg (x : α) : α := fmax 𝟘 x

theorem fclampNonneg_nonneg (x : α) : 𝟘 ≼ fclampNonneg x :=
  le_fmax_left 𝟘 x

theorem fmin_mul_pos_left {lam a b : α} (hlam : 𝟘 ≼ lam) :
    fmin (lam ⊠ a) (lam ⊠ b) = lam ⊠ fmin a b := by
  cases F.le_total a b with
  | inl h => rw [fmin_eq_left h, fmin_eq_left (mul_le_mul_of_nonneg_left h hlam)]
  | inr h => rw [fmin_eq_right h, fmin_eq_right (mul_le_mul_of_nonneg_left h hlam)]

def sumList : List α → α
  | [] => 𝟘
  | x :: xs => x ⊞ sumList xs

theorem sumList_map_mul (xs : List α) (p : α) :
    sumList (xs.map (fun g => g ⊠ p)) = sumList xs ⊠ p := by
  induction xs with
  | nil => simp [sumList, zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    rw [ih, add_mul]

theorem sumList_nonneg (xs : List α) (h : ∀ x ∈ xs, 𝟘 ≼ x) : 𝟘 ≼ sumList xs := by
  induction xs with
  | nil => exact F.le_refl 𝟘
  | cons x xs ih =>
    simp only [sumList]
    have hx : 𝟘 ≼ x := h x (List.Mem.head _)
    have hxs : 𝟘 ≼ sumList xs := ih (fun y hy => h y (List.Mem.tail _ hy))
    have := add_le_add hx hxs
    rwa [F.zero_add] at this

/-! ## Continuous Exponential Decay Semigroup (`ExpSemigroup`) -/

/-- Third-order Taylor polynomial of `exp(x)`: `P₃(x) = 1 + x + x²/2 + x³/6`. -/
def expTaylor3 (x : α) : α :=
  𝟙 ⊞ x ⊞ ((x ⊠ x) ⊘ natCast 2) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6)

/-- An exponential decay semigroup over a linearly ordered field $\alpha$ is a map $x \mapsto e^{-x}$
defined for all $x \ge 0$ (realizing the standard real exponential over $\mathbb{R}$) satisfying:

- $e^{-0} = 1$ and $e^{-(x + y)} = e^{-x}\,e^{-y}$ for all $x, y \ge 0$;
- $0 < e^{-x} \le 1$ for all $x \ge 0$;
- $0 \le 1 - e^{-x}\,P_3(x) \le \frac{x^4}{24}$ for all $x \ge 0$,
  where $P_3(x) = 1 + x + \frac{x^2}{2} + \frac{x^3}{6}$.

Given a leak rate $\gamma > 0$, initial charge $A_0 \in \alpha$, and constant inflow rate
$I \in \alpha$, the continuous leaky integrate-and-fire (LIF) state $A(t)$ and cumulative leakage
$L(t)$ for $t \ge 0$ are defined by:

$$A(t) = e^{-\gamma t} A_0 + \frac{I}{\gamma}\left(1 - e^{-\gamma t}\right), \qquad L(t) = A_0 + I t - A(t).$$

In the zero-leak limit $\gamma \to 0^+$, these reduce to lossless accumulation $A(t) = A_0 + I t$
and $L(t) = 0$. -/
@[ogmr_def theoryLif 10 lif_semigroup "Exponential Decay Semigroup and LIF Dynamics"]
class ExpSemigroup (α : Type) [F : LinearOrderedField α] where
  decay                      : α → α
  decay_zero                 : decay 𝟘 = 𝟙
  decay_add                  : ∀ x y : α, 𝟘 ≼ x → 𝟘 ≼ y → decay (x ⊞ y) = decay x ⊠ decay y
  decay_pos                  : ∀ x : α, 𝟘 ≼ x → 𝟘 ≺ decay x
  decay_mul_taylor3_le_one   : ∀ x : α, 𝟘 ≼ x → decay x ⊠ expTaylor3 x ≼ 𝟙
  one_sub_decay_mul_taylor3  : ∀ x : α, 𝟘 ≼ x →
    𝟙 ⊟ (decay x ⊠ expTaylor3 x) ≼ (((x ⊠ x) ⊠ (x ⊠ x)) ⊘ natCast 24)

theorem expTaylor3_ge_one_add {x : α} (hx : 𝟘 ≼ x) : (𝟙 ⊞ x) ≼ expTaylor3 x := by
  unfold expTaylor3
  have h2 : 𝟘 ≼ (x ⊠ x) ⊘ natCast 2 := div_nonneg (F.mul_nonneg hx hx) (natCast_succ_pos 1)
  have h3 : 𝟘 ≼ ((x ⊠ x) ⊠ x) ⊘ natCast 6 := div_nonneg (F.mul_nonneg (F.mul_nonneg hx hx) hx) (natCast_succ_pos 5)
  have h12 : 𝟙 ⊞ x ≼ (𝟙 ⊞ x) ⊞ ((x ⊠ x) ⊘ natCast 2) := by
    have := F.add_le_add_left (𝟙 ⊞ x) h2
    rwa [add_zero] at this
  have h123 : (𝟙 ⊞ x) ⊞ ((x ⊠ x) ⊘ natCast 2) ≼ ((𝟙 ⊞ x) ⊞ ((x ⊠ x) ⊘ natCast 2)) ⊞ (((x ⊠ x) ⊠ x) ⊘ natCast 6) := by
    have := F.add_le_add_left ((𝟙 ⊞ x) ⊞ ((x ⊠ x) ⊘ natCast 2)) h3
    rwa [add_zero] at this
  exact F.le_trans h12 h123

theorem expTaylor3_ge_one {x : α} (hx : 𝟘 ≼ x) : (𝟙 : α) ≼ expTaylor3 x := by
  have h1 : (𝟙 : α) ≼ 𝟙 ⊞ x := by
    have := F.add_le_add_left (𝟙 : α) hx
    rwa [add_zero] at this
  exact F.le_trans h1 (expTaylor3_ge_one_add hx)

theorem expTaylor3_gt_one {x : α} (hx : 𝟘 ≺ x) : (𝟙 : α) ≺ expTaylor3 x := by
  have h1 : (𝟙 : α) ≺ 𝟙 ⊞ x := by
    refine ⟨by have := F.add_le_add_left (𝟙 : α) hx.1; rwa [add_zero] at this, ?_⟩
    intro h
    have h0 : 𝟙 ⊞ 𝟘 = 𝟙 ⊞ x := by rw [add_zero]; exact h
    exact hx.2 (add_left_cancel h0)
  exact lt_of_lt_of_le h1 (expTaylor3_ge_one_add hx.1)

theorem expTaylor3_pos {x : α} (hx : 𝟘 ≼ x) : (𝟘 : α) ≺ expTaylor3 x := by
  have hge := expTaylor3_ge_one hx
  exact ⟨F.le_trans zero_le_one hge, fun h0 => zero_lt_one.2 (F.le_antisymm zero_le_one (h0 ▸ hge))⟩

theorem decay_le_one [E : ExpSemigroup α] {x : α} (hx : 𝟘 ≼ x) : E.decay x ≼ 𝟙 := by
  have h1 : E.decay x ≼ E.decay x ⊠ expTaylor3 x := by
    have := mul_le_mul_of_nonneg_left (expTaylor3_ge_one hx) (E.decay_pos x hx).1
    rwa [mul_one] at this
  exact F.le_trans h1 (E.decay_mul_taylor3_le_one x hx)

theorem decay_lt_one [E : ExpSemigroup α] {x : α} (hx : 𝟘 ≺ x) : E.decay x ≺ 𝟙 := by
  have h1 : E.decay x ≺ E.decay x ⊠ expTaylor3 x := by
    have := mul_lt_mul_of_pos_left (expTaylor3_gt_one hx) (E.decay_pos x hx.1)
    rwa [mul_one] at this
  exact lt_of_lt_of_le h1 (E.decay_mul_taylor3_le_one x hx.1)

theorem decay_antitone [E : ExpSemigroup α] {x y : α} (hx : 𝟘 ≼ x) (hxy : x ≼ y) :
    E.decay y ≼ E.decay x := by
  have hd : 𝟘 ≼ y ⊟ x := sub_nonneg_of_le hxy
  have hy : y = x ⊞ (y ⊟ x) := by rw [F.add_comm, sub_add_cancel]
  rw [hy, E.decay_add x (y ⊟ x) hx hd]
  have := mul_le_mul_of_nonneg_left (decay_le_one hd) (E.decay_pos x hx).1
  rwa [mul_one] at this

theorem decay_strictAnti [E : ExpSemigroup α] {x y : α} (hx : 𝟘 ≼ x) (hxy : x ≺ y) :
    E.decay y ≺ E.decay x := by
  have hd : 𝟘 ≺ y ⊟ x := sub_pos_of_lt hxy
  have hy : y = x ⊞ (y ⊟ x) := by rw [F.add_comm, sub_add_cancel]
  rw [hy, E.decay_add x (y ⊟ x) hx hd.1]
  have := mul_lt_mul_of_pos_left (decay_lt_one hd) (E.decay_pos x hx)
  rwa [mul_one] at this

/-- Universal linear lower bound $1 - x \le \text{decay}(x)$ for all $x \ge 0$, derived algebraically
    from the 3rd-order Taylor envelope without any extra axiom. -/
theorem one_sub_le_decay [E : ExpSemigroup α] {x : α} (hx : 𝟘 ≼ x) :
    (𝟙 ⊟ x) ≼ E.decay x := by
  have h2pos : (𝟘 : α) ≺ natCast 2 := natCast_succ_pos 1
  have h3pos : (𝟘 : α) ≺ natCast 3 := natCast_succ_pos 2
  have h4pos : (𝟘 : α) ≺ natCast 4 := natCast_succ_pos 3
  have h6pos : (𝟘 : α) ≺ natCast 6 := natCast_succ_pos 5
  have h8pos : (𝟘 : α) ≺ natCast 8 := natCast_succ_pos 7
  have h24pos : (𝟘 : α) ≺ natCast 24 := natCast_succ_pos 23
  have h2ne : (natCast 2 : α) ≠ 𝟘 := fun h => h2pos.2 h.symm
  have h3ne : (natCast 3 : α) ≠ 𝟘 := fun h => h3pos.2 h.symm
  have h4ne : (natCast 4 : α) ≠ 𝟘 := fun h => h4pos.2 h.symm
  have h6ne : (natCast 6 : α) ≠ 𝟘 := fun h => h6pos.2 h.symm
  have h8ne : (natCast 8 : α) ≠ 𝟘 := fun h => h8pos.2 h.symm
  have h24ne : (natCast 24 : α) ≠ 𝟘 := fun h => h24pos.2 h.symm
  have hx2 : 𝟘 ≼ x ⊠ x := F.mul_nonneg hx hx
  have hx3 : 𝟘 ≼ (x ⊠ x) ⊠ x := F.mul_nonneg hx2 hx
  have hx4 : 𝟘 ≼ (x ⊠ x) ⊠ (x ⊠ x) := F.mul_nonneg hx2 hx2
  let x2 := x ⊠ x
  let x3 := x2 ⊠ x
  let x4 := x2 ⊠ x2
  have hx3_eq : x ⊠ x2 = x3 := F.mul_comm x x2
  have hx4_eq : x ⊠ x3 = x4 := by
    change x ⊠ ((x ⊠ x) ⊠ x) = (x ⊠ x) ⊠ (x ⊠ x)
    rw [F.mul_comm x, F.mul_assoc (x ⊠ x) x x]
  have h24_6 : x3 ⊘ natCast 6 = (x3 ⊠ natCast 4) ⊘ natCast 24 := by
    have h24 : (natCast 24 : α) = natCast 6 ⊠ natCast 4 := natCast_mul 6 4
    rw [h24, mul_div_mul_right _ _ _ h6ne h4ne]
  have h24_3 : x3 ⊘ natCast 3 = (x3 ⊠ natCast 8) ⊘ natCast 24 := by
    have h24 : (natCast 24 : α) = natCast 3 ⊠ natCast 8 := natCast_mul 3 8
    rw [h24, mul_div_mul_right _ _ _ h3ne h8ne]
  have h24_8 : x4 ⊘ natCast 8 = (x4 ⊠ natCast 3) ⊘ natCast 24 := by
    have h24 : (natCast 24 : α) = natCast 8 ⊠ natCast 3 := natCast_mul 8 3
    rw [h24, mul_div_mul_right _ _ _ h8ne h3ne]
  have h24_6x4 : x4 ⊘ natCast 6 = (x4 ⊠ natCast 4) ⊘ natCast 24 := by
    have h24 : (natCast 24 : α) = natCast 6 ⊠ natCast 4 := natCast_mul 6 4
    rw [h24, mul_div_mul_right _ _ _ h6ne h4ne]
  have h24_2x3 : x3 ⊘ natCast 2 = (x3 ⊠ natCast 12) ⊘ natCast 24 := by
    have h12 : (natCast 12 : α) ≠ 𝟘 := fun h => (natCast_succ_pos 11).2 h.symm
    have h24 : (natCast 24 : α) = natCast 2 ⊠ natCast 12 := natCast_mul 2 12
    rw [h24, mul_div_mul_right _ _ _ h2ne h12]
  have hhalf_add : (x2 ⊘ natCast 2) ⊞ (x2 ⊘ natCast 2) = x2 := by
    rw [div_add_div_same]
    have h2eq : (𝟙 : α) ⊞ 𝟙 = natCast 2 := by simp [natCast, F.zero_add]
    have hx2_sum : x2 ⊞ x2 = x2 ⊠ natCast 2 := by
      calc x2 ⊞ x2 = (x2 ⊠ 𝟙) ⊞ (x2 ⊠ 𝟙) := by rw [mul_one]
        _ = x2 ⊠ (𝟙 ⊞ 𝟙) := (F.mul_add x2 𝟙 𝟙).symm
        _ = x2 ⊠ natCast 2 := by rw [h2eq]
    rw [hx2_sum, mul_div_cancel x2 (natCast 2) h2ne]
  have h6_3_2 : (x3 ⊘ natCast 6) ⊞ (x3 ⊘ natCast 3) = x3 ⊘ natCast 2 := by
    rw [h24_6, h24_3, h24_2x3, div_add_div_same, ← F.mul_add, ← natCast_add]
  have h8_24_6 : (x4 ⊘ natCast 8) ⊞ (x4 ⊘ natCast 24) = x4 ⊘ natCast 6 := by
    rw [h24_8, h24_6x4, div_add_div_same]
    have hx4_1 : x4 = x4 ⊠ natCast 1 := by simp [natCast, F.zero_add, mul_one]
    conv => lhs; arg 1; arg 2; rw [hx4_1]
    rw [← F.mul_add, ← natCast_add]
  have hmul_div : ∀ a b : α, x ⊠ (a ⊘ b) = (x ⊠ a) ⊘ b := fun a b => by
    unfold fdiv; rw [← F.mul_assoc]
  have hid : ((𝟙 ⊟ x) ⊠ expTaylor3 x) ⊞ ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ (x4 ⊘ natCast 8)) =
             𝟙 ⊟ (x4 ⊘ natCast 24) := by
    have hstep1 : (𝟙 ⊟ x) ⊠ expTaylor3 x = expTaylor3 x ⊟ (x ⊠ expTaylor3 x) := by
      rw [sub_mul, F.one_mul]
    rw [hstep1]
    have hadd_eq : (expTaylor3 x ⊟ (x ⊠ expTaylor3 x)) ⊞ ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ (x4 ⊘ natCast 8)) ⊞
                   ((x ⊠ expTaylor3 x) ⊞ (x4 ⊘ natCast 24)) =
                   (𝟙 ⊟ (x4 ⊘ natCast 24)) ⊞ ((x ⊠ expTaylor3 x) ⊞ (x4 ⊘ natCast 24)) := by
      have hrhs : (𝟙 ⊟ (x4 ⊘ natCast 24)) ⊞ ((x ⊠ expTaylor3 x) ⊞ (x4 ⊘ natCast 24)) =
                  𝟙 ⊞ (x ⊠ expTaylor3 x) := by
        rw [F.add_comm (x ⊠ expTaylor3 x), ← F.add_assoc, sub_add_cancel]
      have hlhs : (expTaylor3 x ⊟ (x ⊠ expTaylor3 x)) ⊞ ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ (x4 ⊘ natCast 8)) ⊞
                  ((x ⊠ expTaylor3 x) ⊞ (x4 ⊘ natCast 24)) =
                  expTaylor3 x ⊞ ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ ((x4 ⊘ natCast 8) ⊞ (x4 ⊘ natCast 24))) := by
        calc (expTaylor3 x ⊟ (x ⊠ expTaylor3 x)) ⊞ ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ (x4 ⊘ natCast 8)) ⊞
             ((x ⊠ expTaylor3 x) ⊞ (x4 ⊘ natCast 24))
            = ((expTaylor3 x ⊟ (x ⊠ expTaylor3 x)) ⊞ (x ⊠ expTaylor3 x)) ⊞
              (((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ (x4 ⊘ natCast 8)) ⊞ (x4 ⊘ natCast 24)) := by
                rw [F.add_assoc (expTaylor3 x ⊟ (x ⊠ expTaylor3 x)),
                    ← F.add_assoc ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ (x4 ⊘ natCast 8)) (x ⊠ expTaylor3 x),
                    F.add_comm ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ (x4 ⊘ natCast 8)) (x ⊠ expTaylor3 x),
                    F.add_assoc (x ⊠ expTaylor3 x), ← F.add_assoc (expTaylor3 x ⊟ (x ⊠ expTaylor3 x))]
          _ = expTaylor3 x ⊞ ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ ((x4 ⊘ natCast 8) ⊞ (x4 ⊘ natCast 24))) := by
                rw [sub_add_cancel, F.add_assoc ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3))]
      rw [hlhs, hrhs, h8_24_6]
      unfold expTaylor3
      rw [F.mul_add, F.mul_add, F.mul_add, mul_one, hmul_div, hmul_div, hx3_eq, hx4_eq]
      change (((𝟙 ⊞ x) ⊞ (x2 ⊘ natCast 2)) ⊞ (x3 ⊘ natCast 6)) ⊞ (((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3)) ⊞ (x4 ⊘ natCast 6)) =
             𝟙 ⊞ (((x ⊞ x2) ⊞ (x3 ⊘ natCast 2)) ⊞ (x4 ⊘ natCast 6))
      calc (((𝟙 ⊞ x) ⊞ (x2 ⊘ natCast 2)) ⊞ (x3 ⊘ natCast 6)) ⊞ (((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3)) ⊞ (x4 ⊘ natCast 6))
          = ((((𝟙 ⊞ x) ⊞ (x2 ⊘ natCast 2)) ⊞ (x3 ⊘ natCast 6)) ⊞ ((x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3))) ⊞ (x4 ⊘ natCast 6) :=
              (F.add_assoc _ _ _).symm
        _ = (((𝟙 ⊞ x) ⊞ ((x2 ⊘ natCast 2) ⊞ (x2 ⊘ natCast 2))) ⊞ ((x3 ⊘ natCast 6) ⊞ (x3 ⊘ natCast 3))) ⊞ (x4 ⊘ natCast 6) := by
              congr 1
              rw [F.add_assoc ((𝟙 ⊞ x) ⊞ (x2 ⊘ natCast 2)),
                  ← F.add_assoc (x3 ⊘ natCast 6) (x2 ⊘ natCast 2) (x3 ⊘ natCast 3),
                  F.add_comm (x3 ⊘ natCast 6) (x2 ⊘ natCast 2),
                  F.add_assoc (x2 ⊘ natCast 2) (x3 ⊘ natCast 6) (x3 ⊘ natCast 3),
                  ← F.add_assoc ((𝟙 ⊞ x) ⊞ (x2 ⊘ natCast 2)) (x2 ⊘ natCast 2),
                  F.add_assoc (𝟙 ⊞ x) (x2 ⊘ natCast 2) (x2 ⊘ natCast 2)]
        _ = (((𝟙 ⊞ x) ⊞ x2) ⊞ (x3 ⊘ natCast 2)) ⊞ (x4 ⊘ natCast 6) := by rw [hhalf_add, h6_3_2]
        _ = 𝟙 ⊞ (((x ⊞ x2) ⊞ (x3 ⊘ natCast 2)) ⊞ (x4 ⊘ natCast 6)) := by
              rw [F.add_assoc 𝟙 x x2, F.add_assoc 𝟙 (x ⊞ x2), F.add_assoc 𝟙 ((x ⊞ x2) ⊞ (x3 ⊘ natCast 2))]
    rw [F.add_comm _ ((x ⊠ expTaylor3 x) ⊞ (x4 ⊘ natCast 24)), F.add_comm (𝟙 ⊟ (x4 ⊘ natCast 24))] at hadd_eq
    exact add_left_cancel hadd_eq
  have hq_nn : 𝟘 ≼ (x2 ⊘ natCast 2) ⊞ (x3 ⊘ natCast 3) ⊞ (x4 ⊘ natCast 8) := by
    have h1 := add_le_add (div_nonneg hx2 h2pos) (div_nonneg hx3 h3pos)
    rw [F.zero_add] at h1
    have h2 := add_le_add h1 (div_nonneg hx4 h8pos)
    rwa [F.zero_add] at h2
  have hle_rhs : (𝟙 ⊟ x) ⊠ expTaylor3 x ≼ 𝟙 ⊟ (x4 ⊘ natCast 24) := by
    rw [← hid]
    have := F.add_le_add_left ((𝟙 ⊟ x) ⊠ expTaylor3 x) hq_nn
    rwa [add_zero] at this
  have hdec_ge : 𝟙 ⊟ (x4 ⊘ natCast 24) ≼ E.decay x ⊠ expTaylor3 x := by
    have h0 := sub_le_sub_left (𝟙 : α) (E.one_sub_decay_mul_taylor3 x hx)
    have h1 : (𝟙 : α) ⊟ (𝟙 ⊟ (E.decay x ⊠ expTaylor3 x)) = E.decay x ⊠ expTaylor3 x := by
      have ha : ((𝟙 : α) ⊟ (𝟙 ⊟ (E.decay x ⊠ expTaylor3 x))) ⊞ (𝟙 ⊟ (E.decay x ⊠ expTaylor3 x)) =
                (E.decay x ⊠ expTaylor3 x) ⊞ (𝟙 ⊟ (E.decay x ⊠ expTaylor3 x)) := by
        rw [sub_add_cancel, F.add_comm (E.decay x ⊠ expTaylor3 x), sub_add_cancel]
      rw [F.add_comm _ (𝟙 ⊟ (E.decay x ⊠ expTaylor3 x)), F.add_comm (E.decay x ⊠ expTaylor3 x)] at ha
      exact add_left_cancel ha
    rwa [h1] at h0
  exact le_of_mul_le_mul_right (F.le_trans hle_rhs hdec_ge) (expTaylor3_pos hx)

theorem add_right_cancel {a b c : α} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact add_left_cancel h

theorem sub_sub_cancel_left (a b : α) : a ⊟ (a ⊟ b) = b := by
  apply add_right_cancel (c := a ⊟ b)
  rw [sub_add_cancel, F.add_comm b (a ⊟ b), sub_add_cancel]

theorem div_mul_comm (a b c : α) : (a ⊘ b) ⊠ c = a ⊠ (c ⊘ b) := by
  unfold fdiv
  rw [F.mul_assoc, F.mul_comm (F.inv b) c, ← F.mul_assoc]

theorem inv_mul_rev {a b : α} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) :
    F.inv (a ⊠ b) = F.inv b ⊠ F.inv a := by
  have hab : a ⊠ b ≠ 𝟘 := fun h => by
    have h0 := congrArg (· ⊠ F.inv b) h
    rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one, zero_mul] at h0
    exact ha h0
  have h1 : (a ⊠ b) ⊠ (F.inv b ⊠ F.inv a) = 𝟙 := by
    rw [F.mul_assoc a b (F.inv b ⊠ F.inv a), ← F.mul_assoc b (F.inv b) (F.inv a),
        F.mul_inv_cancel b hb, F.one_mul, F.mul_inv_cancel a ha]
  have h2 : (a ⊠ b) ⊠ F.inv (a ⊠ b) = (a ⊠ b) ⊠ (F.inv b ⊠ F.inv a) := by
    rw [F.mul_inv_cancel _ hab, h1]
  have h3 := congrArg (F.inv (a ⊠ b) ⊠ ·) h2
  rw [← F.mul_assoc (F.inv (a ⊠ b)) (a ⊠ b), ← F.mul_assoc (F.inv (a ⊠ b)) (a ⊠ b),
      F.mul_comm (F.inv (a ⊠ b)) (a ⊠ b), F.mul_inv_cancel _ hab, F.one_mul, F.one_mul] at h3
  exact h3

end FieldLemmas

/-- Soundness & Non-Vacuity Witness: Built-in exact `Rat` satisfies ALL `LinearOrderedField` axioms! -/
instance : LinearOrderedField Rat where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  inv := Rat.inv
  neg := (- ·)
  le := (· ≤ ·)
  decLe := inferInstance
  decEq := inferInstance
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  mul_inv_cancel := Rat.mul_inv_cancel
  zero_ne_one := by decide
  le_refl := fun _ => Rat.le_refl
  le_trans := fun h1 h2 => Rat.le_trans h1 h2
  le_antisymm := fun h1 h2 => Rat.le_antisymm h1 h2
  le_total := fun _ _ => Rat.le_total
  add_le_add_left := fun c h => (Rat.add_le_add_left (c := c)).mpr h
  mul_nonneg := fun h1 h2 => Rat.mul_nonneg h1 h2

/-! ## Shared `Rat` & Generic `foldl` Algebraic Helpers (Single Source of Truth) -/

theorem rat_lt_of_fpos {a b : Rat} (h : a ≺ b) : a < b :=
  Rat.lt_iff_le_and_ne.mpr ⟨h.1, h.2⟩

theorem rat_fpos_of_lt {a b : Rat} (h : a < b) : a ≺ b :=
  ⟨Rat.le_of_lt h, Rat.ne_of_lt h⟩

theorem rat_lt_of_le_ne {a b : Rat} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  Rat.lt_iff_le_and_ne.mpr ⟨hle, hne⟩

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_fpos (OGMR.lt_trans (α := Rat) (rat_fpos_of_lt h1) (rat_fpos_of_lt h2))

theorem rat_mul_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) : (0 : Rat) < a * b :=
  rat_lt_of_fpos (OGMR.mul_pos (α := Rat) (rat_fpos_of_lt ha) (rat_fpos_of_lt hb))

theorem rat_div_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) : (0 : Rat) < a / b :=
  rat_lt_of_fpos (OGMR.div_pos (α := Rat) (rat_fpos_of_lt ha) (rat_fpos_of_lt hb))

theorem rat_mul_lt_mul_iff_left {lam a b : Rat} (hlam : (0 : Rat) < lam) :
    (lam * a < lam * b) ↔ (a < b) := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · have hle : b ≤ a := Rat.not_lt.mp hab
      have hmle : lam * b ≤ lam * a := mul_le_mul_of_nonneg_left (α := Rat) hle (Rat.le_of_lt hlam)
      exact False.elim (Rat.not_lt.mpr hmle h)
  · intro h
    have hpos : a ≺ b := rat_fpos_of_lt h
    have hlpos : (0 : Rat) ≺ lam := rat_fpos_of_lt hlam
    have hmul := OGMR.mul_lt_mul_of_pos_right (α := Rat) hpos hlpos
    change a * lam ≺ b * lam at hmul
    rw [Rat.mul_comm a lam, Rat.mul_comm b lam] at hmul
    exact rat_lt_of_fpos hmul

theorem foldl_preserves {α β : Type} (P : α → Prop) (f : α → β → α)
    (hstep : ∀ acc b, P acc → P (f acc b)) :
    ∀ (l : List β) (init : α), P init → P (l.foldl f init) := by
  intro l; induction l with
  | nil => intro _ h; exact h
  | cons b bs ih => intro init h; exact ih (f init b) (hstep init b h)

theorem foldl_add_shift_fn {β : Type} (g : β → Rat) :
    ∀ (l : List β) (init : Rat),
      l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
  intro l; induction l with
  | nil => intro init; simp [Rat.add_zero]
  | cons x xs ih =>
    intro init; simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + g x), ih (g x), Rat.add_assoc]

theorem foldl_add_append_fn {β : Type} (g : β → Rat) (l1 l2 : List β) :
    (l1 ++ l2).foldl (fun acc x => acc + g x) 0 =
      l1.foldl (fun acc x => acc + g x) 0 + l2.foldl (fun acc x => acc + g x) 0 := by
  rw [List.foldl_append, foldl_add_shift_fn]

theorem foldl_add_nonneg_fn {β : Type} (g : β → Rat) :
    ∀ (l : List β) (init : Rat), (0 : Rat) ≤ init → (∀ x ∈ l, (0 : Rat) ≤ g x) →
      (0 : Rat) ≤ l.foldl (fun acc x => acc + g x) init := by
  intro l; induction l with
  | nil => intro _ hi _; exact hi
  | cons x xs ih =>
    intro init hi hnn
    simp only [List.foldl_cons]
    exact ih (init + g x) (Rat.add_nonneg hi (hnn x (List.Mem.head _)))
      (fun y hy => hnn y (List.Mem.tail _ hy))

end OGMR
