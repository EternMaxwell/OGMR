import Init.Data.Rat

/-!
  # OGMR.Field — Linearly Ordered Field Typeclass & Built-in `Rat` Soundness Witness

  Zero external dependencies, zero `sorry`, zero extra axioms.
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

theorem le_of_mul_le_mul_right {a b c : α} (h : (a ⊠ c) ≼ (b ⊠ c)) (hc : 𝟘 ≺ c) : a ≼ b := by
  have hc0 : c ≠ 𝟘 := fun he => hc.2 he.symm
  have hinv := inv_pos hc
  have h1 := mul_le_mul_of_nonneg_right h hinv.1
  rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel c hc0, mul_one, mul_one] at h1
  exact h1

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

end OGMR
