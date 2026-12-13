import OGMR.Channel

/-!
  # OGMR.Ledger — Theorem 3: Global Open-System Measure Ledger Conservation

  Proves `inflow + convIn = absorbed + held + unhandled + convOut` across arbitrary
  sequences of atomic open-system transitions, and supplies reusable ledger-update
  combinators for the executable Core engine.
-/

namespace OGMR
open scoped FieldOps

structure MeasureLedger (α : Type) where
  inflow    : α
  convIn    : α
  convOut   : α
  absorbed  : α
  held      : α
  unhandled : α
  deriving DecidableEq, Repr

section LedgerTheorems

variable {α : Type} [F : LinearOrderedField α]

def LedgerBalanced (L : MeasureLedger α) : Prop :=
  L.inflow ⊞ L.convIn = ((L.absorbed ⊞ L.held) ⊞ L.unhandled) ⊞ L.convOut

def zeroLedger : MeasureLedger α :=
  { inflow := 𝟘, convIn := 𝟘, convOut := 𝟘, absorbed := 𝟘, held := 𝟘, unhandled := 𝟘 }

theorem zeroLedger_balanced : LedgerBalanced (zeroLedger (α := α)) := by
  simp [LedgerBalanced, zeroLedger, F.zero_add]

theorem add4_append_right (A H U C d : α) :
    (((A ⊞ H) ⊞ U) ⊞ C) ⊞ d = ((A ⊞ (H ⊞ d)) ⊞ U) ⊞ C := by
  calc (((A ⊞ H) ⊞ U) ⊞ C) ⊞ d
      = ((A ⊞ H) ⊞ U) ⊞ (d ⊞ C) := by rw [F.add_assoc, F.add_comm C d]
    _ = (((A ⊞ H) ⊞ U) ⊞ d) ⊞ C := by rw [← F.add_assoc]
    _ = ((A ⊞ H) ⊞ (d ⊞ U)) ⊞ C := by rw [F.add_assoc (A ⊞ H), F.add_comm U d]
    _ = (((A ⊞ H) ⊞ d) ⊞ U) ⊞ C := by rw [← F.add_assoc (A ⊞ H) d U]
    _ = ((A ⊞ (H ⊞ d)) ⊞ U) ⊞ C := by rw [F.add_assoc A H d]

theorem add4_split_xy (A H U C X Y : α) :
    ((A ⊞ (H ⊞ (X ⊞ Y))) ⊞ U) ⊞ C = ((A ⊞ H) ⊞ (U ⊞ X)) ⊞ (C ⊞ Y) := by
  calc ((A ⊞ (H ⊞ (X ⊞ Y))) ⊞ U) ⊞ C
      = (((A ⊞ H) ⊞ (X ⊞ Y)) ⊞ U) ⊞ C := by rw [← F.add_assoc A H (X ⊞ Y)]
    _ = ((A ⊞ H) ⊞ ((X ⊞ Y) ⊞ U)) ⊞ C := by rw [F.add_assoc (A ⊞ H)]
    _ = ((A ⊞ H) ⊞ (X ⊞ (U ⊞ Y))) ⊞ C := by rw [F.add_assoc X Y U, F.add_comm Y U]
    _ = ((A ⊞ H) ⊞ ((U ⊞ X) ⊞ Y)) ⊞ C := by rw [← F.add_assoc X U Y, F.add_comm X U]
    _ = (((A ⊞ H) ⊞ (U ⊞ X)) ⊞ Y) ⊞ C := by rw [← F.add_assoc (A ⊞ H) (U ⊞ X) Y]
    _ = ((A ⊞ H) ⊞ (U ⊞ X)) ⊞ (C ⊞ Y) := by rw [F.add_assoc, F.add_comm Y C]

theorem add3_distribute (A H U c R unh : α) :
    (A ⊞ (H ⊞ ((c ⊞ R) ⊞ unh))) ⊞ U = ((A ⊞ c) ⊞ (H ⊞ R)) ⊞ (U ⊞ unh) := by
  have hsub : A ⊞ (H ⊞ (c ⊞ R)) = (A ⊞ c) ⊞ (H ⊞ R) := by
    calc A ⊞ (H ⊞ (c ⊞ R))
        = A ⊞ ((H ⊞ c) ⊞ R) := by rw [← F.add_assoc H]
      _ = A ⊞ ((c ⊞ H) ⊞ R) := by rw [F.add_comm H c]
      _ = A ⊞ (c ⊞ (H ⊞ R)) := by rw [F.add_assoc c H R]
      _ = (A ⊞ c) ⊞ (H ⊞ R) := by rw [← F.add_assoc A c]
  calc (A ⊞ (H ⊞ ((c ⊞ R) ⊞ unh))) ⊞ U
      = (A ⊞ ((H ⊞ (c ⊞ R)) ⊞ unh)) ⊞ U := by rw [← F.add_assoc H]
    _ = ((A ⊞ (H ⊞ (c ⊞ R))) ⊞ unh) ⊞ U := by rw [← F.add_assoc A]
    _ = (A ⊞ (H ⊞ (c ⊞ R))) ⊞ (U ⊞ unh) := by rw [F.add_assoc, F.add_comm unh U]
    _ = ((A ⊞ c) ⊞ (H ⊞ R)) ⊞ (U ⊞ unh) := by rw [hsub]

/-- Atomic ledger transitions preserving exact open-system conservation. -/
def ledgerInflow {n : Nat} (ledgers : Fin n → MeasureLedger α) (m0 : Fin n) (s : α) :
    Fin n → MeasureLedger α :=
  fun m => if m = m0 then
    { ledgers m with inflow := (ledgers m).inflow ⊞ s, held := (ledgers m).held ⊞ s }
  else ledgers m

def ledgerUnhandled {n : Nat} (ledgers : Fin n → MeasureLedger α) (m0 : Fin n) (delta : α) :
    Fin n → MeasureLedger α :=
  fun m => if m = m0 then
    { ledgers m with held := (ledgers m).held ⊟ delta, unhandled := (ledgers m).unhandled ⊞ delta }
  else ledgers m

def ledgerConvertHop {n : Nat} (ledgers : Fin n → MeasureLedger α) (u v : Fin n) (rate loss mu : α) :
    Fin n → MeasureLedger α :=
  fun m =>
    let L := ledgers m
    let L1 := if m = u then
      { L with held := L.held ⊟ mu
             , convOut := L.convOut ⊞ ((𝟙 ⊟ loss) ⊠ mu)
             , unhandled := L.unhandled ⊞ (loss ⊠ mu) }
    else L
    if m = v then
      { L1 with convIn := L1.convIn ⊞ (rate ⊠ mu), held := L1.held ⊞ (rate ⊠ mu) }
    else L1

def ledgerWorldSettle {n : Nat} (ledgers : Fin n → MeasureLedger α) (m0 : Fin n)
    (Q consumed kept unh : α) : Fin n → MeasureLedger α :=
  fun m => if m = m0 then
    { ledgers m with held := ((ledgers m).held ⊟ Q) ⊞ kept
                   , absorbed := (ledgers m).absorbed ⊞ consumed
                   , unhandled := (ledgers m).unhandled ⊞ unh }
  else ledgers m

theorem ledgerInflow_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (hbal : ∀ m, LedgerBalanced (ledgers m)) (m0 : Fin n) (s : α) :
    ∀ m, LedgerBalanced (ledgerInflow ledgers m0 s m) := by
  intro m
  have hm := hbal m
  unfold ledgerInflow LedgerBalanced at hm ⊢
  split
  · calc (ledgers m).inflow ⊞ s ⊞ (ledgers m).convIn
        = ((ledgers m).inflow ⊞ (ledgers m).convIn) ⊞ s := by
            rw [F.add_assoc, F.add_comm s, ← F.add_assoc]
      _ = ((((ledgers m).absorbed ⊞ (ledgers m).held) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut) ⊞ s := by
            rw [hm]
      _ = (((ledgers m).absorbed ⊞ ((ledgers m).held ⊞ s)) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut :=
            add4_append_right _ _ _ _ _
  · exact hm

theorem ledgerUnhandled_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (hbal : ∀ m, LedgerBalanced (ledgers m)) (m0 : Fin n) (delta : α) :
    ∀ m, LedgerBalanced (ledgerUnhandled ledgers m0 delta m) := by
  intro m
  have hm := hbal m
  unfold ledgerUnhandled LedgerBalanced at hm ⊢
  split
  · rw [hm]
    calc ((((ledgers m).absorbed ⊞ (ledgers m).held) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut)
        = ((((ledgers m).absorbed ⊞ (((ledgers m).held ⊟ delta) ⊞ delta)) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut) := by
            rw [sub_add_cancel]
      _ = ((((ledgers m).absorbed ⊞ ((ledgers m).held ⊟ delta)) ⊞ ((ledgers m).unhandled ⊞ delta)) ⊞ (ledgers m).convOut) := by
            rw [← F.add_assoc (ledgers m).absorbed,
                F.add_assoc ((ledgers m).absorbed ⊞ ((ledgers m).held ⊟ delta)) delta (ledgers m).unhandled,
                F.add_comm delta (ledgers m).unhandled]
  · exact hm

theorem ledgerConvertHop_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (hbal : ∀ m, LedgerBalanced (ledgers m)) (u v : Fin n) (rate loss mu : α) :
    ∀ m, LedgerBalanced (ledgerConvertHop ledgers u v rate loss mu m) := by
  intro m
  have hm := hbal m
  unfold ledgerConvertHop
  let L1 : MeasureLedger α := if m = u then
      { ledgers m with held := (ledgers m).held ⊟ mu
                     , convOut := (ledgers m).convOut ⊞ ((𝟙 ⊟ loss) ⊠ mu)
                     , unhandled := (ledgers m).unhandled ⊞ (loss ⊠ mu) }
    else ledgers m
  have hstep1 : LedgerBalanced L1 := by
    dsimp only [L1]
    split
    · unfold LedgerBalanced at hm ⊢
      rw [hm]
      have hmu_split : (loss ⊠ mu) ⊞ ((𝟙 ⊟ loss) ⊠ mu) = mu := by
        rw [← add_mul, F.add_comm loss, sub_add_cancel, F.one_mul]
      calc ((((ledgers m).absorbed ⊞ (ledgers m).held) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut)
          = ((((ledgers m).absorbed ⊞ (((ledgers m).held ⊟ mu) ⊞ mu)) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut) := by
              rw [sub_add_cancel]
        _ = ((((ledgers m).absorbed ⊞ (((ledgers m).held ⊟ mu) ⊞ ((loss ⊠ mu) ⊞ ((𝟙 ⊟ loss) ⊠ mu)))) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut) := by
              rw [hmu_split]
        _ = ((((ledgers m).absorbed ⊞ ((ledgers m).held ⊟ mu)) ⊞ ((ledgers m).unhandled ⊞ (loss ⊠ mu))) ⊞ ((ledgers m).convOut ⊞ ((𝟙 ⊟ loss) ⊠ mu))) :=
              add4_split_xy _ _ _ _ _ _
    · exact hm
  change LedgerBalanced (if m = v then
      { L1 with convIn := L1.convIn ⊞ (rate ⊠ mu), held := L1.held ⊞ (rate ⊠ mu) }
    else L1)
  split
  · unfold LedgerBalanced at hstep1 ⊢
    calc L1.inflow ⊞ (L1.convIn ⊞ (rate ⊠ mu))
        = (L1.inflow ⊞ L1.convIn) ⊞ (rate ⊠ mu) := (F.add_assoc _ _ _).symm
      _ = (((L1.absorbed ⊞ L1.held) ⊞ L1.unhandled) ⊞ L1.convOut) ⊞ (rate ⊠ mu) := by rw [hstep1]
      _ = ((L1.absorbed ⊞ (L1.held ⊞ (rate ⊠ mu))) ⊞ L1.unhandled) ⊞ L1.convOut :=
            add4_append_right _ _ _ _ _
  · exact hstep1

theorem ledgerWorldSettle_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (hbal : ∀ m, LedgerBalanced (ledgers m)) (m0 : Fin n) (Q consumed kept unh : α)
    (hQ : (consumed ⊞ kept) ⊞ unh = Q) :
    ∀ m, LedgerBalanced (ledgerWorldSettle ledgers m0 Q consumed kept unh m) := by
  intro m
  have hm := hbal m
  unfold ledgerWorldSettle LedgerBalanced at hm ⊢
  split
  · rw [hm]
    calc ((((ledgers m).absorbed ⊞ (ledgers m).held) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut)
        = ((((ledgers m).absorbed ⊞ (((ledgers m).held ⊟ Q) ⊞ Q)) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut) := by
            rw [sub_add_cancel]
      _ = ((((ledgers m).absorbed ⊞ (((ledgers m).held ⊟ Q) ⊞ ((consumed ⊞ kept) ⊞ unh))) ⊞ (ledgers m).unhandled) ⊞ (ledgers m).convOut) := by
            rw [hQ]
      _ = ((((ledgers m).absorbed ⊞ consumed) ⊞ (((ledgers m).held ⊟ Q) ⊞ kept)) ⊞ ((ledgers m).unhandled ⊞ unh)) ⊞ (ledgers m).convOut := by
            rw [add3_distribute]
  · exact hm

end LedgerTheorems
end OGMR
