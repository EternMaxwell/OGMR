import OGMR.Theory.Boundary
import OGMR.Spec.Attr

/-!
  # OGMR.Ledger — Theorem 3: Global Open-System Measure Ledger Conservation

  Proves `inflow + convIn = absorbed + held + unhandled + cancelled + convOut` across arbitrary
  sequences of atomic open-system transitions. The instantaneous held quantity `held`
  is derived directly from the physical state (never duplicated as a mutable ledger column),
  so accounting drift between logical ledger columns and physical buffers is impossible by construction.
-/

namespace OGMR
open scoped FieldOps

/-- For every measure $m$ in a compiled Lexicon, the runtime maintains six cumulative
non-negative boundary and conversion columns (`inflow`, `convIn`, `convOut`, `absorbed`,
`unhandled`, and `cancelled`). The instantaneous held quantity (`held`) is computed directly as
the sum of measure residing in node accumulators, finite-bandwidth internal pipes, open output
channel buffers, and in-flight tokens:

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{cancelled}(m) + \text{convOut}(m)$$

Each Execution is parameterized by three abstract runtime configuration parameters:

- `StepMode` (`FIXED` or `EXACT_SUBSTEP`): selects whether LIF accumulation and decay evaluate
  once across the tick (`FIXED`) or advance chronologically across intra-step threshold crossings
  and continuous active-interval boundaries (`EXACT_SUBSTEP`).
- `quantumEpsilon` ($\varepsilon \ge 0$): a dimensionless relative dust-cutoff ratio used to flush
  sub-threshold cycle fragments (after at least $|V|$ zero-latency hops) and dead-upstream
  subthreshold LIF residues below $\varepsilon$ times their reference scale.
- `maxActivationsPerStep`: a per-tick activation-fuel bound capping synchronous cascade and
  Stage 2 dispatches; exhausting this fuel while work remains pauses the tick safely and emits
  the `ACTIVATION_LIMIT_HIT` diagnostic via `diagnostic` without breaking conservation. -/
@[ogmr_def runtimeLifecycle 10 lifecycle_ledger "Open-System Conservation Ledger and Execution Invariant"]
structure MeasureLedger (α : Type) where
  inflow    : α
  convIn    : α
  convOut   : α
  absorbed  : α
  unhandled : α
  cancelled : α
  deriving DecidableEq, Repr

section LedgerTheorems

variable {α : Type} [F : LinearOrderedField α]

def LedgerBalanced (L : MeasureLedger α) (held : α) : Prop :=
  L.inflow ⊞ L.convIn = (((L.absorbed ⊞ held) ⊞ L.unhandled) ⊞ L.cancelled) ⊞ L.convOut

def zeroLedger : MeasureLedger α :=
  { inflow := 𝟘, convIn := 𝟘, convOut := 𝟘, absorbed := 𝟘, unhandled := 𝟘, cancelled := 𝟘 }

theorem zeroLedger_balanced : LedgerBalanced (zeroLedger (α := α)) 𝟘 := by
  simp [LedgerBalanced, zeroLedger, F.zero_add]

theorem add4_append_right (A H U C d : α) :
    (((A ⊞ H) ⊞ U) ⊞ C) ⊞ d = ((A ⊞ (H ⊞ d)) ⊞ U) ⊞ C := by
  calc (((A ⊞ H) ⊞ U) ⊞ C) ⊞ d
      = ((A ⊞ H) ⊞ U) ⊞ (d ⊞ C) := by rw [F.add_assoc, F.add_comm C d]
    _ = (((A ⊞ H) ⊞ U) ⊞ d) ⊞ C := by rw [← F.add_assoc]
    _ = ((A ⊞ H) ⊞ (d ⊞ U)) ⊞ C := by rw [F.add_assoc (A ⊞ H), F.add_comm U d]
    _ = (((A ⊞ H) ⊞ d) ⊞ U) ⊞ C := by rw [← F.add_assoc (A ⊞ H) d U]
    _ = ((A ⊞ (H ⊞ d)) ⊞ U) ⊞ C := by rw [F.add_assoc A H d]

theorem add5_append_right (A H U K C d : α) :
    ((((A ⊞ H) ⊞ U) ⊞ K) ⊞ C) ⊞ d = (((A ⊞ (H ⊞ d)) ⊞ U) ⊞ K) ⊞ C := by
  calc ((((A ⊞ H) ⊞ U) ⊞ K) ⊞ C) ⊞ d
      = (((A ⊞ H) ⊞ U) ⊞ K) ⊞ (d ⊞ C) := by rw [F.add_assoc (((A ⊞ H) ⊞ U) ⊞ K) C d, F.add_comm C d]
    _ = ((((A ⊞ H) ⊞ U) ⊞ K) ⊞ d) ⊞ C := by rw [← F.add_assoc (((A ⊞ H) ⊞ U) ⊞ K) d C]
    _ = (((A ⊞ (H ⊞ d)) ⊞ U) ⊞ K) ⊞ C := by rw [add4_append_right A H U K d]

theorem add4_split_xy (A H U C X Y : α) :
    ((A ⊞ (H ⊞ (X ⊞ Y))) ⊞ U) ⊞ C = ((A ⊞ H) ⊞ (U ⊞ X)) ⊞ (C ⊞ Y) := by
  calc ((A ⊞ (H ⊞ (X ⊞ Y))) ⊞ U) ⊞ C
      = (((A ⊞ H) ⊞ (X ⊞ Y)) ⊞ U) ⊞ C := by rw [← F.add_assoc A H (X ⊞ Y)]
    _ = ((A ⊞ H) ⊞ ((X ⊞ Y) ⊞ U)) ⊞ C := by rw [F.add_assoc (A ⊞ H)]
    _ = ((A ⊞ H) ⊞ (X ⊞ (U ⊞ Y))) ⊞ C := by rw [F.add_assoc X Y U, F.add_comm Y U]
    _ = ((A ⊞ H) ⊞ ((U ⊞ X) ⊞ Y)) ⊞ C := by rw [← F.add_assoc X U Y, F.add_comm X U]
    _ = (((A ⊞ H) ⊞ (U ⊞ X)) ⊞ Y) ⊞ C := by rw [← F.add_assoc (A ⊞ H) (U ⊞ X) Y]
    _ = ((A ⊞ H) ⊞ (U ⊞ X)) ⊞ (C ⊞ Y) := by rw [F.add_assoc, F.add_comm Y C]

theorem add5_split_xy (A H U K C X Y : α) :
    (((A ⊞ (H ⊞ (X ⊞ Y))) ⊞ U) ⊞ K) ⊞ C = (((A ⊞ H) ⊞ (U ⊞ X)) ⊞ K) ⊞ (C ⊞ Y) := by
  calc (((A ⊞ (H ⊞ (X ⊞ Y))) ⊞ U) ⊞ K) ⊞ C
      = (((A ⊞ H) ⊞ (U ⊞ X)) ⊞ (K ⊞ Y)) ⊞ C := by rw [add4_split_xy A H U K X Y]
    _ = ((((A ⊞ H) ⊞ (U ⊞ X)) ⊞ K) ⊞ Y) ⊞ C := by rw [← F.add_assoc ((A ⊞ H) ⊞ (U ⊞ X)) K Y]
    _ = (((A ⊞ H) ⊞ (U ⊞ X)) ⊞ K) ⊞ (C ⊞ Y) := by rw [F.add_assoc (((A ⊞ H) ⊞ (U ⊞ X)) ⊞ K) Y C, F.add_comm Y C]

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
    { ledgers m with inflow := (ledgers m).inflow ⊞ s }
  else ledgers m

def ledgerUnhandled {n : Nat} (ledgers : Fin n → MeasureLedger α) (m0 : Fin n) (delta : α) :
    Fin n → MeasureLedger α :=
  fun m => if m = m0 then
    { ledgers m with unhandled := (ledgers m).unhandled ⊞ delta }
  else ledgers m

def ledgerCancel {n : Nat} (ledgers : Fin n → MeasureLedger α) (m0 : Fin n) (delta : α) :
    Fin n → MeasureLedger α :=
  fun m => if m = m0 then
    { ledgers m with cancelled := (ledgers m).cancelled ⊞ delta }
  else ledgers m

def ledgerConvertHop {n : Nat} (ledgers : Fin n → MeasureLedger α) (u v : Fin n) (rate loss mu : α) :
    Fin n → MeasureLedger α :=
  fun m =>
    let L := ledgers m
    let L1 := if m = u then
      { L with convOut := L.convOut ⊞ ((𝟙 ⊟ loss) ⊠ mu)
             , unhandled := L.unhandled ⊞ (loss ⊠ mu) }
    else L
    if m = v then
      { L1 with convIn := L1.convIn ⊞ (rate ⊠ mu) }
    else L1

def ledgerWorldSettle {n : Nat} (ledgers : Fin n → MeasureLedger α) (m0 : Fin n)
    (consumed unh : α) : Fin n → MeasureLedger α :=
  fun m => if m = m0 then
    { ledgers m with absorbed := (ledgers m).absorbed ⊞ consumed
                   , unhandled := (ledgers m).unhandled ⊞ unh }
  else ledgers m

theorem ledgerPureMove_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (held held' : Fin n → α) (hbal : ∀ m, LedgerBalanced (ledgers m) (held m))
    (hHeld : ∀ m, held' m = held m) :
    ∀ m, LedgerBalanced (ledgers m) (held' m) := by
  intro m; rw [hHeld m]; exact hbal m

theorem ledgerInflow_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (held held' : Fin n → α) (hbal : ∀ m, LedgerBalanced (ledgers m) (held m))
    (m0 : Fin n) (s : α)
    (hHeld : ∀ m, held' m = if m = m0 then held m ⊞ s else held m) :
    ∀ m, LedgerBalanced (ledgerInflow ledgers m0 s m) (held' m) := by
  intro m
  have hm := hbal m
  rw [hHeld m]
  unfold ledgerInflow LedgerBalanced at hm ⊢
  by_cases heq : m = m0
  · simp only [heq, ↓reduceIte] at hm ⊢
    calc (ledgers m0).inflow ⊞ s ⊞ (ledgers m0).convIn
        = ((ledgers m0).inflow ⊞ (ledgers m0).convIn) ⊞ s := by
            rw [F.add_assoc, F.add_comm s, ← F.add_assoc]
      _ = (((((ledgers m0).absorbed ⊞ held m0) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut) ⊞ s := by
            rw [hm]
      _ = ((((ledgers m0).absorbed ⊞ (held m0 ⊞ s)) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut :=
            add5_append_right _ _ _ _ _ _
  · simp only [heq, ↓reduceIte]; exact hm

theorem ledgerUnhandled_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (held held' : Fin n → α) (hbal : ∀ m, LedgerBalanced (ledgers m) (held m))
    (m0 : Fin n) (delta : α)
    (hHeld : ∀ m, held' m = if m = m0 then held m ⊟ delta else held m) :
    ∀ m, LedgerBalanced (ledgerUnhandled ledgers m0 delta m) (held' m) := by
  intro m
  have hm := hbal m
  rw [hHeld m]
  unfold ledgerUnhandled LedgerBalanced at hm ⊢
  by_cases heq : m = m0
  · simp only [heq, ↓reduceIte] at hm ⊢
    rw [hm]
    calc (((((ledgers m0).absorbed ⊞ held m0) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut)
        = (((((ledgers m0).absorbed ⊞ ((held m0 ⊟ delta) ⊞ delta)) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut) := by
            rw [sub_add_cancel]
      _ = (((((ledgers m0).absorbed ⊞ (held m0 ⊟ delta)) ⊞ ((ledgers m0).unhandled ⊞ delta)) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut) := by
            rw [← F.add_assoc (ledgers m0).absorbed,
                F.add_assoc ((ledgers m0).absorbed ⊞ (held m0 ⊟ delta)) delta (ledgers m0).unhandled,
                F.add_comm delta (ledgers m0).unhandled]
  · simp only [heq, ↓reduceIte]; exact hm

theorem ledgerCancel_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (held held' : Fin n → α) (hbal : ∀ m, LedgerBalanced (ledgers m) (held m))
    (m0 : Fin n) (delta : α)
    (hHeld : ∀ m, held' m = if m = m0 then held m ⊟ delta else held m) :
    ∀ m, LedgerBalanced (ledgerCancel ledgers m0 delta m) (held' m) := by
  intro m
  have hm := hbal m
  rw [hHeld m]
  unfold ledgerCancel LedgerBalanced at hm ⊢
  by_cases heq : m = m0
  · simp only [heq, ↓reduceIte] at hm ⊢
    rw [hm]
    calc (((((ledgers m0).absorbed ⊞ held m0) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut)
        = (((((ledgers m0).absorbed ⊞ ((held m0 ⊟ delta) ⊞ delta)) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut) := by
            rw [sub_add_cancel]
      _ = (((((ledgers m0).absorbed ⊞ (held m0 ⊟ delta)) ⊞ (ledgers m0).unhandled) ⊞ ((ledgers m0).cancelled ⊞ delta)) ⊞ (ledgers m0).convOut) := by
            have h4 : (((ledgers m0).absorbed ⊞ ((held m0 ⊟ delta) ⊞ delta)) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled =
                (((ledgers m0).absorbed ⊞ (held m0 ⊟ delta)) ⊞ (ledgers m0).unhandled) ⊞ ((ledgers m0).cancelled ⊞ delta) := by
              rw [← add4_append_right ((ledgers m0).absorbed) (held m0 ⊟ delta) (ledgers m0).unhandled (ledgers m0).cancelled delta,
                  F.add_assoc]
            rw [h4]
  · simp only [heq, ↓reduceIte]; exact hm

theorem ledgerConvertHop_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (held held' : Fin n → α) (hbal : ∀ m, LedgerBalanced (ledgers m) (held m))
    (u v : Fin n) (rate loss mu : α)
    (hHeld : ∀ m, held' m =
      let h1 := if m = u then held m ⊟ mu else held m
      if m = v then h1 ⊞ (rate ⊠ mu) else h1) :
    ∀ m, LedgerBalanced (ledgerConvertHop ledgers u v rate loss mu m) (held' m) := by
  intro m
  have hm := hbal m
  rw [hHeld m]
  unfold ledgerConvertHop
  let L1 : MeasureLedger α := if m = u then
      { ledgers m with convOut := (ledgers m).convOut ⊞ ((𝟙 ⊟ loss) ⊠ mu)
                     , unhandled := (ledgers m).unhandled ⊞ (loss ⊠ mu) }
    else ledgers m
  let h1 : α := if m = u then held m ⊟ mu else held m
  have hstep1 : LedgerBalanced L1 h1 := by
    dsimp only [L1, h1]
    by_cases hmu : m = u
    · simp only [hmu, ↓reduceIte] at hm ⊢
      unfold LedgerBalanced at hm ⊢
      rw [hm]
      have hmu_split : (loss ⊠ mu) ⊞ ((𝟙 ⊟ loss) ⊠ mu) = mu := by
        rw [← add_mul, F.add_comm loss, sub_add_cancel, F.one_mul]
      calc (((((ledgers u).absorbed ⊞ held u) ⊞ (ledgers u).unhandled) ⊞ (ledgers u).cancelled) ⊞ (ledgers u).convOut)
          = (((((ledgers u).absorbed ⊞ ((held u ⊟ mu) ⊞ mu)) ⊞ (ledgers u).unhandled) ⊞ (ledgers u).cancelled) ⊞ (ledgers u).convOut) := by
              rw [sub_add_cancel]
        _ = (((((ledgers u).absorbed ⊞ ((held u ⊟ mu) ⊞ ((loss ⊠ mu) ⊞ ((𝟙 ⊟ loss) ⊠ mu)))) ⊞ (ledgers u).unhandled) ⊞ (ledgers u).cancelled) ⊞ (ledgers u).convOut) := by
              rw [hmu_split]
        _ = (((((ledgers u).absorbed ⊞ (held u ⊟ mu)) ⊞ ((ledgers u).unhandled ⊞ (loss ⊠ mu))) ⊞ (ledgers u).cancelled) ⊞ ((ledgers u).convOut ⊞ ((𝟙 ⊟ loss) ⊠ mu))) :=
              add5_split_xy _ _ _ _ _ _ _
    · simp only [hmu, ↓reduceIte]; exact hm
  change LedgerBalanced (if m = v then { L1 with convIn := L1.convIn ⊞ (rate ⊠ mu) } else L1)
    (if m = v then h1 ⊞ (rate ⊠ mu) else h1)
  by_cases hmv : m = v
  · simp only [hmv, ↓reduceIte]
    unfold LedgerBalanced at hstep1 ⊢
    calc L1.inflow ⊞ (L1.convIn ⊞ (rate ⊠ mu))
        = (L1.inflow ⊞ L1.convIn) ⊞ (rate ⊠ mu) := (F.add_assoc _ _ _).symm
      _ = ((((L1.absorbed ⊞ h1) ⊞ L1.unhandled) ⊞ L1.cancelled) ⊞ L1.convOut) ⊞ (rate ⊠ mu) := by rw [hstep1]
      _ = (((L1.absorbed ⊞ (h1 ⊞ (rate ⊠ mu))) ⊞ L1.unhandled) ⊞ L1.cancelled) ⊞ L1.convOut :=
            add5_append_right _ _ _ _ _ _
  · simp only [hmv, ↓reduceIte]; exact hstep1

theorem ledgerWorldSettle_balanced {n : Nat} (ledgers : Fin n → MeasureLedger α)
    (held held' : Fin n → α) (hbal : ∀ m, LedgerBalanced (ledgers m) (held m))
    (m0 : Fin n) (Q consumed kept unh : α)
    (hQ : (consumed ⊞ kept) ⊞ unh = Q)
    (hHeld : ∀ m, held' m = if m = m0 then (held m ⊟ Q) ⊞ kept else held m) :
    ∀ m, LedgerBalanced (ledgerWorldSettle ledgers m0 consumed unh m) (held' m) := by
  intro m
  have hm := hbal m
  rw [hHeld m]
  unfold ledgerWorldSettle LedgerBalanced at hm ⊢
  by_cases heq : m = m0
  · simp only [heq, ↓reduceIte] at hm ⊢
    rw [hm]
    calc (((((ledgers m0).absorbed ⊞ held m0) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut)
        = (((((ledgers m0).absorbed ⊞ ((held m0 ⊟ Q) ⊞ Q)) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut) := by
            rw [sub_add_cancel]
      _ = (((((ledgers m0).absorbed ⊞ ((held m0 ⊟ Q) ⊞ ((consumed ⊞ kept) ⊞ unh))) ⊞ (ledgers m0).unhandled) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut) := by
            rw [hQ]
      _ = (((((ledgers m0).absorbed ⊞ consumed) ⊞ ((held m0 ⊟ Q) ⊞ kept)) ⊞ ((ledgers m0).unhandled ⊞ unh)) ⊞ (ledgers m0).cancelled) ⊞ (ledgers m0).convOut := by
            rw [add3_distribute]
  · simp only [heq, ↓reduceIte]; exact hm

end LedgerTheorems
end OGMR
