import OGMR.Channel

/-!
  # OGMR.Adapter — Pure-Callback Paradigm A + B-Pure T2 Interface (v0.9.0)

  1:1 functional mirror of the standardized OGMR C11 `ogmr.h` v0.9.0 `OgmrAdapter`:
  - `openChannel`  : pure channel creation carrying `(instanceId, nodeId)` topological origin and
                     Core-computed read-only `topologyBandwidth` (T2); AUTHORITATIVELY returns
                     `effectiveB : Bandwidth Rat` (B-Pure!), plus optional `newLocus` / `shouldClose`
                     via `OgmrOpenContext`!
  - `stepChannel`  : unified measure transfer for ALL `B_eff ∈ [0, ∞]` (`budget : Bandwidth Rat`) +
                     scoped `OgmrStepContext` (`amount` return, `newLocus`, `matchList`, `shouldClose`)
  - `closeChannel` : guaranteed lifecycle close (ensures reversible modulations ΔL_m always revert!)
  - `mergeLoci`    : weighted barycenter on EVERY non-empty scalar pool merge
                     (`.lif(Θ>0)`, `edgeId IntBuf`, and `OutCh(q > 0)`)
-/

namespace OGMR

inductive ChannelDirection where
  | inp
  | out
  deriving DecidableEq, Repr

inductive CloseReason where
  | depleted
  | byWorld
  | cancelled
  deriving DecidableEq, Repr

structure ChannelOpenInfo (nM nC : Nat) (Locus : Type) where
  channelId         : Nat
  direction         : ChannelDirection
  instanceId        : Nat := 0        -- 0 = standalone graph or OUT(NONE)
  nodeId            : Nat := 0        -- 1-based surface OgmrNodeId (0 = OUT(NONE))
  measureId         : Fin nM
  conceptId         : Option (Fin nC) -- none = auto-IN or terminal unhandled OUT(NONE) sink
  params            : List Rat
  topologyBandwidth : Bandwidth Rat   -- T2: Core-derived topological bottleneck in (0, ∞]
  locus             : Locus
  sourceTag         : Nat := 0
  deriving Repr

structure ChannelStepInfo (nM nC : Nat) (Locus : Type) where
  channelId : Nat
  direction : ChannelDirection
  measureId : Fin nM
  conceptId : Option (Fin nC)
  params    : List Rat := []          -- Clamped concept params ([] for IN and OUT(NONE))
  dTau      : Rat
  budget    : Bandwidth Rat           -- .infinite on unlimited IN; .finite cap otherwise
  locus     : Locus
  sourceTag : Nat := 0
  deriving Repr

def ChannelStepInfo.finiteBudget {nM nC : Nat} {Locus : Type}
    (info : ChannelStepInfo nM nC Locus) : Rat :=
  match info.budget with
  | .finite b => b
  | .infinite => 0

structure ChannelCloseInfo (nM nC : Nat) (Locus : Type) where
  channelId : Nat
  direction : ChannelDirection
  measureId : Fin nM
  conceptId : Option (Fin nC)
  reason    : CloseReason
  params    : List Rat := []          -- Clamped concept params ([] for IN and OUT(NONE))
  locus     : Locus
  sourceTag : Nat := 0
  deriving Repr

structure MatchReport (Locus : Type) where
  hitLocus : Locus
  gain     : Rat
  deriving Repr

/-- Mirrors B-Pure `double openChannel(...)` return (`effectiveB`) + scoped `OgmrOpenContext` (`SetLocus`, `Close`). -/
structure OpenReply (Locus : Type) where
  effectiveB  : Bandwidth Rat := .infinite
  newLocus    : Option Locus := none
  shouldClose : Bool := false
  deriving Repr

/-- Mirrors `double stepChannel(...)` return (`amount`) + scoped `OgmrStepContext` (`SetLocus`, `AddMatch`, `Close`). -/
structure StepReply (Locus : Type) where
  amount      : Rat := 0
  newLocus    : Option Locus := none
  matchList   : List (MatchReport Locus) := []
  shouldClose : Bool := false
  deriving Repr

/-- Mirrors `OgmrDiagnosticCode` in `ogmr.h` v0.9.0 (`1 .. 5`) 1:1. -/
inductive DiagnosticCode where
  | bandwidthClamped
  | suppliedClamped
  | consumedClamped
  | matchGainClamped
  | activationLimitHit
  deriving DecidableEq, Repr

structure Diagnostic where
  code      : DiagnosticCode
  channelId : Nat := 0
  deriving DecidableEq, Repr

/-- C11 default `mergeLoci == NULL` fallback: selects the locus with maximum weight
    (ties broken deterministically in favor of the first maximum-weight entry). -/
def maxWeightLocus {Locus : Type} (fallback : Locus) : List (Locus × Rat) → Locus
  | [] => fallback
  | (loc0, w0) :: rest =>
    (rest.foldl (fun (best : Locus × Rat) cur =>
      if best.2 < cur.2 then cur else best) (loc0, w0)).1

theorem maxWeightLocus_mem_and_max {Locus : Type} (fallback : Locus)
    (p0 : Locus × Rat) (ps : List (Locus × Rat)) :
    ∃ wBest, (maxWeightLocus fallback (p0 :: ps), wBest) ∈ (p0 :: ps) ∧
      ∀ p ∈ (p0 :: ps), p.2 ≤ wBest := by
  unfold maxWeightLocus
  have hgen : ∀ (xs : List (Locus × Rat)) (best : Locus × Rat),
      best ∈ (p0 :: ps) →
      (∀ q ∈ (p0 :: ps), q ∈ xs ∨ q.2 ≤ best.2) →
      -- Even simpler direct invariant on `seen`!
      True := fun _ _ _ _ => trivial
  have hfold : ∀ (xs : List (Locus × Rat)) (seen : List (Locus × Rat)) (best : Locus × Rat),
      best ∈ seen →
      (∀ q ∈ seen, q.2 ≤ best.2) →
      let res := xs.foldl (fun (b : Locus × Rat) cur => if b.2 < cur.2 then cur else b) best
      res ∈ (seen ++ xs) ∧ ∀ q ∈ (seen ++ xs), q.2 ≤ res.2 := by
    intro xs
    induction xs with
    | nil =>
      intro seen best hbm hmax
      simp only [List.foldl_nil, List.append_nil]
      exact ⟨hbm, hmax⟩
    | cons cur rest ih =>
      intro seen best hbm hmax
      simp only [List.foldl_cons]
      have h_assoc : seen ++ (cur :: rest) = (seen ++ [cur]) ++ rest := by simp
      rw [h_assoc]
      by_cases hlt : best.2 < cur.2
      · simp only [hlt, ↓reduceIte]
        apply ih (seen ++ [cur]) cur
        · exact List.mem_append_right _ (List.Mem.head _)
        · intro q hq
          rw [List.mem_append, List.mem_singleton] at hq
          cases hq with
          | inl hs => exact Rat.le_trans (hmax q hs) (Rat.le_of_lt hlt)
          | inr hc => rw [hc]; exact Rat.le_refl
      · simp only [hlt, ↓reduceIte]
        have hge : cur.2 ≤ best.2 := Rat.not_lt.mp hlt
        apply ih (seen ++ [cur]) best
        · exact List.mem_append_left _ hbm
        · intro q hq
          rw [List.mem_append, List.mem_singleton] at hq
          cases hq with
          | inl hs => exact hmax q hs
          | inr hc => rw [hc]; exact hge
  have hres := hfold ps [p0] p0 (List.Mem.head _) (fun q hq => by
    simp only [List.mem_singleton] at hq; rw [hq]; exact Rat.le_refl)
  simp only [List.singleton_append] at hres
  let final := ps.foldl (fun (b : Locus × Rat) cur => if b.2 < cur.2 then cur else b) p0
  exact ⟨final.2, by simpa [final] using hres.1, by simpa [final] using hres.2⟩

/-- Pure-callback Core-calls-Adapter table (v0.9.0, including optional `onDiagnostic`). -/
structure Adapter (nM nC : Nat) (W Locus : Type) where
  openChannel  : W → ChannelOpenInfo nM nC Locus → W × OpenReply Locus
  stepChannel  : W → ChannelStepInfo nM nC Locus → W × StepReply Locus
  closeChannel : W → ChannelCloseInfo nM nC Locus → W
  mergeLoci    : W → List (Locus × Rat) → W × Locus
  onDiagnostic : W → Diagnostic → W := fun w _ => w

end OGMR
