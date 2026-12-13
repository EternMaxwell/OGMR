import OGMR.Channel
import OGMR.SpecAttr

/-!
  # OGMR.Adapter — Layer 2: World-Adapter Coupling Contract & First-Class `ChannelHandle` (v0.9.0)

  Formalizes the **Adapter Layer** of OGMR's 3-layer architecture (`Core-Engine` / `Adapter` / `API`):
  1. **First-Class `ChannelHandle` (`OgmrChannel` in C11)**:
     - Arena-owned by its `OgmrRun` (`runId`) until `ogmrRunRelease`;
     - `ChannelHandle.getRun` (`ogmrChannelGetRun`) resolves the owning `Run` in `O(1)`;
     - Distinct concurrent `OgmrRun`s (`r1 ≠ r2`) have strictly disjoint `ChannelHandle`s (`channel_disjoint_across_runs`).
  2. **Pure-Callback VTable (`openChannel` / `stepChannel` / `closeChannel` / `mergeLoci` / `onDiagnostic`)**:
     - Zero `(instanceId, nodeId)` graph topology leakage (100% Graph-Adapter orthogonality);
     - `openChannel` authoritatively returns `effectiveB : Bandwidth Rat`;
     - `stepChannel` unifies measure transfer across all `B_eff ∈ [0, ∞]`.
  3. **Algebraic Adapter Laws (Layer-2 Formal Contracts)**:
     - Core's firewall guarantees conservation & safety against **arbitrary/adversarial** `Adapter` functions;
     - Well-behaved Adapters satisfying `SymmetricMergeLoci`, `ScaleInvariantMergeLoci`, and
       `DimensionallySoundUnbound` (unbound `concept.measure = none` is dimensionless/1-homogeneous)
       unlock whole-graph edge-order invariance and multi-measure unit-rescaling homogeneity (`M1`, `M3`).
-/

namespace OGMR

/-- First-class opaque boundary channel identity (`OgmrChannel` in C11). Every boundary channel
is allocated inside its owning `OgmrRun` arena and remains memory-valid until `ogmrRunRelease`
(with `NULL` reserved as the sentinel for none). `getRun` resolves the owning Run in $O(1)$, and
handles belonging to distinct concurrent Runs never collide even when local slot indices match. -/
@[ogmr_spec capiModel 10 "First-Class Arena-Owned Channel Handles"]
structure ChannelHandle where
  runId  : Nat := 1
  slotId : Nat
  deriving DecidableEq, Repr

/-- `O(1)` owning-Run projection (`ogmrChannelGetRun` in C11). -/
def ChannelHandle.getRun (ch : ChannelHandle) : Nat := ch.runId

theorem channelHandle_disjoint_across_runs (c1 c2 : ChannelHandle)
    (hrun : c1.getRun ≠ c2.getRun) : c1 ≠ c2 := by
  intro heq
  rw [heq] at hrun
  exact hrun rfl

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
  channel           : ChannelHandle
  direction         : ChannelDirection
  measureId         : Fin nM
  conceptId         : Option (Fin nC) -- none = auto-IN or terminal unhandled OUT(NONE) sink
  params            : List Rat
  topologyBandwidth : Bandwidth Rat   -- T2: Core-derived transitive topological bottleneck in (0, ∞]
  locus             : Locus
  sourceTag         : Nat := 0
  deriving Repr

structure ChannelStepInfo (nM nC : Nat) (Locus : Type) where
  channel   : ChannelHandle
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
  channel   : ChannelHandle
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
  code    : DiagnosticCode
  channel : Option ChannelHandle := none -- none = NULL (e.g. ACTIVATION_LIMIT_HIT)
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

/-- Conceptual boundary interface coupling the pure OGMR Core to an arbitrary Target World $W$
and context space `Locus` ($x$). The Core never exposes graph topology, pattern instance IDs,
or node IDs to the Adapter; every world interaction is determined solely by
`(direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`.

- **Irreversible Transfers**: permanent world effects (e.g., energy expenditure, damage, impulse)
  occur during `stepChannel` proportional to absorbed measure.
- **Paired Reversible Modulations**: ongoing state effects (e.g., barriers, buffs, fields) apply
  their modulation on `openChannel` / `stepChannel` and cleanly revert it upon guaranteed `closeChannel`
  delivery (whether closed by `DEPLETED`, `BY_WORLD`, or `CANCELLED`).
- **Irrefusable Terminal Dissipation**: channels with `conceptId = none` (`OUT(NONE)`) represent
  unhandled measure returning to the environment (heat, waste, overflow, refunds); the Adapter
  observes and realizes the effect according to `locus`, but cannot refuse or delay delivery. -/
@[ogmr_spec worldAdapter 10 "Conceptual World-Adapter Boundary and Graph Orthogonality"]
structure Adapter (nM nC : Nat) (W Locus : Type) where
  openChannel  : W → ChannelOpenInfo nM nC Locus → W × OpenReply Locus
  stepChannel  : W → ChannelStepInfo nM nC Locus → W × StepReply Locus
  closeChannel : W → ChannelCloseInfo nM nC Locus → W
  mergeLoci    : W → List (Locus × Rat) → W × Locus
  onDiagnostic : W → Diagnostic → W := fun w _ => w

/-! ## Layer-2 Formal Adapter Contract Predicates -/

/-- When multiple measure streams merge into a shared scalar pool (a thresholded `.lif` accumulator,
a finite-bandwidth internal pipe, or an active continuous `OUT` channel), the Core invokes the
Adapter's $N$-ary barycenter operator `mergeLoci` with raw positive scalar measure weights
$\{(x_i, w_i)\}_{i=1}^N$.

Well-behaved Adapters should satisfy two convex-space laws:
1. **Permutation Symmetry (`SymmetricMergeLoci`)**: the merged locus is invariant under any
   reordering of incoming branches;
2. **Positive 1-Homogeneity (`ScaleInvariantMergeLoci`)**: scaling all weights by any $\lambda > 0$
   leaves the merged locus unchanged.

When no custom `mergeLoci` callback is provided, the Core uses `maxWeightLocus` (selecting the
branch with maximum weight, breaking ties deterministically), which is itself provably invariant
under positive weight scaling. -/
@[ogmr_spec worldAdapter 20 "Convex Context Locus Space and Barycenter Laws"]
def SymmetricMergeLoci {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) : Prop :=
  ∀ (w : W) (xs ys : List (Locus × Rat)), List.Perm xs ys → adp.mergeLoci w xs = adp.mergeLoci w ys

/-- Barycenter positive 1-homogeneity: scaling all weights by `λ > 0` leaves the merged `Locus` invariant. -/
def ScaleInvariantMergeLoci {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) : Prop :=
  ∀ (w : W) (lam : Rat), (0 : Rat) < lam → ∀ (xs : List (Locus × Rat)),
    adp.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp.mergeLoci w xs

private def scaleBwAdapter (lam : Rat) : Bandwidth Rat → Bandwidth Rat
  | .infinite => .infinite
  | .finite b => .finite (lam * b)

/-- Concepts that do not bind a specific measure (`measure = none`) may be instantiated on nodes
carrying arbitrary user-defined measures and units. To preserve physical consistency across unit
rescalings ($m \mapsto \lambda m$, $\lambda > 0$), any Adapter implementing an unbound concept MUST
treat it as a **dimensionless / positively 1-homogeneous operator**:

- `openChannel` returns effective bandwidth $0$, $+\infty$, or a multiple of `topologyBandwidth`
  that scales linearly with $\lambda$;
- `stepChannel` returns consumption $0$ or a fraction of `budget` that scales linearly with $\lambda$;
- `matchList` gains and locus/close decisions remain invariant under $\lambda$-scaling. -/
@[ogmr_spec worldAdapter 30 "Dimensional Soundness of Unbound Concepts"]
def DimensionallySoundUnbound {nM nC : Nat} {W Locus : Type}
    (concepts : Fin nC → Option (Fin nM)) (adp : Adapter nM nC W Locus) : Prop :=
  ∀ (c : Fin nC), concepts c = none → ∀ (lam : Rat), (0 : Rat) < lam →
    (∀ (w : W) (info : ChannelOpenInfo nM nC Locus), info.conceptId = some c →
      let (w1, r1) := adp.openChannel w info
      let (w2, r2) := adp.openChannel w { info with topologyBandwidth := scaleBwAdapter lam info.topologyBandwidth }
      w2 = w1 ∧ r2.effectiveB = scaleBwAdapter lam r1.effectiveB ∧
      r2.newLocus = r1.newLocus ∧ r2.shouldClose = r1.shouldClose) ∧
    (∀ (w : W) (info : ChannelStepInfo nM nC Locus), info.conceptId = some c →
      let (w1, r1) := adp.stepChannel w info
      let (w2, r2) := adp.stepChannel w { info with budget := scaleBwAdapter lam info.budget }
      w2 = w1 ∧ r2.amount = lam * r1.amount ∧
      r2.newLocus = r1.newLocus ∧
      r2.matchList.map (fun m => (m.hitLocus, m.gain)) = r1.matchList.map (fun m => (m.hitLocus, m.gain)) ∧
      r2.shouldClose = r1.shouldClose)

theorem maxWeightLocus_scale_invariant {Locus : Type} (fallback : Locus)
    (lam : Rat) (hlam : (0 : Rat) < lam) (xs : List (Locus × Rat)) :
    maxWeightLocus fallback (xs.map (fun p => (p.1, lam * p.2))) = maxWeightLocus fallback xs := by
  cases xs with
  | nil => rfl
  | cons p0 ps =>
    simp only [List.map_cons, maxWeightLocus]
    have hfold : ∀ (rest : List (Locus × Rat)) (best : Locus × Rat),
        (rest.map (fun p => (p.1, lam * p.2))).foldl
          (fun (b : Locus × Rat) cur => if b.2 < cur.2 then cur else b) (best.1, lam * best.2) =
        (let r := rest.foldl (fun (b : Locus × Rat) cur => if b.2 < cur.2 then cur else b) best
         (r.1, lam * r.2)) := by
      intro rest; induction rest with
      | nil => intro _; rfl
      | cons cur rs ih =>
        intro best; simp only [List.map_cons, List.foldl_cons]
        have hlt_iff : (lam * best.2 < lam * cur.2) ↔ (best.2 < cur.2) := by
          constructor
          · intro h
            by_cases hbc : best.2 < cur.2
            · exact hbc
            · have hle : cur.2 ≤ best.2 := Rat.not_lt.mp hbc
              have hmle : lam * cur.2 ≤ lam * best.2 :=
                mul_le_mul_of_nonneg_left (α := Rat) hle (Rat.le_of_lt hlam)
              exact False.elim (Rat.not_lt.mpr hmle h)
          · intro h
            have hdiff : (0 : Rat) < cur.2 - best.2 := by
              have hle : (0 : Rat) ≤ cur.2 - best.2 := sub_nonneg_of_le (α := Rat) (Rat.le_of_lt h)
              exact Rat.lt_iff_le_and_ne.mpr ⟨hle, fun heq => by
                have : cur.2 = best.2 := by
                  have h1 := congrArg (· + best.2) heq.symm
                  simp only [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
                  exact h1
                exact Rat.ne_of_lt h this.symm⟩
            have hprod := OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt hlam, Rat.ne_of_lt hlam⟩ ⟨Rat.le_of_lt hdiff, Rat.ne_of_lt hdiff⟩
            have hpos : (0 : Rat) < lam * (cur.2 - best.2) := Rat.lt_iff_le_and_ne.mpr hprod
            have hexp : lam * (cur.2 - best.2) = lam * cur.2 - lam * best.2 := by
              rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
            rw [hexp] at hpos
            by_cases hm : lam * best.2 < lam * cur.2
            · exact hm
            · have hle : lam * cur.2 ≤ lam * best.2 := Rat.not_lt.mp hm
              have hnonpos : lam * cur.2 - lam * best.2 ≤ 0 := by
                have h2 : lam * cur.2 + -(lam * best.2) ≤ lam * best.2 + -(lam * best.2) :=
                  add_le_add (α := Rat) hle (Rat.le_refl (a := -(lam * best.2)))
                rw [Rat.add_neg_cancel] at h2
                rwa [Rat.sub_eq_add_neg]
              exact False.elim (Rat.not_lt.mpr hnonpos hpos)
        by_cases h : best.2 < cur.2
        · have hm : lam * best.2 < lam * cur.2 := hlt_iff.mpr h
          simp only [h, hm, ↓reduceIte]
          exact ih cur
        · have hm : ¬ (lam * best.2 < lam * cur.2) := fun hh => h (hlt_iff.mp hh)
          simp only [h, hm, ↓reduceIte]
          exact ih best
    rw [hfold ps p0]

end OGMR
