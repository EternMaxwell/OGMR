import OGMR.Theory.Boundary
import OGMR.Theory.Bridge
import OGMR.Theory.Lexicon
import OGMR.Spec.Attr

/-!
  # OGMR.Adapter — Layer 2: Split Bandwidth-Sliced World-Adapter Contract & Value `ChannelId` (v1.0.0)

  Formalizes the **Adapter Layer** of OGMR's architecture (`Core-Engine` / `Adapter` / `API`):
  1. **Pure Value `ChannelId` (`Nat`, 1-based monotonic per-Execution correlation key; `0` = none)**:
     - Monotonic per-Execution allocation guarantees strictly non-zero, pairwise-distinct IDs
       with zero sentinel collision (`channelId_allocSeq_valid_and_distinct`);
     - Continuous output channels reuse their open `ChannelId` across ticks via a stable stream key;
       pulse deliveries always open an independent channel.
  2. **Split Pure-Callback VTable (`inChannelOpen` / `inChannelStep` / `inChannelClose` / `outChannelOpen` / `outChannelPulse` /
     `outChannelStream` / `outChannelClose` / `mergeLoci` / `onDiagnostic` / optional `cancelResidual`)**:
     - Zero `(instanceId, nodeId)` graph topology leakage (100% Graph-Adapter orthogonality);
     - **Explicit `FlowKind` (`continuous` | `pulse`)**: derived purely from graph structure (`IN`
       is always continuous; `.lif` fires pulses; finite pipes smooth into continuous flow; closing
       an `OUT(concept)` with unsealed remainder or pulse origin emits a pulse downstream);
     - **Locus Fiber Separation (`x_in ⊥ x_out`)**: channels isolate upstream arrival `inLocus`
       from persistent world-owned `outLocus` (writable at `inChannelOpen`/`outChannelOpen`/`inChannelStep`/`outChannelPulse`/
       `outChannelStream`, defaulting to `inLocus` until set, never feeding back into `inLocus`, read-only
       on `OUT(NONE)`);
     - **Bandwidth-Sliced Boundary Interaction**: `inChannelOpen`/`outChannelOpen` receive read-only
       `topologyBandwidth` and optionally set `bandwidth` ($B_{\text{eff}} \in [0, +\infty]$,
       defaulting to $+\infty$; explicit $0$ holds buffer sealed), `newOutLocus`, or `shouldClose`.
       On `IN`, `inChannelOpen` also carries 0-based `entryIndex` and total `entryCount`, and
       `inChannelStep` receives `budget = 0` when $\Delta\tau = 0$, else $B_{\text{eff}}\Delta\tau$
       ($+\infty$ when unbounded). On `OUT(concept)`, Core slices $\Delta q$ up to $Q$ and remaining
       per-tick finite capacity $\max(0, B_{\text{eff}}\Delta\tau - \text{dischargedThisTick})$
       (or all of $Q$ when $B_{\text{eff}} = +\infty$), pre-splits `FLOW` internally, and passes
       only the post-`FLOW` `budget = (1 - W_flow) * \Delta q` to `outChannelPulse` (instantaneous
       `PULSE + B_eff = +∞`, no `dTau`) or `outChannelStream` (time-stepped continuous or
       finite-bandwidth channels), exposing no downstream exit weights (`FLOW`, `MATCH`, or `REST`).
     - **Paired Lifecycle Teardown**: Natural termination and cancellation pair every opened `IN` /
       `OUT(concept)` channel 1:1 with `inChannelClose` / `outChannelClose`; releasing an active Execution
       intentionally discards remaining state without Adapter callbacks.
     - **Unrefusable `OUT(NONE)` Dissipation**: routed directly to `outChannelPulse` (discrete) or
       `outChannelStream` (coalesced continuous) with `conceptId = none` and NO `outChannelOpen`/`outChannelClose`.
  3. **Algebraic Adapter Laws (Layer-2 Formal Contracts)**:
     - Core's firewall guarantees conservation and safety against **arbitrary/adversarial** `Adapter`
       functions;
     - Well-behaved Adapters satisfying `SymmetricMergeLoci`, `ScaleInvariantMergeLoci`, and
       `DimensionallySoundUnbound` (polymorphic `allowedMeasures.isEmpty` concepts are positively
       1-homogeneous on `bandwidth` and `consumed`) unlock whole-graph edge-order invariance and
       multi-measure unit-rescaling homogeneity.
-/

namespace OGMR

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

/-- A `ChannelId` is a pure value key identifying a boundary channel within its owning Execution.
Value `0` denotes the absence of a channel; live channels receive strictly positive monotonic
identifiers (`1, 2, 3, ...`). Continuous output channels also carry a stable stream key so
repeated deliveries on the same stream reuse their open `ChannelId` across ticks. -/
@[ogmr_def runtimeAdapter 10 adapter_channel_handle "Channel Identity and Stream Correlation"]
abbrev ChannelId := Nat

/-- Sentinel value denoting absence of a channel (`0`). -/
def ChannelId.none : ChannelId := 0

/-- Returns `true` iff a `ChannelId` denotes a valid live channel (`id ≠ 0`). -/
def ChannelId.isValid (id : ChannelId) : Bool := id != 0

/-- Monotonic per-Execution `ChannelId` allocation sequence `[next, next + 1, ..., next + count - 1]`. -/
def ChannelId.allocSeq (next : ChannelId) : Nat → List ChannelId
  | 0 => []
  | k + 1 => next :: ChannelId.allocSeq (next + 1) k

private theorem channelId_allocSeq_ge (next count : Nat) :
    ∀ id ∈ ChannelId.allocSeq next count, next ≤ id := by
  induction count generalizing next with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro id hid
    cases hid with
    | head => exact Nat.le_refl _
    | tail _ hmem => exact Nat.le_trans (Nat.le_succ next) (ih (next + 1) id hmem)

/-- Starting from any counter $\ge 1$, monotonic per-Execution allocation yields the requested
number of strictly positive, pairwise-distinct `ChannelId` values, all disjoint from the
absent-channel sentinel `0`. -/
@[ogmr_prop adapter_channel_handle 10 "Non-Zero Pairwise-Distinct Channel IDs"]
theorem channelId_allocSeq_valid_and_distinct (next count : Nat) (hpos : 1 ≤ next) :
    let ids := ChannelId.allocSeq next count
    ids.length = count ∧
    (∀ id ∈ ids, id ≠ ChannelId.none ∧ ChannelId.isValid id = true) ∧
    ids.Nodup := by
  induction count generalizing next with
  | zero => exact ⟨rfl, fun _ h => (by cases h), List.Pairwise.nil⟩
  | succ k ih =>
    have ih' := ih (next + 1) (Nat.le_trans hpos (Nat.le_succ next))
    refine ⟨by simp [ChannelId.allocSeq, ih'.1], ?_, ?_⟩
    · intro id hid
      cases hid with
      | head =>
        have hne : next ≠ 0 := by omega
        exact ⟨hne, by simp [ChannelId.isValid, hne]⟩
      | tail _ hmem => exact ih'.2.1 id hmem
    · simp only [ChannelId.allocSeq, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih'.2.2⟩
      have hge := channelId_allocSeq_ge (next + 1) k next hmem
      omega

/-- Graph-derived delivery kind for an `OUT(concept)` channel:
    - `continuous`: continuous flow arriving from an `IN` entry, a finite-bandwidth internal pipe,
      or an ongoing `FLOW`/stream exit;
    - `pulse`: discrete quantum arriving from a LIF threshold firing or an unsealing `OUT` close. -/
inductive FlowKind where
  | continuous
  | pulse
  deriving DecidableEq, Repr

inductive CloseReason where
  | depleted
  | byWorld
  | cancelled
  deriving DecidableEq, Repr

structure InChannelOpenInfo (nM : Nat) (Locus : Type) where
  channelId         : ChannelId
  measureId         : Fin nM
  entryIndex        : Nat := 0        -- 0-based canonical automatic IN entry ordinal
  entryCount        : Nat := 0        -- Total automatic IN entries in the compiled Graph
  topologyBandwidth : Bandwidth Rat   -- Core-derived transitive downstream drain cap in [0, +∞]
  inLocus           : Locus           -- Initial arrival fiber x_in
  sourceTag         : Nat := 0
  deriving Repr

structure InChannelStepInfo (nM : Nat) (Locus : Type) where
  channelId : ChannelId
  measureId : Fin nM
  dTau      : Rat
  budget    : Bandwidth Rat           -- .finite 0 when dTau = 0; else B_eff * dTau (.infinite if B_eff = ∞)
  inLocus   : Locus                   -- Fixed arrival fiber x_in
  outLocus  : Locus                   -- Persistent world-owned fiber x_out (tracks inLocus until set)
  sourceTag : Nat := 0
  deriving Repr

structure InChannelCloseInfo (nM : Nat) (Locus : Type) where
  channelId : ChannelId
  measureId : Fin nM
  reason    : CloseReason
  inLocus   : Locus
  outLocus  : Locus
  sourceTag : Nat := 0
  deriving Repr

structure OutChannelOpenInfo (nM nC : Nat) (Locus : Type) where
  channelId         : ChannelId
  flowKind          : FlowKind
  measureId         : Fin nM
  conceptId         : Fin nC          -- Always a valid concept (outChannelOpen is NEVER called for OUT(NONE))
  params            : List Rat
  topologyBandwidth : Bandwidth Rat   -- Core-derived transitive bottleneck in [0, +∞]
  inLocus           : Locus           -- Upstream arrival fiber x_in (isolated from outLocus)
  sourceTag         : Nat := 0
  deriving Repr

/-- Instantaneous pulse settlement payload (`flowKind = pulse ∧ B_eff = +∞`, or discrete `OUT(NONE)`).
    Carries NO `dTau` and NO downstream exit weights: `budget` already excludes the static `FLOW` share
    and settles atomically in zero duration. -/
structure OutChannelPulseInfo (nM nC : Nat) (Locus : Type) where
  channelId  : ChannelId
  measureId  : Fin nM
  conceptId  : Option (Fin nC)        -- none = discrete OUT(NONE) read-only dissipation
  params     : List Rat := []         -- Clamped concept params ([] for OUT(NONE))
  budget     : Rat                    -- Post-FLOW budget (1 - W_flow) * Q (or Q for OUT(NONE))
  inLocus    : Locus                  -- Upstream arrival fiber x_in
  outLocus   : Locus                  -- Persistent world-owned fiber x_out
  sourceTag  : Nat := 0
  deriving Repr

/-- Time-stepped output settlement payload (`CONTINUOUS`, `PULSE` with finite `B_eff`, or coalesced
    continuous `OUT(NONE)`). Exposes no downstream exit weights (`budget` already excludes `FLOW`). -/
structure OutChannelStreamInfo (nM nC : Nat) (Locus : Type) where
  channelId  : ChannelId
  measureId  : Fin nM
  conceptId  : Option (Fin nC)        -- none = continuous OUT(NONE) read-only dissipation
  params     : List Rat := []         -- Clamped concept params ([] for OUT(NONE))
  dTau       : Rat
  budget     : Rat                    -- Post-FLOW sliced budget (1 - W_flow) * dq (capped by Q & remaining per-tick B_eff * dTau)
  inLocus    : Locus                  -- Upstream arrival fiber x_in
  outLocus   : Locus                  -- Persistent world-owned fiber x_out
  sourceTag  : Nat := 0
  deriving Repr

structure OutChannelCloseInfo (nM nC : Nat) (Locus : Type) where
  channelId : ChannelId
  measureId : Fin nM
  conceptId : Fin nC                  -- Always a valid concept (drain/cancel pairs outChannelClose 1:1 with outChannelOpen; Release skips callbacks)
  reason    : CloseReason
  params    : List Rat := []          -- Clamped concept params
  inLocus   : Locus                   -- Final upstream arrival fiber x_in
  outLocus  : Locus                   -- Final persistent world-owned fiber x_out
  sourceTag : Nat := 0
  deriving Repr

structure MatchReport (Locus : Type) where
  hitLocus : Locus
  gain     : Rat
  deriving Repr

/-- Reply from `inChannelOpen` / `outChannelOpen`: sets effective channel bandwidth (default $+\infty$;
    explicit $0$ creates a sealed hold), optional initial `newOutLocus`, and optional immediate
    close request (skipping stepping and routing arriving `OUT` measure to `REST`). -/
structure OpenReply (Locus : Type) where
  bandwidth   : Bandwidth Rat := .infinite
  newOutLocus : Option Locus := none
  shouldClose : Bool := false
  deriving Repr

/-- Reply from `inChannelStep`: reports `supply` (clamped to `[0, budget]`), optional `newOutLocus`,
    and optional `shouldClose` (`BY_WORLD`). -/
structure InStepReply (Locus : Type) where
  supply      : Rat := 0
  newOutLocus : Option Locus := none
  shouldClose : Bool := false
  deriving Repr

/-- Reply from `outChannelPulse` / `outChannelStream` on `OUT(concept)` (ignored for read-only `OUT(NONE)`):
    reports `consumed` (clamped to `[0, budget]`), optional `newOutLocus`, contact `matchList`,
    and optional `shouldClose` (ignored as a no-op during `outChannelPulse`, which always closes with
    `DEPLETED`; during `outChannelStream`, closes with `BY_WORLD` and unseals `q_after`). -/
structure OutStepReply (Locus : Type) where
  consumed    : Rat := 0
  newOutLocus : Option Locus := none
  matchList   : List (MatchReport Locus) := []
  shouldClose : Bool := false
  deriving Repr

/-- Diagnostic warning codes emitted by the runtime boundary firewall. -/
inductive DiagnosticCode where
  | bandwidthClamped
  | suppliedClamped
  | consumedClamped
  | matchGainClamped
  | activationLimitHit
  | unhandledLocus
  deriving DecidableEq, Repr

structure Diagnostic where
  code      : DiagnosticCode
  channelId : ChannelId := 0 -- 0 = no channel (e.g. activationLimitHit)
  reported  : Rat := 0
  clamped   : Rat := 0
  sourceTag : Nat := 0       -- Owning Execution sourceTag
  deriving DecidableEq, Repr

/-- Topology-agnostic residual measure payload delivered to optional `cancelResidual` when an
    active Execution is explicitly cancelled via `Cancel`. Exposes no graph node, pipe, or
    channel identifiers. -/
structure CancelResidualInfo (nM : Nat) (Locus : Type) where
  measureId : Fin nM
  amount    : Rat
  locus     : Locus
  sourceTag : Nat := 0
  deriving Repr

/-- Default `mergeLoci` fallback: selects the locus with maximum weight
    (ties broken deterministically in favor of the first maximum-weight entry). -/
def maxWeightLocus {Locus : Type} (fallback : Locus) : List (Locus × Rat) → Locus
  | [] => fallback
  | (loc0, w0) :: rest =>
    (rest.foldl (fun (best : Locus × Rat) cur =>
      if best.2 < cur.2 then cur else best) (loc0, w0)).1

/-- On any non-empty weighted locus list, the default first-maximum-weight selector returns an
entry from the input list whose weight achieves the global maximum. -/
@[ogmr_prop adapter_locus 10 "Default Maximum-Weight Locus Selection"]
theorem maxWeightLocus_mem_and_max {Locus : Type} (fallback : Locus)
    (p0 : Locus × Rat) (ps : List (Locus × Rat)) :
    ∃ wBest, (maxWeightLocus fallback (p0 :: ps), wBest) ∈ (p0 :: ps) ∧
      ∀ p ∈ (p0 :: ps), p.2 ≤ wBest := by
  unfold maxWeightLocus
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

/-- Whenever the first entry attains the maximum weight across all entries, the default
first-maximum-weight selector breaks ties deterministically in favor of that first occurrence. -/
@[ogmr_prop adapter_locus 20 "First-Occurrence Tie-Break"]
theorem maxWeightLocus_first_tie_break {Locus : Type} (fallback : Locus)
    (loc0 : Locus) (w0 : Rat) (ps : List (Locus × Rat))
    (hmax : ∀ p ∈ ps, p.2 ≤ w0) :
    maxWeightLocus fallback ((loc0, w0) :: ps) = loc0 := by
  unfold maxWeightLocus
  have hfold : ∀ (xs : List (Locus × Rat)), (∀ p ∈ xs, p.2 ≤ w0) →
      xs.foldl (fun (best : Locus × Rat) cur => if best.2 < cur.2 then cur else best) (loc0, w0) = (loc0, w0) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons cur rest ih =>
      intro h
      have hle : cur.2 ≤ w0 := h cur (List.Mem.head _)
      have hnot : ¬ (w0 < cur.2) := Rat.not_lt.mpr hle
      simp only [List.foldl_cons, hnot, ↓reduceIte]
      exact ih (fun p hp => h p (List.Mem.tail _ hp))
  dsimp only
  rw [hfold ps hmax]

/-- The `Adapter` defines the boundary between the pure OGMR Core and an arbitrary Target World $W$
with context space `Locus` ($x$). Every callback receives only channel-local metadata
(`channelId`, `entryIndex`/`entryCount` on `inChannelOpen`, `flowKind`, `measureId`, `conceptId`,
`params`, `topologyBandwidth`, `inLocus`, `outLocus`, and `sourceTag`), keeping the Target World
decoupled from internal graph structure. No Adapter callback exposes downstream exit weights
(`FLOW`, `MATCH`, or `REST`); `budget` already excludes the static `FLOW` share. Boundary clamping
and activation-limit notifications are delivered via the `diagnostic` callback.

- Explicit flow kind (`CONTINUOUS` vs `PULSE`): `IN` channels are always continuous; LIF
  accumulators fire discrete pulses; finite internal pipes smooth flow into continuous streams;
  and closing an `OUT(concept)` channel with unsealed remainder or pulse origin emits a pulse.
- Bandwidth-sliced boundary channels: `inChannelOpen` and `outChannelOpen` set an effective channel
  bandwidth $B_{\text{eff}} \in [0, +\infty]$ (defaulting to $+\infty$; explicit $0$ holds the
  buffer sealed), an optional output-locus update, or an immediate close request. On `IN`,
  `inChannelOpen` receives 0-based `entryIndex` and `entryCount`, and `inChannelStep` receives
  `budget = 0` when $\Delta\tau = 0$, else $B_{\text{eff}} \cdot \Delta\tau$ ($+\infty$ when
  unbounded). On `OUT(concept)`, let $t_{\text{avail}} \in [0, \Delta\tau]$ be the channel's
  available tick window (initialized to $\Delta\tau$ on tick reset for open channels carrying prior
  positive buffer, or $0$ otherwise, and extended on open or refill by each arriving token's
  clipped remaining tick duration $\max(t_{\text{avail}}, \min(t_{\text{rem}}, \Delta\tau))$) and
  let $D \ge 0$ be the channel's prior cumulative discharge in the current tick. The Core slices

  $$\Delta q = \begin{cases} Q & B_{\text{eff}} = +\infty, \\ \min(Q, \max(0, B_{\text{eff}} \cdot t_{\text{avail}} - D)) & B_{\text{eff}} < +\infty, \end{cases}$$

  pre-splits `FLOW` internally, and passes only the post-`FLOW`
  `budget` $= (1 - W_{\text{flow}})\,\Delta q$ to `outChannelPulse` (instantaneous `PULSE` with
  $B_{\text{eff}} = +\infty$, no $\Delta\tau$) or `outChannelStream` (continuous streams and
  finite-bandwidth carriers). At $\Delta\tau = 0$, finite-bandwidth transfer capacity is $0$, while
  unbounded instantaneous work and explicit host closure can still run. Any match gains returned in
  `matchList` are clamped to $[0, +\infty)$ and proportionally normalized if their sum exceeds $1$
  within that single `outChannelPulse` or `outChannelStream` settlement, never across multiple
  callbacks in a tick.
- Paired teardown on drain and cancellation: natural termination and explicit cancellation pair
  every opened `IN` and `OUT(concept)` channel 1:1 with `inChannelClose` and `outChannelClose`. On
  explicit cancellation, all positive held residual measure drains into the `cancelled` ledger
  column and notifies the optional topology-agnostic `cancelResidual` callback.
- Locus fiber separation ($x_{\text{in}} \perp x_{\text{out}}$): `inLocus` records upstream
  arrivals, while `outLocus` is a world-owned fiber that open and step replies may update via
  `newOutLocus`. Until explicitly set, `outLocus` defaults to `inLocus`; updates to `outLocus` stay
  on the output fiber and never modify `inLocus`. Terminal `OUT(NONE)` deliveries observe both
  fibers without modifying channel state.
- Unrefusable terminal dissipation: `OUT(NONE)` deliveries bypass `outChannelOpen` and
  `outChannelClose`, arriving directly at `outChannelPulse` (discrete spills) or `outChannelStream`
  (one logical coalesced flush per stream origin per tick for persistent continuous sinks) with no
  concept identifier; any reply fields returned by the Adapter are ignored. -/
@[ogmr_def runtimeAdapter 20 adapter_boundary "World-Adapter Boundary and Graph Orthogonality"]
structure Adapter (nM nC : Nat) (W Locus : Type) where
  inChannelOpen       : W → InChannelOpenInfo nM Locus → W × OpenReply Locus := fun w _ => (w, {})
  inChannelStep       : W → InChannelStepInfo nM Locus → W × InStepReply Locus
  inChannelClose      : W → InChannelCloseInfo nM Locus → W := fun w _ => w
  outChannelOpen      : W → OutChannelOpenInfo nM nC Locus → W × OpenReply Locus
  outChannelPulse     : W → OutChannelPulseInfo nM nC Locus → W × OutStepReply Locus
  outChannelStream    : W → OutChannelStreamInfo nM nC Locus → W × OutStepReply Locus
  outChannelClose     : W → OutChannelCloseInfo nM nC Locus → W
  mergeLoci           : W → List (Locus × Rat) → W × Locus
  onDiagnostic        : W → Diagnostic → W := fun w _ => w
  cancelResidual      : W → CancelResidualInfo nM Locus → W := fun w _ => w

/-! ## Layer-2 Formal Adapter Contract Predicates -/

/-- When multiple measure streams merge into a shared scalar pool (a LIF accumulator, a
finite-bandwidth internal pipe, or the arrival fiber `inLocus` of a continuous `OUT` channel),
the Core invokes `mergeLoci` with positive scalar weights $\{(x_i, w_i)\}_{i=1}^N$.

Three distinct properties govern locus merging:

1. **Weight scale invariance (0-homogeneity)**: scaling all weights by any $\lambda > 0$ leaves
   the merged locus unchanged,
   $M((x_1, \lambda w_1), \dots, (x_N, \lambda w_N)) = M((x_1, w_1), \dots, (x_N, w_N))$. This
   property is required for whole-engine unit-rescaling homogeneity.
2. **Optional permutation symmetry**: a custom `mergeLoci` implementation may additionally be
   invariant under arbitrary reordering of its weighted inputs.
3. **Default first-maximum-weight selector**: when no custom `mergeLoci` callback is supplied, the
   Core uses the default first-maximum-weight selector, which chooses a maximum-weight entry and
   breaks equal-weight ties deterministically in favor of the first occurrence (scale-invariant,
   but dependent on input order when weights tie). -/
@[ogmr_def runtimeAdapter 30 adapter_locus "Context Locus Space and N-ary Merge Laws"]
def SymmetricMergeLoci {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) : Prop :=
  ∀ (w : W) (xs ys : List (Locus × Rat)), List.Perm xs ys → adp.mergeLoci w xs = adp.mergeLoci w ys

/-- Weight scale invariance (0-homogeneity): scaling all weights by $\lambda > 0$ leaves the merged `Locus` invariant. -/
def ScaleInvariantMergeLoci {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) : Prop :=
  ∀ (w : W) (lam : Rat), (0 : Rat) < lam → ∀ (xs : List (Locus × Rat)),
    adp.mergeLoci w (xs.map (fun p => (p.1, lam * p.2))) = adp.mergeLoci w xs

/-- Concepts with an empty measure whitelist may be instantiated on nodes carrying any
user-defined measure and unit. To preserve physical consistency under unit rescaling
($m \mapsto \lambda m$, $\lambda > 0$), an Adapter implementing an unbound concept obeys
positive 1-homogeneity on scalar outputs:

- Scaling `topologyBandwidth` by $\lambda$ in `outChannelOpen` scales the chosen effective
  bandwidth by $\lambda$ while leaving world state, output-locus updates, and the close decision
  unchanged.
- Scaling `budget` by $\lambda$ in `outChannelPulse` or `outChannelStream` scales `consumed`
  linearly by $\lambda$ while keeping world state, output-locus updates, `matchList` hits and
  gains, and the close decision unchanged. -/
@[ogmr_def runtimeAdapter 40 adapter_dimensional "Dimensional Soundness of Unbound Concepts"]
def DimensionallySoundUnbound {nM nC : Nat} {W Locus : Type}
    (concepts : Fin nC → ConceptDef nM) (adp : Adapter nM nC W Locus) : Prop :=
  ∀ (c : Fin nC), (concepts c).allowedMeasures.isEmpty = true → ∀ (lam : Rat), (0 : Rat) < lam →
    (∀ (w : W) (info : OutChannelOpenInfo nM nC Locus), info.conceptId = c →
      let (w1, r1) := adp.outChannelOpen w info
      let (w2, r2) := adp.outChannelOpen w { info with topologyBandwidth := info.topologyBandwidth.scale lam }
      w2 = w1 ∧ r2.bandwidth = r1.bandwidth.scale lam ∧
      r2.newOutLocus = r1.newOutLocus ∧ r2.shouldClose = r1.shouldClose) ∧
    (∀ (w : W) (info : OutChannelPulseInfo nM nC Locus), info.conceptId = some c →
      let (w1, r1) := adp.outChannelPulse w info
      let (w2, r2) := adp.outChannelPulse w { info with budget := lam * info.budget }
      w2 = w1 ∧
      r2.consumed = lam * r1.consumed ∧
      r2.newOutLocus = r1.newOutLocus ∧
      r2.matchList.map (fun m => (m.hitLocus, m.gain)) = r1.matchList.map (fun m => (m.hitLocus, m.gain))) ∧
    (∀ (w : W) (info : OutChannelStreamInfo nM nC Locus), info.conceptId = some c →
      let (w1, r1) := adp.outChannelStream w info
      let (w2, r2) := adp.outChannelStream w { info with budget := lam * info.budget }
      w2 = w1 ∧
      r2.consumed = lam * r1.consumed ∧
      r2.newOutLocus = r1.newOutLocus ∧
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
        have hlt_iff : (lam * best.2 < lam * cur.2) ↔ (best.2 < cur.2) :=
          rat_mul_lt_mul_iff_left hlam
        by_cases h : best.2 < cur.2
        · have hm : lam * best.2 < lam * cur.2 := hlt_iff.mpr h
          simp only [h, hm, ↓reduceIte]
          exact ih cur
        · have hm : ¬ (lam * best.2 < lam * cur.2) := fun hh => h (hlt_iff.mp hh)
          simp only [h, hm, ↓reduceIte]
          exact ih best
    rw [hfold ps p0]


/-! ## Continuous World Adapter Semigroup Coupling -/

section ContinuousWorldCoupling
open scoped FieldOps
variable {α : Type} [F : LinearOrderedField α]

private theorem zipWith_add_map_mul (gains : List α) (r₁ r₂ : α) :
    List.zipWith (· ⊞ ·) (gains.map (fun g => g ⊠ r₁)) (gains.map (fun g => g ⊠ r₂)) =
    gains.map (fun g => g ⊠ (r₁ ⊞ r₂)) := by
  induction gains with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih, F.mul_add]


/-! ## 3. Continuous Adapter + Core 3-Exit Substep Invariance (ARBITRARY `gains : List α`!) -/

/-- Under open buffer sealing (`closing = false` seals `q_after`), coupling ANY rate-homogeneous
    continuous Adapter (`consumed = c_ratio * budget`, **ARBITRARY** `gains : List α`!) to an open
    Skorokhod channel (`Q0 ≥ 0`, continuous inflow `I ≥ 0`, finite bandwidth `b ≥ 0`) across ANY
    step split `dt₁ + dt₂` produces:
    1. IDENTICAL cumulative `FLOW`,
    2. IDENTICAL cumulative `consumed`,
    3. IDENTICAL per-target `MATCH` vector (`List.zipWith (·+·)`) AND total `sumList mu_matches`,
    4. IDENTICAL cumulative `REST`,
    5. IDENTICAL final buffer `q_next`! -/
theorem theorem_continuous_adapter_substep_invariance
    (Q0 I b dt₁ dt₂ w_flow c_ratio : α) (gains : List α)
    (hQ0 : 𝟘 ≼ Q0) (hI : 𝟘 ≼ I) (hb : 𝟘 ≼ b) (h1 : 𝟘 ≼ dt₁) (h2 : 𝟘 ≼ dt₂) :
    let Q1in := Q0 ⊞ (I ⊠ dt₁)
    let dq1  := sliceQty Q1in dt₁ (.finite b)
    let c1   := c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq1)
    let out1 := channelStep Q1in dt₁ w_flow c1 gains (.finite b) false
    let Q2in := out1.q_next ⊞ (I ⊠ dt₂)
    let dq2  := sliceQty Q2in dt₂ (.finite b)
    let c2   := c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq2)
    let out2 := channelStep Q2in dt₂ w_flow c2 gains (.finite b) false
    let QTin := Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))
    let dqT  := sliceQty QTin (dt₁ ⊞ dt₂) (.finite b)
    let cT   := c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dqT)
    let outT := channelStep QTin (dt₁ ⊞ dt₂) w_flow cT gains (.finite b) false
    (out1.mu_flow ⊞ out2.mu_flow = outT.mu_flow) ∧
    (c1 ⊞ c2 = cT) ∧
    (List.zipWith (· ⊞ ·) out1.mu_matches out2.mu_matches = outT.mu_matches) ∧
    (sumList out1.mu_matches ⊞ sumList out2.mu_matches = sumList outT.mu_matches) ∧
    (out1.mu_rest ⊞ out2.mu_rest = outT.mu_rest) ∧
    (out2.q_next = outT.q_next) := by
  have hsk := (OGMR.Theory.bridge_skorokhod_refill_then_slice_exact Q0 I b dt₁ dt₂ hQ0 hI hb h1 h2).2.2
  rcases hsk with ⟨hdq_sum, hq_eq⟩
  have hq1_eq : (channelStep (Q0 ⊞ (I ⊠ dt₁)) dt₁ w_flow
                  (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)))
                  gains (.finite b) false).q_next =
                (Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b) := by
    simp only [channelStep, controlVolumeStep, Bool.false_eq_true, ↓reduceIte]
  have hr_factor : ∀ (x : α), ((𝟙 ⊟ w_flow) ⊠ x) ⊟ (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ x)) =
                              (𝟙 ⊟ c_ratio) ⊠ ((𝟙 ⊟ w_flow) ⊠ x) := fun x => by
    rw [sub_mul (𝟙 : α) c_ratio ((𝟙 ⊟ w_flow) ⊠ x), F.one_mul]
  let dq1 := sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)
  let q1  := (Q0 ⊞ (I ⊠ dt₁)) ⊟ dq1
  let dq2 := sliceQty (q1 ⊞ (I ⊠ dt₂)) dt₂ (.finite b)
  let dqT := sliceQty (Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) (dt₁ ⊞ dt₂) (.finite b)
  have hr_sum :
      (((𝟙 ⊟ w_flow) ⊠ dq1) ⊟ (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq1))) ⊞
      (((𝟙 ⊟ w_flow) ⊠ dq2) ⊟ (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq2))) =
      (((𝟙 ⊟ w_flow) ⊠ dqT) ⊟ (c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dqT))) := by
    rw [hr_factor, hr_factor, hr_factor, ← F.mul_add, ← F.mul_add, hdq_sum]
  dsimp only
  rw [hq1_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [channelStep, controlVolumeStep]; rw [← F.mul_add, hdq_sum]
  · rw [← F.mul_add, ← F.mul_add, hdq_sum]
  · simp only [channelStep, controlVolumeStep, Bool.false_eq_true, ↓reduceIte]
    rw [zipWith_add_map_mul, hr_sum]
  · simp only [channelStep, controlVolumeStep, Bool.false_eq_true, ↓reduceIte]
    rw [sumList_map_mul, sumList_map_mul, sumList_map_mul, ← F.mul_add, hr_sum]
  · simp only [channelStep, controlVolumeStep, Bool.false_eq_true, ↓reduceIte]
    rw [← F.mul_add, hr_sum]
  · simp only [channelStep, controlVolumeStep, Bool.false_eq_true, ↓reduceIte]
    exact hq_eq

/-! ## 4. Coupled Continuous World Adapter ⋈ Channel ⋈ Core Semigroup Theorem -/

/-- Abstract Continuous World Adapter over ANY world state space `W` and field `α`:
    evolves `W` via a continuous 2-parameter semigroup flow `stepW dt consumed w`
    (representing coupled physical time evolution + absorbed measure integral) while
    reporting stationary continuous consumption fraction `c_ratio ∈ [0, 1]` and
    arbitrary match gains `gains` (`∑ gains ≤ 1`). -/
structure ContinuousWorldAdapter (W α : Type) [LinearOrderedField α] where
  stepW     : α → α → W → W
  stepW_add : ∀ dt₁ dt₂ c₁ c₂ w,
    𝟘 ≼ dt₁ → 𝟘 ≼ dt₂ → 𝟘 ≼ c₁ → 𝟘 ≼ c₂ →
    stepW (dt₁ ⊞ dt₂) (c₁ ⊞ c₂) w = stepW dt₂ c₂ (stepW dt₁ c₁ w)
  c_ratio   : α
  gains     : List α
  hc0       : 𝟘 ≼ c_ratio
  hc1       : c_ratio ≼ 𝟙
  hg0       : ∀ g ∈ gains, 𝟘 ≼ g
  hG1       : sumList gains ≼ 𝟙

/-- One coupled open-channel tick (`Refill → ChannelStep → ContinuousWorldAdapter.stepW`). -/
def coupledContinuousStep {W : Type} (adp : ContinuousWorldAdapter W α)
    (I b w_flow : α) (dt : α) (st : W × α) : W × ChannelStepOut α × α :=
  let (w, q0) := st
  let qIn := q0 ⊞ (I ⊠ dt)
  let dq := sliceQty qIn dt (.finite b)
  let c := adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ dq)
  let out := channelStep qIn dt w_flow c adp.gains (.finite b) false
  let w' := adp.stepW dt c w
  (w', out, c)

/-- Consider a continuous Target World $W$ evolving by a two-parameter semigroup flow coupled to an
open bandwidth-sealed channel with stationary consumption fraction $c_{\text{ratio}} \in [0, 1]$
and normalized match gains. Splitting any interval $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$
preserves the final world state, final channel buffer, and cumulative `FLOW`, consumed, per-target
`MATCH`, and `REST` totals, while maintaining per-substep bandwidth compliance
($\le b \cdot \Delta\tau_i$) and exact open-system conservation. -/
@[ogmr_prop adapter_boundary 10 "Coupled Continuous World Semigroup Invariance"]
theorem theorem_coupled_continuous_system_invariance {W : Type}
    (adp : ContinuousWorldAdapter W α)
    (w0 : W) (Q0 I b w_flow dt₁ dt₂ : α)
    (hQ0 : 𝟘 ≼ Q0) (hI : 𝟘 ≼ I) (hb : 𝟘 ≼ b)
    (_hw0 : 𝟘 ≼ w_flow) (hw1 : w_flow ≼ 𝟙)
    (h1 : 𝟘 ≼ dt₁) (h2 : 𝟘 ≼ dt₂) :
    let r1 := coupledContinuousStep adp I b w_flow dt₁ (w0, Q0)
    let r2 := coupledContinuousStep adp I b w_flow dt₂ (r1.1, r1.2.1.q_next)
    let rT := coupledContinuousStep adp I b w_flow (dt₁ ⊞ dt₂) (w0, Q0)
    (r2.1 = rT.1) ∧
    (r2.2.1.q_next = rT.2.1.q_next) ∧
    (r1.2.1.mu_flow ⊞ r2.2.1.mu_flow = rT.2.1.mu_flow) ∧
    (r1.2.2 ⊞ r2.2.2 = rT.2.2) ∧
    (List.zipWith (· ⊞ ·) r1.2.1.mu_matches r2.2.1.mu_matches = rT.2.1.mu_matches) ∧
    (r1.2.1.mu_rest ⊞ r2.2.1.mu_rest = rT.2.1.mu_rest) ∧
    ((((r1.2.1.mu_flow ⊞ r1.2.2) ⊞ sumList r1.2.1.mu_matches) ⊞ r1.2.1.mu_rest) ≼ b ⊠ dt₁) ∧
    ((((r2.2.1.mu_flow ⊞ r2.2.2) ⊞ sumList r2.2.1.mu_matches) ⊞ r2.2.1.mu_rest) ≼ b ⊠ dt₂) ∧
    ((((rT.2.1.mu_flow ⊞ rT.2.2) ⊞ sumList rT.2.1.mu_matches) ⊞ rT.2.1.mu_rest) ⊞ rT.2.1.q_next =
      Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) := by
  have hinv := theorem_continuous_adapter_substep_invariance Q0 I b dt₁ dt₂ w_flow adp.c_ratio adp.gains hQ0 hI hb h1 h2
  dsimp only at hinv
  rcases hinv with ⟨hflow, hc_sum, hmatch_zip, _hmatch_sum, hrest, hq_eq⟩
  have h1mw : 𝟘 ≼ 𝟙 ⊟ w_flow := sub_nonneg_of_le hw1
  have hQ1in0 : 𝟘 ≼ Q0 ⊞ (I ⊠ dt₁) := by
    have := add_le_add hQ0 (F.mul_nonneg hI h1)
    rwa [F.zero_add] at this
  have hdq1_0 : 𝟘 ≼ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b) :=
    le_fmin hQ1in0 (F.mul_nonneg hb h1)
  have hc1_0 : 𝟘 ≼ adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)) :=
    F.mul_nonneg adp.hc0 (F.mul_nonneg h1mw hdq1_0)
  have hq1_0 : 𝟘 ≼ (Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b) :=
    sub_nonneg_of_le (fmin_le_left (Q0 ⊞ (I ⊠ dt₁)) (b ⊠ dt₁))
  have hq1_eq : (channelStep (Q0 ⊞ (I ⊠ dt₁)) dt₁ w_flow
                  (adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)))
                  adp.gains (.finite b) false).q_next =
                (Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b) := by
    simp only [channelStep, controlVolumeStep, Bool.false_eq_true, ↓reduceIte]
  have hQ2in0 : 𝟘 ≼ ((Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)) ⊞ (I ⊠ dt₂) := by
    have := add_le_add hq1_0 (F.mul_nonneg hI h2)
    rwa [F.zero_add] at this
  have hdq2_0 : 𝟘 ≼ sliceQty (((Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)) ⊞ (I ⊠ dt₂)) dt₂ (.finite b) :=
    le_fmin hQ2in0 (F.mul_nonneg hb h2)
  have hc2_0 : 𝟘 ≼ adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠
      sliceQty (((Q0 ⊞ (I ⊠ dt₁)) ⊟ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)) ⊞ (I ⊠ dt₂)) dt₂ (.finite b)) :=
    F.mul_nonneg adp.hc0 (F.mul_nonneg h1mw hdq2_0)
  dsimp only [coupledContinuousStep]
  refine ⟨?_, hq_eq, hflow, hc_sum, hmatch_zip, hrest, ?_, ?_, ?_⟩
  · rw [← hc_sum]
    have hstep := adp.stepW_add dt₁ dt₂
      (adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)))
      (adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty ((channelStep (Q0 ⊞ (I ⊠ dt₁)) dt₁ w_flow
        (adp.c_ratio ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty (Q0 ⊞ (I ⊠ dt₁)) dt₁ (.finite b)))
        adp.gains (.finite b) false).q_next ⊞ (I ⊠ dt₂)) dt₂ (.finite b)))
      w0 h1 h2 hc1_0 (by rw [hq1_eq]; exact hc2_0)
    exact hstep.symm
  · exact (theorem1_open_bandwidth_cap (Q0 ⊞ (I ⊠ dt₁)) dt₁ w_flow _ b adp.gains).2.1
  · exact (theorem1_open_bandwidth_cap _ dt₂ w_flow _ b adp.gains).2.1
  · exact theorem1_conservation (Q0 ⊞ (I ⊠ (dt₁ ⊞ dt₂))) (dt₁ ⊞ dt₂) w_flow _ adp.gains (.finite b) false


end ContinuousWorldCoupling

end OGMR
