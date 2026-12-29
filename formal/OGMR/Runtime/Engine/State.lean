import OGMR.Theory.Field
import OGMR.Theory.Boundary
import OGMR.Theory.Bridge
import OGMR.Theory.Lexicon
import OGMR.Runtime.Ledger
import OGMR.Runtime.Graph
import OGMR.Runtime.Adapter
import OGMR.Spec.Attr

/-!
  # OGMR.Engine.State — Runtime State, Physical Accounting & Unified `RunInv`

  Defines the executable Core runtime state (`RunState`, `VerifiedRun`), physical measure
  accounting (`physicalHeld`), unified invariant `RunInv` (exact open-system ledger conservation
  with derived `physicalHeld`, non-negativity, `ClosedOutZeroQ`, and 1-based collision-free
  `ChannelIdInv`), and shared rational/list clamping & allocation helpers.
-/

namespace OGMR
open scoped FieldOps

inductive RunStatus where
  | active
  | finished
  | cancelled
  deriving DecidableEq, Repr

inductive StepMode where
  | fixed
  | exactSubstep
  deriving DecidableEq, Repr

/-- Every continuous measure stream carries an algebraic `StreamKey` distinguishing its causal
origin: an open entry `IN` channel (`inCh`), a finite-bandwidth internal pipe (`intEdge`), a
world-out `FLOW` stream (`outFlow`), a discrete LIF threshold pulse (`lifPulse`), or an isolated
simultaneous `MATCH` hit slot (`matchSlot`). -/
inductive StreamKey where
  | inCh      (channelId : Nat)
  | intEdge   (edgeId : Nat)
  | outFlow   (channelId : Nat)
  | lifPulse  (nodeIdx : Nat)
  | matchSlot (originChId : Nat) (base : StreamKey) (slotIdx : Nat)
  deriving DecidableEq, Repr

/-- Exact LIF decay parameters `(α, β) ∈ [0, 1]²` for step `dTau`. -/
structure DecayModel where
  eval : Rat → Rat → Rat × Rat

/-- Direct Tier-0 reuse of `OGMR.expTaylor3 (α := Rat)` as the Padé `[0/3]` denominator. -/
abbrev pade03Den (x : Rat) : Rat :=
  OGMR.expTaylor3 x

/-- Direct Tier-0 reuse of `OGMR.Theory.pade03PolyPField (α := Rat)`. -/
abbrev pade03PolyP (x : Rat) : Rat :=
  OGMR.Theory.pade03PolyPField x

/-- Clamped rational Padé `[0/3]` decay factor reusing `OGMR.Theory.pade03AlphaField`. -/
def pade03Alpha (x : Rat) : Rat :=
  if x ≤ 0 then 1 else OGMR.Theory.pade03AlphaField x

/-- Clamped rational Padé `[0/3]` averaging factor reusing `OGMR.Theory.pade03BetaField` (`1` for `x ≤ 0`). -/
def pade03Beta (x : Rat) : Rat :=
  if x ≤ 0 then 1 else OGMR.Theory.pade03BetaField x

theorem pade03Den_rat (x : Rat) :
    pade03Den x = 1 + x + (x * x) / 2 + (x * x * x) / 6 := by
  have h2 : (natCast 2 : Rat) = 2 := by decide +kernel
  have h6 : (natCast 6 : Rat) = 6 := by decide +kernel
  change 1 + x + (x * x) / (natCast 2 : Rat) + ((x * x) * x) / (natCast 6 : Rat) =
         1 + x + (x * x) / 2 + (x * x * x) / 6
  rw [h2, h6]

theorem pade03PolyP_rat (x : Rat) :
    pade03PolyP x = 1 + x / 2 + (x * x) / 6 := by
  have h2 : (natCast 2 : Rat) = 2 := by decide +kernel
  have h6 : (natCast 6 : Rat) = 6 := by decide +kernel
  change 1 + x / (natCast 2 : Rat) + (x * x) / (natCast 6 : Rat) = 1 + x / 2 + (x * x) / 6
  rw [h2, h6]

/-- Positive-real monotone Padé `[0/3]` decay model for `e^{-x}`:
    `α(x) = 1 / (1 + x + x²/2 + x³/6) ∈ (0, 1]`, strictly decreasing to `0` as `x → ∞`. -/
def defaultDecayModel : DecayModel where
  eval := fun gamma dTau =>
    let x := gamma * dTau
    (fclamp (pade03Alpha x) 0 1, fclamp (pade03Beta x) 0 1)

/-- A zero-time refusal blocks a node. A non-consuming MATCH blocks only
    the node and locus already visited, so a mirror can reach a new locus. -/
inductive ZeroVisit (nCV : Nat) (Locus : Type) where
  | node (v : Fin nCV)
  | matchVisit (v : Fin nCV) (loc : Locus)
  deriving DecidableEq, Repr

structure Token (nM nCV : Nat) (Locus : Type) where
  targetNode   : Fin nCV
  measureId    : Fin nM
  amount       : Rat
  refScale     : Rat := 0
  locus        : Locus
  lociWeights  : List (Locus × Rat) := []
  isContinuous : Bool
  streamKey    : StreamKey
  /-- Time remaining at arrival. Continuous input is active on
      [tickDt - remDt, tickDt - remDt + spanDt]. Impulses have zero span. -/
  remDt        : Rat := 0
  spanDt       : Rat := 0
  zeroHops     : Nat := 0
  zeroRejected : List (ZeroVisit nCV Locus) := []
  /-- Only credit-bearing tokens with empty rejection history add clean LIF charge.
      A mixed firing clears the history for one retry but spends its credit. -/
  cleanCredit  : Bool := true
  deriving Repr

/-- Arrival within a tick. Zero span denotes an impulse. -/
structure IntArrival (Locus : Type) where
  remDt : Rat
  spanDt : Rat
  amount : Rat
  locus : Locus
  deriving Repr

/-- Finite-bandwidth internal Skorokhod pipe buffer, keyed strictly by unique `edgeId : Nat`. -/
structure IntBuf (nM nCV : Nat) (Locus : Type) where
  edgeId      : Nat
  targetNode  : Fin nCV
  measureId   : Fin nM
  bandwidth   : Bandwidth Rat
  q           : Rat
  locus       : Locus
  pendingLoci : List (Locus × Rat) := []
  availDt     : Rat := 0
  arrivals    : List (IntArrival Locus) := []
  deriving Repr

structure InChState (nM nCV : Nat) (Locus : Type) where
  channelId         : ChannelId
  targetNode        : Fin nCV
  measureId         : Fin nM
  topoB             : Bandwidth Rat := .infinite
  bandwidth         : Bandwidth Rat := .infinite
  inLocus           : Locus
  outLocus          : Locus
  hasCustomOutLocus : Bool := false
  closed            : Bool
  deriving Repr

def InChState.effOutLocus {nM nCV : Nat} {Locus : Type} (c : InChState nM nCV Locus) : Locus :=
  if c.hasCustomOutLocus then c.outLocus else c.inLocus

structure OutChState (nM nC nCV : Nat) (Locus : Type) where
  channelId         : ChannelId
  nodeId            : Fin nCV
  measureId         : Fin nM
  conceptId         : Fin nC
  params            : List Rat := []
  flowKind          : FlowKind := .continuous
  bandwidth         : Bandwidth Rat := .infinite
  q                 : Rat
  refScale          : Rat := 0
  inLocus           : Locus
  outLocus          : Locus
  hasCustomOutLocus : Bool := false
  streamKey         : Option StreamKey
  flowStreamKey     : StreamKey
  fedThisTick        : Bool
  steppedThisTick    : Bool := false
  dischargedThisTick : Rat := 0
  closed             : Bool
  availDt           : Rat := 0
  activeSpan        : Rat := 0
  arrivals          : List (IntArrival Locus) := []
  zeroHops          : Nat := 0
  zeroRejected      : List (ZeroVisit nCV Locus) := []
  deriving Repr

def OutChState.effOutLocus {nM nC nCV : Nat} {Locus : Type} (c : OutChState nM nC nCV Locus) : Locus :=
  if c.hasCustomOutLocus then c.outLocus else c.inLocus

inductive UnhandledKey where
  | nodeLeak    (nodeIdx : Nat)
  | convLoss    (targetNodeIdx : Nat) (fromM : Nat) (toM : Nat) (streamKey : StreamKey)
  | matchSpill  (nodeIdx : Nat) (matchIdx : Nat) (streamKey : StreamKey)
  | restSpill   (nodeIdx : Nat) (streamKey : StreamKey)
  | routerSpill (nodeIdx : Nat) (streamKey : StreamKey)
  deriving DecidableEq, Repr

/-- Persistent terminal `OUT(NONE)` stream state (zero buffered measure in Core;
    per-tick unhandled chunks coalesce in `pendingAmt` and flush in at most one `outChannelStream` per tick,
    without calling `outChannelOpen` or `outChannelClose`). -/
structure UnhandledChState (nM : Nat) (Locus : Type) where
  channelId   : ChannelId
  key         : UnhandledKey
  measureId   : Fin nM
  inLocus     : Locus
  fedThisTick : Bool
  closed      : Bool
  pendingAmt  : Rat := 0
  pendingDt   : Rat := 0
  deriving Repr

structure RunConfig where
  maxActivationsPerStep : Nat := 65536
  decayModel            : DecayModel := defaultDecayModel
  quantumEpsilon        : Rat := (1 : Rat) / 1000000000
  stepMode              : StepMode := .fixed

def recordTransientRange (prev : List (Nat × Nat)) (startId endId originNode : Nat) : List (Nat × Nat) :=
  prev ++ (List.range (endId - startId)).map (fun k => (startId + k, originNode))

structure RunState (nM nC nCV : Nat) (Locus : Type) where
  runId               : Nat := 1
  status              : RunStatus
  inEntriesOpened     : Bool := false
  initLocus           : Locus
  sourceTag           : Nat := 0
  nextChannelId       : ChannelId
  nodeAcc             : Fin nCV → Rat
  nodeLocus           : Fin nCV → Option Locus
  nodeDecayedDt       : Fin nCV → Rat := fun _ => 0
  nodeCleanAcc        : Fin nCV → Rat := fun _ => 0
  nodeZeroRejected    : Fin nCV → List (ZeroVisit nCV Locus) := fun _ => []
  intBufs             : List (IntBuf nM nCV Locus)
  inChannels          : List (InChState nM nCV Locus)
  outChannels         : List (OutChState nM nC nCV Locus)
  unhandledChs        : List (UnhandledChState nM Locus) := []
  transientOrigins    : List (Nat × Nat) := []
  pendingTokens       : List (Token nM nCV Locus)
  ledger              : Fin nM → MeasureLedger Rat

/-! ## Physical Measure Accounting, Channel Slot Invariant & Unified `RunInv` -/

abbrev sumByMeasure {α : Type} {nM : Nat} (meas : α → Fin nM) (qty : α → Rat)
    (xs : List α) (m : Fin nM) : Rat :=
  xs.foldl (fun acc x => if meas x = m then acc + qty x else acc) 0

def sumNodesAcc {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    (nodeAcc : Fin nCV → Rat) (m : Fin nM) : Rat :=
  (List.finRange nCV).foldl (fun acc v => if (cg.nodes v).measure = m then acc + nodeAcc v else acc) 0

def sumIntBufs {nM nCV : Nat} {Locus : Type} (bufs : List (IntBuf nM nCV Locus)) (m : Fin nM) : Rat :=
  sumByMeasure IntBuf.measureId IntBuf.q bufs m

def sumOutBufs {nM nC nCV : Nat} {Locus : Type} (chs : List (OutChState nM nC nCV Locus)) (m : Fin nM) : Rat :=
  sumByMeasure OutChState.measureId OutChState.q chs m

def sumTokens {nM nCV : Nat} {Locus : Type} (toks : List (Token nM nCV Locus)) (m : Fin nM) : Rat :=
  sumByMeasure Token.measureId Token.amount toks m

def physicalHeld {nM nC nCV : Nat} {Locus : Type} (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (m : Fin nM) : Rat :=
  sumNodesAcc cg r.nodeAcc m +
  sumIntBufs r.intBufs m +
  sumOutBufs r.outChannels m +
  sumTokens r.pendingTokens m

def allRunChannelIds {nM nC nCV : Nat} {Locus : Type} (r : RunState nM nC nCV Locus) : List Nat :=
  (r.inChannels.map InChState.channelId) ++
  (r.outChannels.map OutChState.channelId) ++
  (r.unhandledChs.map UnhandledChState.channelId)

def IdsValid (nextId : Nat) (ids : List Nat) : Prop :=
  1 ≤ nextId ∧ (∀ cid ∈ ids, 1 ≤ cid ∧ cid < nextId) ∧ ids.Nodup

def ChannelIdInv {nM nC nCV : Nat} {Locus : Type} (r : RunState nM nC nCV Locus) : Prop :=
  IdsValid r.nextChannelId (allRunChannelIds r)

def LedgerNonneg (L : MeasureLedger Rat) : Prop :=
  (0 : Rat) ≤ L.inflow ∧ (0 : Rat) ≤ L.convIn ∧ (0 : Rat) ≤ L.convOut ∧
  (0 : Rat) ≤ L.absorbed ∧ (0 : Rat) ≤ L.unhandled ∧ (0 : Rat) ≤ L.cancelled

/-- Every buffered persistent `OUT(NONE)` channel carries non-negative pending amount and duration. -/
def UnhandledNonneg {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) : Prop :=
  ∀ u ∈ r.unhandledChs, (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt

def RunNonneg {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) : Prop :=
  (∀ v : Fin nCV, (0 : Rat) ≤ r.nodeAcc v ∧
    0 ≤ r.nodeCleanAcc v ∧ r.nodeCleanAcc v ≤ r.nodeAcc v) ∧
  (∀ b ∈ r.intBufs, (0 : Rat) ≤ b.q) ∧
  (∀ c ∈ r.outChannels, (0 : Rat) ≤ c.q) ∧
  (∀ t ∈ r.pendingTokens, (0 : Rat) ≤ t.amount) ∧
  (∀ m : Fin nM, LedgerNonneg (r.ledger m)) ∧
  UnhandledNonneg r

def ClosedOutZeroQ {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) : Prop :=
  ∀ c ∈ r.outChannels, c.closed = true → c.q = 0

/-- Every runtime step advances an active Run deterministically through a 4-stage pipeline:

- **Stage 0 (Open & Reset)**: On the first step, opens all automatic `IN` channels in canonical
  order via `inChannelOpen` (with read-only `topologyBandwidth`, optional effective bandwidth $B_{\text{eff}}$,
  isolated `inLocus` / `outLocus` fibers, and optional immediate close). Resets per-tick flags and
  resolves any carried cascades.
- **Stage 1 (Inflow & Synchronous Cascade)**: Steps every open `IN` channel via `inChannelStep` regardless
  of $\Delta\tau$ (with `budget = 0` at $\Delta\tau = 0$, clamping `supply` to $[0, \text{budget}]$,
  always emitting `CONTINUOUS` inflow), decays sub-threshold LIF nodes (in `FIXED` mode), and
  resolves zero-latency conversions, routers, and threshold fires.
- **Stage 2 (Condensation-DAG Causal Wave & Terminal Flush)**: Advances ready internal buffers
  ($\Delta\tau > 0$) and open `OUT(concept)` channels (`!closed`, `!steppedThisTick`, `q > 0`,
  with remaining per-tick finite bandwidth on revisits) in
  condensation-DAG causal rank order via bandwidth-sliced `outChannelPulse` (instantaneous `PULSE` with
  $B_{\text{eff}} = +\infty$, always closing `DEPLETED`) or `outChannelStream` (continuous streams and
  finite-bandwidth carriers), applies remaining sub-interval decay (in `EXACT_SUBSTEP` mode), and
  flushes coalesced continuous `OUT(NONE)` sinks via `outChannelStream` (`conceptId = none`).
- **Stage 3 (Drain Close & Termination)**: Closes genuinely depleted boundary channels (`outChannelClose`
  only for `OUT(concept)`, preserving continuous channels across $\Delta\tau = 0$); if no open
  channels, buffered measure, ready LIF nodes, or active decaying accumulators remain, flushes any
  unreachable non-leaking dead-state
  accumulators to `OUT(NONE)` and transitions to `FINISHED`.

Every primitive and stage inductively preserves the complete unified `RunInv`: exact open-system
ledger conservation against derived physical `held`, universal non-negativity (including
`UnhandledNonneg`), `ClosedOutZeroQ`, and 1-based monotonic collision-free channel ID allocation
(`ChannelIdInv`). -/
def RunInv {nM nC nCV : Nat} {Locus : Type} (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) : Prop :=
  (∀ m : Fin nM, LedgerBalanced (r.ledger m) (physicalHeld cg r m)) ∧
  RunNonneg r ∧
  ClosedOutZeroQ r ∧
  ChannelIdInv r

def AllBoundaryClosed {nM nC nCV : Nat} {Locus : Type} (r : RunState nM nC nCV Locus) : Prop :=
  (∀ c ∈ r.inChannels, c.closed = true) ∧
  (∀ c ∈ r.outChannels, c.closed = true) ∧
  (∀ c ∈ r.unhandledChs, c.closed = true)

structure VerifiedRun {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (W Locus : Type) where
  world : W
  run   : RunState nM nC nCV Locus
  inv   : RunInv cg run

/-- Derived held measure for a verified run, computed directly from physical runtime state. -/
@[inline] def VerifiedRun.held {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (m : Fin nM) : Rat :=
  physicalHeld cg vr.run m

theorem VerifiedRun.ext {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    {a b : VerifiedRun cg W Locus} (hw : a.world = b.world) (hr : a.run = b.run) : a = b := by
  cases a; cases b; cases hw; cases hr; rfl

/-! ## Compact Algebraic, Order & List Accounting Helpers -/

theorem r_rearr4 (x y z w : Rat) : x + y + z + w = x + z + (y + w) := by
  rw [Rat.add_assoc x y z, Rat.add_comm y z, ← Rat.add_assoc x z y, Rat.add_assoc (x + z) y w]

theorem r_shift_d4 (N I O S d : Rat) : (N + d) + I + O + S = N + I + O + (d + S) := by grind

theorem r_shift_end4 (N I O S d : Rat) : (N + d) + I + O + S = N + I + O + S + d := by
  rw [r_shift_d4, Rat.add_comm d S, ← Rat.add_assoc]

theorem r_sub_eq_add_neg (a b : Rat) : a - b = a + -b := Rat.sub_eq_add_neg a b

theorem r_add_sub_cancel (a b : Rat) : (a + b) - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

theorem r_sub_add_cancel (a b : Rat) : (a - b) + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-b) b, Rat.add_neg_cancel, Rat.add_zero]

theorem r_add_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) ≤ b) : (0 : Rat) ≤ a + b := by
  have h : (0 : Rat) + 0 ≤ a + b := add_le_add (α := Rat) ha hb
  rw [Rat.zero_add] at h
  exact h

theorem r_sub_nonneg {a b : Rat} (h : b ≤ a) : (0 : Rat) ≤ a - b :=
  sub_nonneg_of_le (α := Rat) h

theorem r_settle_lhs (c x1 x2 x3 x4 y1 y2 y3 : Rat) :
    (c + (((x1 + x2) + x3) + x4)) + ((y1 + y2) + y3) =
    ((((x1 + y1) + c) + (x2 + y2)) + (x3 + y3)) + x4 := by
  grind

theorem foldl_add_shift {β : Type} (f : β → Rat) (xs : List β) (init : Rat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + f x), ih (f x), Rat.add_assoc]

theorem foldl_ite_add_shift {β : Type} (p : β → Prop) [DecidablePred p]
    (f : β → Rat) (xs : List β) (init : Rat) :
    xs.foldl (fun acc x => if p x then acc + f x else acc) init =
    init + xs.foldl (fun acc x => if p x then acc + f x else acc) 0 := by
  have h1 : (fun acc x => if p x then acc + f x else acc) =
            (fun acc x => acc + if p x then f x else 0) := by
    funext acc x
    split <;> simp [Rat.add_zero]
  rw [h1]
  exact foldl_add_shift (fun x => if p x then f x else 0) xs init

theorem foldl_ite_nonneg {β : Type} (p : β → Prop) [DecidablePred p]
    (f : β → Rat) (xs : List β) (hf : ∀ x ∈ xs, (0 : Rat) ≤ f x) :
    (0 : Rat) ≤ xs.foldl (fun acc x => if p x then acc + f x else acc) 0 := by
  have hgen : ∀ (l : List β) (init : Rat), (0 : Rat) ≤ init → (∀ x ∈ l, (0 : Rat) ≤ f x) →
      (0 : Rat) ≤ l.foldl (fun acc x => if p x then acc + f x else acc) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hl
      simp only [List.foldl_cons]
      apply ih _ _ (fun y hy => hl y (List.Mem.tail _ hy))
      split
      · exact r_add_nonneg hi (hl x (List.Mem.head _))
      · exact hi
  exact hgen xs 0 Rat.le_refl hf

theorem physicalHeld_nonneg {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus)
    (hnn : RunNonneg r) (m : Fin nM) :
    (0 : Rat) ≤ physicalHeld cg r m := by
  unfold physicalHeld sumNodesAcc sumIntBufs sumOutBufs sumTokens
  exact r_add_nonneg
    (r_add_nonneg
      (r_add_nonneg
        (foldl_ite_nonneg _ _ _ (fun v _ => (hnn.1 v).1))
        (foldl_ite_nonneg _ _ _ hnn.2.1))
      (foldl_ite_nonneg _ _ _ hnn.2.2.1))
    (foldl_ite_nonneg _ _ _ hnn.2.2.2.1)

theorem sumByMeasure_cons {α : Type} {nM : Nat} (meas : α → Fin nM) (qty : α → Rat)
    (x : α) (xs : List α) (m : Fin nM) :
    sumByMeasure meas qty (x :: xs) m = (if meas x = m then qty x else 0) + sumByMeasure meas qty xs m := by
  simp only [List.foldl_cons]
  split
  · rw [Rat.zero_add, foldl_ite_add_shift]
  · rw [Rat.zero_add]

theorem sumByMeasure_append {α : Type} {nM : Nat} (meas : α → Fin nM) (qty : α → Rat)
    (xs1 xs2 : List α) (m : Fin nM) :
    sumByMeasure meas qty (xs1 ++ xs2) m = sumByMeasure meas qty xs1 m + sumByMeasure meas qty xs2 m := by
  induction xs1 with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumByMeasure_cons, ih, Rat.add_assoc]

theorem sumByMeasure_zero {α : Type} {nM : Nat} (meas : α → Fin nM) (qty : α → Rat)
    (xs : List α) (m : Fin nM) (h : ∀ x ∈ xs, qty x = 0) :
    sumByMeasure meas qty xs m = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumByMeasure_cons, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
    split <;> exact Rat.add_zero 0

theorem sumByMeasure_map {α : Type} {nM : Nat} (meas : α → Fin nM) (qty : α → Rat)
    {f : α → α} {xs : List α} {m : Fin nM}
    (hf : ∀ x, meas (f x) = meas x ∧ qty (f x) = qty x) :
    sumByMeasure meas qty (xs.map f) m = sumByMeasure meas qty xs m := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumByMeasure_cons, (hf x).1, (hf x).2, ih]

theorem sumTokens_cons {nM nCV : Nat} {Locus : Type}
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) (m : Fin nM) :
    sumTokens (t :: ts) m = (if t.measureId = m then t.amount else 0) + sumTokens ts m :=
  sumByMeasure_cons _ _ t ts m

theorem sumTokens_append {nM nCV : Nat} {Locus : Type}
    (ts1 ts2 : List (Token nM nCV Locus)) (m : Fin nM) :
    sumTokens (ts1 ++ ts2) m = sumTokens ts1 m + sumTokens ts2 m :=
  sumByMeasure_append _ _ ts1 ts2 m

theorem sumIntBufs_cons {nM nCV : Nat} {Locus : Type}
    (b : IntBuf nM nCV Locus) (bs : List (IntBuf nM nCV Locus)) (m : Fin nM) :
    sumIntBufs (b :: bs) m = (if b.measureId = m then b.q else 0) + sumIntBufs bs m :=
  sumByMeasure_cons _ _ b bs m

theorem sumIntBufs_append {nM nCV : Nat} {Locus : Type}
    (bs1 bs2 : List (IntBuf nM nCV Locus)) (m : Fin nM) :
    sumIntBufs (bs1 ++ bs2) m = sumIntBufs bs1 m + sumIntBufs bs2 m :=
  sumByMeasure_append _ _ bs1 bs2 m

theorem sumOutBufs_cons {nM nC nCV : Nat} {Locus : Type}
    (c : OutChState nM nC nCV Locus) (cs : List (OutChState nM nC nCV Locus)) (m : Fin nM) :
    sumOutBufs (c :: cs) m = (if c.measureId = m then c.q else 0) + sumOutBufs cs m :=
  sumByMeasure_cons _ _ c cs m

theorem sumOutBufs_append {nM nC nCV : Nat} {Locus : Type}
    (cs1 cs2 : List (OutChState nM nC nCV Locus)) (m : Fin nM) :
    sumOutBufs (cs1 ++ cs2) m = sumOutBufs cs1 m + sumOutBufs cs2 m :=
  sumByMeasure_append _ _ cs1 cs2 m

theorem sumNodesAcc_update {nM nC nCV : Nat}
    (cg : CoreGraph nM nC nCV) (acc : Fin nCV → Rat) (v0 : Fin nCV) (delta : Rat) (m : Fin nM) :
    sumNodesAcc cg (fun v => if v = v0 then acc v + delta else acc v) m =
    sumNodesAcc cg acc m + (if (cg.nodes v0).measure = m then delta else 0) := by
  unfold sumNodesAcc
  have hgen : ∀ (l : List (Fin nCV)), l.Nodup →
      l.foldl (fun a v => if (cg.nodes v).measure = m then a + (if v = v0 then acc v + delta else acc v) else a) 0 =
      l.foldl (fun a v => if (cg.nodes v).measure = m then a + acc v else a) 0 +
      (if v0 ∈ l ∧ (cg.nodes v0).measure = m then delta else 0) := by
    intro l
    induction l with
    | nil => simp [Rat.add_zero]
    | cons v vs ih =>
      intro hnd
      have hnd_cons := List.nodup_cons.mp hnd
      have hih := ih hnd_cons.2
      simp only [List.foldl_cons]
      rw [foldl_ite_add_shift (p := fun x => (cg.nodes x).measure = m) (f := fun x => if x = v0 then acc x + delta else acc x)]
      rw [foldl_ite_add_shift (p := fun x => (cg.nodes x).measure = m) (f := fun x => acc x)]
      rw [hih]
      by_cases hvv0 : v = v0
      · subst hvv0
        have hnotmem : v ∉ vs := hnd_cons.1
        simp only [↓reduceIte, List.mem_cons, true_or, true_and, hnotmem, false_and]
        by_cases hm : (cg.nodes v).measure = m
        · simp only [hm, ↓reduceIte, Rat.zero_add, Rat.add_zero]
          rw [Rat.add_assoc, Rat.add_comm delta, ← Rat.add_assoc]
        · simp only [hm, ↓reduceIte, Rat.zero_add, Rat.add_zero]
      · have hmem_iff : (v0 ∈ v :: vs) ↔ (v0 ∈ vs) := by
          simp only [List.mem_cons]
          exact ⟨fun h => h.resolve_left (fun he => hvv0 he.symm), Or.inr⟩
        simp only [hvv0, ↓reduceIte, hmem_iff]
        by_cases hm : (cg.nodes v).measure = m
        · simp only [hm, ↓reduceIte, Rat.zero_add, Rat.add_assoc]
        · simp only [hm, ↓reduceIte, Rat.zero_add]
  have hfin := hgen (List.finRange nCV) (List.nodup_finRange nCV)
  simp only [List.mem_finRange, true_and] at hfin
  exact hfin

/-! ## Safe Clamping, Flow/Edge Allocation & Pure Ledger Non-Negativity -/

abbrev clampNonneg (x : Rat) : Rat := fclampNonneg x

theorem clampNonneg_nonneg (x : Rat) : (0 : Rat) ≤ clampNonneg x :=
  le_fmax_left (α := Rat) 0 x

theorem clampNonneg_of_nonneg {x : Rat} (h : (0 : Rat) ≤ x) : clampNonneg x = x :=
  fmax_eq_right (α := Rat) h

theorem clampNonneg_of_nonpos {x : Rat} (h : x ≤ 0) : clampNonneg x = 0 :=
  fmax_eq_left (α := Rat) h

theorem r_fclamp_bounds {x lo hi : Rat} (h : lo ≤ hi) : lo ≤ fclamp x lo hi ∧ fclamp x lo hi ≤ hi :=
  fclamp_bounds (α := Rat) h

def clampBandwidth (B : Bandwidth Rat) : Bandwidth Rat :=
  match B with
  | .infinite => .infinite
  | .finite b => .finite (clampNonneg b)

theorem clampBandwidth_nonneg (B : Bandwidth Rat) :
    match clampBandwidth B with | .finite b => (0 : Rat) ≤ b | .infinite => True := by
  cases B with
  | infinite => trivial
  | finite b => exact clampNonneg_nonneg b

theorem sliceQty_bounds {Q dt : Rat} (B : Bandwidth Rat) (hQ : (0 : Rat) ≤ Q) (hdt : (0 : Rat) ≤ dt) :
    (0 : Rat) ≤ sliceQty Q dt (clampBandwidth B) ∧ sliceQty Q dt (clampBandwidth B) ≤ Q := by
  cases B with
  | infinite => exact ⟨hQ, Rat.le_refl⟩
  | finite b =>
    dsimp only [clampBandwidth, sliceQty]
    exact ⟨le_fmin (α := Rat) hQ (Rat.mul_nonneg (clampNonneg_nonneg b) hdt), fmin_le_left (α := Rat) Q _⟩

def normalizeMatches {Locus : Type} (ms : List (MatchReport Locus)) : List (MatchReport Locus) :=
  let nonneg := ms.map (fun r => { r with gain := clampNonneg r.gain })
  let total : Rat := sumList (nonneg.map (·.gain))
  if total ≤ 1 then nonneg
  else nonneg.map (fun r => { r with gain := r.gain / total })

theorem normalizeMatches_bounds {Locus : Type} (ms : List (MatchReport Locus)) :
    (∀ g ∈ (normalizeMatches ms).map (·.gain), (0 : Rat) ≤ g) ∧
    sumList ((normalizeMatches ms).map (·.gain)) ≤ 1 := by
  let nonneg := ms.map (fun r => { r with gain := clampNonneg r.gain })
  let total : Rat := sumList (nonneg.map (·.gain))
  have hnn : ∀ r ∈ nonneg, (0 : Rat) ≤ r.gain := by
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨r0, _, rfl⟩
    exact clampNonneg_nonneg r0.gain
  change (∀ g ∈ (if total ≤ 1 then nonneg else nonneg.map (fun r => { r with gain := r.gain / total })).map (·.gain), (0 : Rat) ≤ g) ∧
         sumList ((if total ≤ 1 then nonneg else nonneg.map (fun r => { r with gain := r.gain / total })).map (·.gain)) ≤ 1
  by_cases htot : total ≤ 1
  · simp only [htot, ↓reduceIte]
    refine ⟨?_, htot⟩
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨r, hr, rfl⟩
    exact hnn r hr
  · simp only [htot, ↓reduceIte]
    have hgt1 : (1 : Rat) < total := Rat.not_le.mp htot
    have h1le : (1 : Rat) ≤ total := Rat.le_of_lt hgt1
    have h0le : (0 : Rat) ≤ total := Rat.le_trans (show (0 : Rat) ≤ 1 by decide +kernel) h1le
    have hne0 : total ≠ 0 := fun he => htot (by rw [he]; decide +kernel)
    have hinv_pos := OGMR.inv_pos (α := Rat) ⟨h0le, hne0.symm⟩
    refine ⟨?_, ?_⟩
    · intro g hg
      rw [List.mem_map] at hg
      rcases hg with ⟨r, hr, rfl⟩
      rw [List.mem_map] at hr
      rcases hr with ⟨r1, hr1, rfl⟩
      dsimp only
      rw [Rat.div_def]
      exact Rat.mul_nonneg (hnn r1 hr1) hinv_pos.1
    · have hmap : ∀ (xs : List (MatchReport Locus)),
          (xs.map (fun r => { r with gain := r.gain / total })).map (·.gain) =
          (xs.map (·.gain)).map (fun g => g * total⁻¹) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons]; rw [ih, Rat.div_def]
      rw [hmap nonneg]
      have hsm := sumList_map_mul (α := Rat) (nonneg.map (·.gain)) total⁻¹
      change sumList ((nonneg.map (·.gain)).map (fun g => g * total⁻¹)) = total * total⁻¹ at hsm
      rw [hsm, Rat.mul_inv_cancel total hne0]
      exact Rat.le_refl

def allocateEdges {nCV : Nat} (es : List (CoreEdge nCV)) (amt : Rat) :
    List (CoreEdge nCV × Rat) × Rat :=
  let clean := es.map (fun e => (e, clampNonneg e.weight))
  let W : Rat := clean.foldl (fun acc p => acc + p.2) 0
  if W ≤ 1 then
    (clean.map (fun p => (p.1, p.2 * amt)), (1 - W) * amt)
  else
    (clean.map (fun p => (p.1, (p.2 / W) * amt)), 0)

theorem foldl_map_mul_snd {nCV : Nat} (l : List (CoreEdge nCV × Rat)) (k : Rat) :
    (l.map (fun p => (p.1, p.2 * k))).foldl (fun acc p => acc + p.2) 0 =
    l.foldl (fun acc p => acc + p.2) 0 * k := by
  induction l with
  | nil => simp [Rat.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, Rat.zero_add]
    rw [foldl_add_shift (fun p : CoreEdge nCV × Rat => p.2) (xs.map _) (x.2 * k)]
    rw [foldl_add_shift (fun p : CoreEdge nCV × Rat => p.2) xs x.2]
    rw [ih, Rat.add_mul]

theorem allocateEdges_sum {nCV : Nat} (es : List (CoreEdge nCV)) (amt : Rat) :
    let res := allocateEdges es amt
    res.1.foldl (fun acc p => acc + p.2) 0 + res.2 = amt := by
  unfold allocateEdges
  dsimp only
  let clean := es.map (fun e => (e, clampNonneg e.weight))
  let W : Rat := clean.foldl (fun acc p => acc + p.2) 0
  change (if W ≤ 1 then (clean.map (fun p => (p.1, p.2 * amt)), (1 - W) * amt)
          else (clean.map (fun p => (p.1, (p.2 / W) * amt)), 0)).1.foldl (fun acc p => acc + p.2) 0 +
         (if W ≤ 1 then (clean.map (fun p => (p.1, p.2 * amt)), (1 - W) * amt)
          else (clean.map (fun p => (p.1, (p.2 / W) * amt)), 0)).2 = amt
  by_cases hW : W ≤ 1
  · simp only [hW, ↓reduceIte, foldl_map_mul_snd]
    rw [← Rat.add_mul, Rat.add_comm W (1 - W), r_sub_add_cancel, Rat.one_mul]
  · simp only [hW, ↓reduceIte, Rat.add_zero]
    have hWne : W ≠ 0 := fun h => hW (by rw [h]; decide +kernel)
    have hdiv : clean.map (fun p => (p.1, (p.2 / W) * amt)) =
                clean.map (fun p => (p.1, p.2 * (amt / W))) := by
      apply List.map_congr_left
      intro p _
      simp only [Prod.mk.injEq, true_and]
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm W⁻¹ amt]
    rw [hdiv, foldl_map_mul_snd, Rat.div_def, Rat.mul_comm amt W⁻¹, ← Rat.mul_assoc,
        Rat.mul_inv_cancel W hWne, Rat.one_mul]

theorem allocateEdges_nonneg {nCV : Nat} (es : List (CoreEdge nCV)) {amt : Rat} (hamt : (0 : Rat) ≤ amt) :
    (∀ p ∈ (allocateEdges es amt).1, (0 : Rat) ≤ p.2) ∧ (0 : Rat) ≤ (allocateEdges es amt).2 := by
  unfold allocateEdges
  let clean := es.map (fun e => (e, clampNonneg e.weight))
  let W : Rat := clean.foldl (fun acc p => acc + p.2) 0
  change (∀ p ∈ (if W ≤ 1 then (clean.map (fun p => (p.1, p.2 * amt)), (1 - W) * amt)
                 else (clean.map (fun p => (p.1, (p.2 / W) * amt)), 0)).1, (0 : Rat) ≤ p.2) ∧
         (0 : Rat) ≤ (if W ≤ 1 then (clean.map (fun p => (p.1, p.2 * amt)), (1 - W) * amt)
                      else (clean.map (fun p => (p.1, (p.2 / W) * amt)), 0)).2
  by_cases hW : W ≤ 1
  · simp only [hW, ↓reduceIte]
    refine ⟨?_, Rat.mul_nonneg (r_sub_nonneg hW) hamt⟩
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨e, _, rfl⟩
    exact Rat.mul_nonneg (clampNonneg_nonneg e.weight) hamt
  · simp only [hW, ↓reduceIte]
    have hgt1 : (1 : Rat) < W := Rat.not_le.mp hW
    have h0le : (0 : Rat) ≤ W := Rat.le_trans (show (0 : Rat) ≤ 1 by decide +kernel) (Rat.le_of_lt hgt1)
    have hWne : W ≠ 0 := fun he => hW (by rw [he]; decide +kernel)
    have hWinv := OGMR.inv_pos (α := Rat) ⟨h0le, hWne.symm⟩
    refine ⟨?_, Rat.le_refl⟩
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨e, _, rfl⟩
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (clampNonneg_nonneg e.weight) hWinv.1) hamt

theorem ledgerInflow_nonneg {n : Nat}
    (ledgers : Fin n → MeasureLedger Rat) (hprev : ∀ m, LedgerNonneg (ledgers m))
    (m0 : Fin n) {s : Rat} (hs : (0 : Rat) ≤ s) :
    ∀ m, LedgerNonneg (ledgerInflow ledgers m0 s m) := by
  intro m; unfold ledgerInflow
  by_cases hm : m = m0
  · subst hm; have hp := hprev m; simp only [↓reduceIte]
    exact ⟨r_add_nonneg hp.1 hs, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · simp only [hm, ↓reduceIte]; exact hprev m

theorem ledgerUnhandled_nonneg {n : Nat}
    (ledgers : Fin n → MeasureLedger Rat) (hprev : ∀ m, LedgerNonneg (ledgers m))
    (m0 : Fin n) {delta : Rat} (hd : (0 : Rat) ≤ delta) :
    ∀ m, LedgerNonneg (ledgerUnhandled ledgers m0 delta m) := by
  intro m; unfold ledgerUnhandled
  by_cases hm : m = m0
  · subst hm; have hp := hprev m; simp only [↓reduceIte]
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, r_add_nonneg hp.2.2.2.2.1 hd, hp.2.2.2.2.2⟩
  · simp only [hm, ↓reduceIte]; exact hprev m

theorem ledgerCancel_nonneg {n : Nat}
    (ledgers : Fin n → MeasureLedger Rat) (hprev : ∀ m, LedgerNonneg (ledgers m))
    (m0 : Fin n) {delta : Rat} (hd : (0 : Rat) ≤ delta) :
    ∀ m, LedgerNonneg (ledgerCancel ledgers m0 delta m) := by
  intro m; unfold ledgerCancel
  by_cases hm : m = m0
  · subst hm; have hp := hprev m; simp only [↓reduceIte]
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, r_add_nonneg hp.2.2.2.2.2 hd⟩
  · simp only [hm, ↓reduceIte]; exact hprev m

theorem ledgerConvertHop_nonneg {n : Nat}
    (ledgers : Fin n → MeasureLedger Rat) (hprev : ∀ m, LedgerNonneg (ledgers m))
    (u v : Fin n) {rate loss mu : Rat}
    (hr : (0 : Rat) ≤ rate) (hl0 : (0 : Rat) ≤ loss) (hl1 : loss ≤ 1) (hmu : (0 : Rat) ≤ mu) :
    ∀ m, LedgerNonneg (ledgerConvertHop ledgers u v rate loss mu m) := by
  intro m
  have hp := hprev m
  have hco : (0 : Rat) ≤ (1 - loss) * mu := Rat.mul_nonneg (r_sub_nonneg hl1) hmu
  have hun : (0 : Rat) ≤ loss * mu := Rat.mul_nonneg hl0 hmu
  have hci : (0 : Rat) ≤ rate * mu := Rat.mul_nonneg hr hmu
  dsimp only [ledgerConvertHop]
  by_cases hmu_eq : m = u
  · simp only [hmu_eq, ↓reduceIte]
    by_cases hmv_eq : u = v
    · simp only [hmv_eq, ↓reduceIte]
      rw [← hmv_eq, ← hmu_eq]
      exact ⟨hp.1, r_add_nonneg hp.2.1 hci, r_add_nonneg hp.2.2.1 hco, hp.2.2.2.1, r_add_nonneg hp.2.2.2.2.1 hun, hp.2.2.2.2.2⟩
    · simp only [hmv_eq, ↓reduceIte]
      rw [← hmu_eq]
      exact ⟨hp.1, hp.2.1, r_add_nonneg hp.2.2.1 hco, hp.2.2.2.1, r_add_nonneg hp.2.2.2.2.1 hun, hp.2.2.2.2.2⟩
  · simp only [hmu_eq, ↓reduceIte]
    by_cases hmv_eq : m = v
    · simp only [hmv_eq, ↓reduceIte]
      rw [← hmv_eq]
      exact ⟨hp.1, r_add_nonneg hp.2.1 hci, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    · simp only [hmv_eq, ↓reduceIte]
      exact hp

theorem ledgerWorldSettle_nonneg {n : Nat}
    (ledgers : Fin n → MeasureLedger Rat) (hprev : ∀ m, LedgerNonneg (ledgers m))
    (m0 : Fin n) {consumed unh : Rat} (hc : (0 : Rat) ≤ consumed) (hu : (0 : Rat) ≤ unh) :
    ∀ m, LedgerNonneg (ledgerWorldSettle ledgers m0 consumed unh m) := by
  intro m; unfold ledgerWorldSettle
  by_cases hm : m = m0
  · subst hm; have hp := hprev m; simp only [↓reduceIte]
    exact ⟨hp.1, hp.2.1, hp.2.2.1, r_add_nonneg hp.2.2.2.1 hc, r_add_nonneg hp.2.2.2.2.1 hu, hp.2.2.2.2.2⟩
  · simp only [hm, ↓reduceIte]; exact hprev m

/-! ## Per-Run Channel Slot Uniqueness Combinators -/

theorem idsValid_bump {nextId : Nat} {ids : List Nat} (h : IdsValid nextId ids) :
    IdsValid (nextId + 1) ids :=
  ⟨Nat.le_succ_of_le h.1, fun cid hm => ⟨(h.2.1 cid hm).1, Nat.lt_succ_of_lt (h.2.1 cid hm).2⟩, h.2.2⟩

theorem nodup_insert_mid : ∀ (L R : List Nat) (a : Nat),
    (L ++ R).Nodup → (∀ x ∈ L ++ R, x ≠ a) → (L ++ [a] ++ R).Nodup
  | [], R, a, hnd, hne =>
    List.Pairwise.cons (fun z hz he => hne z hz he.symm) hnd
  | y :: ys, R, a, hnd, hne => by
    simp only [List.cons_append] at hnd ⊢
    cases hnd with
    | cons hy hys =>
      refine List.Pairwise.cons ?_ (nodup_insert_mid ys R a hys (fun x hx => hne x (List.Mem.tail _ hx)))
      intro z hz
      rw [List.mem_append, List.mem_append, List.mem_singleton] at hz
      rcases hz with (h1 | h2) | h3
      · exact hy z (List.mem_append_left _ h1)
      · subst h2; exact hne y (List.Mem.head _)
      · exact hy z (List.mem_append_right _ h3)

theorem nodup_drop_prefix : ∀ (P S : List Nat), (P ++ S).Nodup → S.Nodup
  | [], _, h => h
  | _ :: ps, S, h => by
    cases h with
    | cons _ htl => exact nodup_drop_prefix ps S htl

theorem idsValid_insert_mid {nextId : Nat} {L R : List Nat}
    (h : IdsValid nextId (L ++ R)) :
    IdsValid (nextId + 1) (L ++ [nextId] ++ R) := by
  refine ⟨Nat.le_succ_of_le h.1, ?_, ?_⟩
  · intro cid hm
    rw [List.mem_append, List.mem_append, List.mem_singleton] at hm
    rcases hm with (h1 | h2) | h3
    · have hm0 := List.mem_append_left R h1
      exact ⟨(h.2.1 cid hm0).1, Nat.lt_succ_of_lt (h.2.1 cid hm0).2⟩
    · rw [h2]; exact ⟨h.1, Nat.lt_succ_self nextId⟩
    · have hm0 := List.mem_append_right L h3
      exact ⟨(h.2.1 cid hm0).1, Nat.lt_succ_of_lt (h.2.1 cid hm0).2⟩
  · exact nodup_insert_mid L R nextId h.2.2 (fun x hx he => Nat.lt_irrefl nextId (he ▸ (h.2.1 x hx).2))

theorem idsValid_snoc_end {nextId : Nat} {A B C : List Nat}
    (h : IdsValid nextId (A ++ B ++ C)) :
    IdsValid (nextId + 1) (A ++ B ++ (C ++ [nextId])) := by
  have heq : A ++ B ++ (C ++ [nextId]) = (A ++ B ++ C) ++ [nextId] ++ [] := by simp [List.append_assoc]
  rw [heq]; exact idsValid_insert_mid (by simpa using h)

theorem idsValid_snoc_mid {nextId : Nat} {A B C : List Nat}
    (h : IdsValid nextId (A ++ B ++ C)) :
    IdsValid (nextId + 1) (A ++ (B ++ [nextId]) ++ C) := by
  have heq : A ++ (B ++ [nextId]) ++ C = (A ++ B) ++ [nextId] ++ C := by simp [List.append_assoc]
  rw [heq]; exact idsValid_insert_mid h

theorem idsValid_snoc_front {nextId : Nat} {A B C : List Nat}
    (h : IdsValid nextId (A ++ B ++ C)) :
    IdsValid (nextId + 1) ((A ++ [nextId]) ++ B ++ C) := by
  have heq1 : (A ++ [nextId]) ++ B ++ C = A ++ [nextId] ++ (B ++ C) := by simp [List.append_assoc]
  rw [heq1]; exact idsValid_insert_mid (by simpa [List.append_assoc] using h)

theorem foldl_snoc_forall {W α : Type} (P Q : α → Prop)
    (step : W × List α → α → W × List α)
    (hstep : ∀ acc x, P x → ∃ w' x', step acc x = (w', acc.2 ++ [x']) ∧ Q x') :
    ∀ (xs : List α) (w0 : W) (acc0 : List α),
      (∀ x ∈ acc0, Q x) → (∀ x ∈ xs, P x) → ∀ x ∈ (xs.foldl step (w0, acc0)).2, Q x := by
  intro xs; induction xs with
  | nil => intro _ _ ha _; exact ha
  | cons x rest ih =>
    intro w0 acc0 ha hxs
    simp only [List.foldl_cons]
    rcases hstep (w0, acc0) x (hxs x (List.Mem.head _)) with ⟨w', x', heq, hx'⟩
    rw [heq]
    apply ih w' (acc0 ++ [x']) _ (fun y hy => hxs y (List.Mem.tail _ hy))
    intro y hy
    rw [List.mem_append, List.mem_singleton] at hy
    cases hy with
    | inl h1 => exact ha y h1
    | inr h2 => rw [h2]; exact hx'

theorem foldl_snoc_sumByMeasure {W α : Type} {nM : Nat}
    (meas : α → Fin nM) (qty : α → Rat)
    (step : W × List α → α → W × List α)
    (hstep : ∀ acc x, ∃ w' x', step acc x = (w', acc.2 ++ [x']) ∧ meas x' = meas x ∧ qty x' = qty x)
    (xs : List α) :
    ∀ (w0 : W) (acc0 : List α) (m : Fin nM),
      sumByMeasure meas qty (xs.foldl step (w0, acc0)).2 m =
      sumByMeasure meas qty acc0 m + sumByMeasure meas qty xs m := by
  induction xs with
  | nil => intro _ acc0 m; simp [Rat.add_zero]
  | cons x xs ih =>
    intro w0 acc0 m
    rw [List.foldl_cons]
    rcases hstep (w0, acc0) x with ⟨w', x', heq, hm, hq⟩
    rw [heq, ih, sumByMeasure_append, sumByMeasure_cons, sumByMeasure_cons, hm, hq]
    simp [Rat.add_zero, Rat.add_assoc]

theorem foldl_snoc_map_id {W α : Type} (idOf : α → Nat)
    (step : W × List α → α → W × List α)
    (hstep : ∀ acc x, ∃ x', idOf x' = idOf x ∧ (step acc x).2 = acc.2 ++ [x'])
    (xs : List α) :
    ∀ (w0 : W) (init : List α), ((xs.foldl step (w0, init)).2).map idOf = init.map idOf ++ xs.map idOf := by
  induction xs with
  | nil => intro _ init; simp
  | cons x xs ih =>
    intro w0 init; simp only [List.foldl_cons]
    rw [ih]
    rcases hstep (w0, init) x with ⟨x', hx', h2⟩
    rw [h2]; simp [hx', List.append_assoc]

theorem channelIdInv_of_same_ids {nM nC nCV : Nat} {Locus : Type}
    (r1 r2 : RunState nM nC nCV Locus)
    (hn : r2.nextChannelId = r1.nextChannelId)
    (hi : r2.inChannels.map InChState.channelId = r1.inChannels.map InChState.channelId)
    (ho : r2.outChannels.map OutChState.channelId = r1.outChannels.map OutChState.channelId)
    (hu : r2.unhandledChs.map UnhandledChState.channelId = r1.unhandledChs.map UnhandledChState.channelId)
    (h1 : ChannelIdInv r1) : ChannelIdInv r2 := by
  unfold ChannelIdInv allRunChannelIds at h1 ⊢
  rw [hn, hi, ho, hu]; exact h1

end OGMR
