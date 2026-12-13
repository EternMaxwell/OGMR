import OGMR.Field
import OGMR.Channel
import OGMR.Lexicon
import OGMR.Ledger
import OGMR.Graph
import OGMR.Adapter

/-!
  # OGMR.Engine — Pure-Callback Formally Verified Core Runtime Engine (v0.9.0)

  Executes over the algebraically pure **`CoreGraph`** (`.router` | `.lif` | `.worldOut` +
  `InEntryDef` + `edgeId`-keyed `CoreEdge`) with 1:1 C11 Paradigm A v0.9.0 alignment:
  1. **Strengthened `RunInv`**: machine-checks `LedgerBalanced`, `physicalHeld = ledger.held`,
     `RunNonneg` (non-negativity of all node accumulators, internal/external buffers, tokens,
     and all 6 ledger columns), AND `ClosedOutZeroQ` (`status ≠ .cancelled → closed OutCh has q = 0`,
     yielding `engine_finished_zero_held`!) across EVERY transition and arbitrary/adversarial Adapters!
  2. **Zero-callback `createRunCore`** + **Stage-0 pure control wake (`dTau = 0, budget = 0, supplied = 0`)**:
     eliminates `IN(B = ∞)` double-stepping & double-decay (`InChState.steppedThisTick` deleted!).
  3. **Collision-free typed `StreamKey` (`inCh | intEdge | outFlow | lifPulse`)**: eliminates
     `RunState.nextStreamKey` and fixes S1/2A-1 `IntBuf` boundary drain/refill stream thrashing!
  4. **Exact Stage-2 Refill-Then-Slice + FIFO in-place `OutCh` ordering**: refills `OutCh`s from
     `vrStepIntBufs` before Stage-2 slicing so `IntBuf → OutCh(finite B)` is ALSO 100% substep-invariant!
  5. **Per-step shared `maxActivationsPerStep` fuel + `hasReadyLifNode` liveness & next-step resumption**:
     never prematurely flushes or terminates ready `.lif (nodeAcc ≥ Θ)` nodes when step fuel hits 0!
  6. **Exact `t.remDt` propagation** across conversions, routers, unhandled spills, and draining `OutCh`s.
-/

namespace OGMR
open scoped FieldOps

inductive RunStatus where
  | active
  | finished
  | cancelled
  deriving DecidableEq, Repr

/-- Mirrors `OgmrStepMode` in `ogmr.h` v0.9.0 (`FIXED = 0`, `EXACT_SUBSTEP = 1`). -/
inductive StepMode where
  | fixed
  | exactSubstep
  deriving DecidableEq, Repr

/-- Collision-free algebraic stream identity (replaces transient `Nat` counter, guaranteeing S1 stability
    even when an `IntBuf` drains to `q = 0` and refills on the next pulse!). -/
inductive StreamKey where
  | inCh     (channelId : Nat)
  | intEdge  (edgeId : Nat)
  | outFlow  (channelId : Nat)
  | lifPulse (nodeIdx : Nat)
  deriving DecidableEq, Repr

/-- Exact LIF decay parameters `(α, β) ∈ [0, 1]²` for step `dTau`. -/
structure DecayModel where
  eval : Rat → Rat → Rat × Rat

def pade03Den (x : Rat) : Rat :=
  1 + x + (x * x) / 2 + (x * x * x) / 6

def pade03Alpha (x : Rat) : Rat :=
  if x ≤ 0 then 1 else 1 / pade03Den x

def pade03Beta (x : Rat) : Rat :=
  if x ≤ 0 then 1 else (1 - (1 / pade03Den x)) / x

/-- Monotone L-stable Padé `[0/3]` decay model for `e^{-x}`:
    `α(x) = 1 / (1 + x + x²/2 + x³/6) ∈ (0, 1]`, strictly decreasing to `0` as `x → ∞` (zero rebound!). -/
def defaultDecayModel : DecayModel where
  eval := fun gamma dTau =>
    let x := gamma * dTau
    if x ≤ 0 then (1, 1)
    else
      let den := 1 + x + (x * x) / 2 + (x * x * x) / 6
      let alpha := 1 / den
      let beta := (1 - alpha) / x
      (fclamp alpha 0 1, fclamp beta 0 1)

structure Token (nM nCV : Nat) (Locus : Type) where
  targetNode   : Fin nCV
  measureId    : Fin nM
  amount       : Rat
  locus        : Locus
  isContinuous : Bool
  streamKey    : StreamKey
  remDt        : Rat := 0
  zeroHops     : Nat := 0
  deriving Repr

/-- Finite-bandwidth internal Skorokhod pipe buffer, keyed strictly by unique `edgeId : Nat`. -/
structure IntBuf (nM nCV : Nat) (Locus : Type) where
  edgeId     : Nat
  targetNode : Fin nCV
  measureId  : Fin nM
  bandwidth  : Bandwidth Rat
  q          : Rat
  locus      : Locus
  availDt    : Rat := 0
  deriving Repr

structure InChState (nM nCV : Nat) (Locus : Type) where
  channelId  : Nat
  targetNode : Fin nCV
  measureId  : Fin nM
  effB       : Bandwidth Rat
  locus      : Locus
  closed     : Bool
  woken      : Bool := false
  deriving Repr

structure OutChState (nM nC nCV : Nat) (Locus : Type) where
  channelId       : Nat
  nodeId          : Fin nCV
  measureId       : Fin nM
  conceptId       : Fin nC
  params          : List Rat := []
  effB            : Bandwidth Rat
  q               : Rat
  locus           : Locus
  streamKey       : Option StreamKey
  flowStreamKey   : StreamKey
  fedThisTick     : Bool
  steppedThisTick : Bool := false
  closed          : Bool
  woken           : Bool := false
  availDt         : Rat := 0
  closedOnOpen    : Bool := false
  zeroHops        : Nat := 0
  deriving Repr

inductive UnhandledKey where
  | nodeLeak    (nodeIdx : Nat)
  | convLoss    (targetNodeIdx : Nat) (fromM : Nat) (toM : Nat) (streamKey : StreamKey)
  | matchSpill  (nodeIdx : Nat) (matchIdx : Nat) (streamKey : StreamKey)
  | restSpill   (nodeIdx : Nat) (streamKey : StreamKey)
  | routerSpill (nodeIdx : Nat) (streamKey : StreamKey)
  deriving DecidableEq, Repr

/-- Persistent 2A-1 terminal `OUT(NONE)` channel state (zero buffered measure `q ≡ 0`). -/
structure UnhandledChState (nM : Nat) (Locus : Type) where
  channelId   : Nat
  key         : UnhandledKey
  measureId   : Fin nM
  locus       : Locus
  fedThisTick : Bool
  closed      : Bool
  deriving Repr

structure RunConfig where
  maxActivationsPerStep : Nat := 128
  decayModel            : DecayModel := defaultDecayModel
  quantumEpsilon        : Rat := (1 : Rat) / 1000000
  stepMode              : StepMode := .fixed
  sourceTag             : Nat := 0

structure RunState (nM nC nCV : Nat) (Locus : Type) where
  status              : RunStatus
  inEntriesOpened     : Bool := false
  initLocus           : Locus
  sourceTag           : Nat := 0
  nextChannelId       : Nat
  nodeAcc             : Fin nCV → Rat
  nodeLocus           : Fin nCV → Option Locus
  nodeDecayedDt       : Fin nCV → Rat := fun _ => 0
  intBufs             : List (IntBuf nM nCV Locus)
  inChannels          : List (InChState nM nCV Locus)
  outChannels         : List (OutChState nM nC nCV Locus)
  unhandledChs        : List (UnhandledChState nM Locus) := []
  pendingTokens       : List (Token nM nCV Locus)
  ledger              : Fin nM → MeasureLedger Rat

/-! ## Physical Measure Accounting & Strengthened Core Invariant `RunInv` -/

def sumNodesAcc {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    (nodeAcc : Fin nCV → Rat) (m : Fin nM) : Rat :=
  (List.finRange nCV).foldl (fun acc v => if (cg.nodes v).measure = m then acc + nodeAcc v else acc) 0

def sumIntBufs {nM nCV : Nat} {Locus : Type} (bufs : List (IntBuf nM nCV Locus)) (m : Fin nM) : Rat :=
  bufs.foldl (fun acc b => if b.measureId = m then acc + b.q else acc) 0

def sumOutBufs {nM nC nCV : Nat} {Locus : Type} (chs : List (OutChState nM nC nCV Locus)) (m : Fin nM) : Rat :=
  chs.foldl (fun acc c => if c.measureId = m then acc + c.q else acc) 0

def sumTokens {nM nCV : Nat} {Locus : Type} (toks : List (Token nM nCV Locus)) (m : Fin nM) : Rat :=
  toks.foldl (fun acc t => if t.measureId = m then acc + t.amount else acc) 0

def physicalHeld {nM nC nCV : Nat} {Locus : Type} (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (m : Fin nM) : Rat :=
  sumNodesAcc cg r.nodeAcc m +
  sumIntBufs r.intBufs m +
  sumOutBufs r.outChannels m +
  sumTokens r.pendingTokens m

def LedgerNonneg (L : MeasureLedger Rat) : Prop :=
  (0 : Rat) ≤ L.inflow ∧ (0 : Rat) ≤ L.convIn ∧ (0 : Rat) ≤ L.convOut ∧
  (0 : Rat) ≤ L.absorbed ∧ (0 : Rat) ≤ L.held ∧ (0 : Rat) ≤ L.unhandled

def RunNonneg {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) : Prop :=
  (∀ v : Fin nCV, (0 : Rat) ≤ r.nodeAcc v) ∧
  (∀ b ∈ r.intBufs, (0 : Rat) ≤ b.q) ∧
  (∀ c ∈ r.outChannels, (0 : Rat) ≤ c.q) ∧
  (∀ t ∈ r.pendingTokens, (0 : Rat) ≤ t.amount) ∧
  (∀ m : Fin nM, LedgerNonneg (r.ledger m))

def ClosedOutZeroQ {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) : Prop :=
  r.status ≠ .cancelled → ∀ c ∈ r.outChannels, c.closed = true → c.q = 0

def RunInv {nM nC nCV : Nat} {Locus : Type} (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) : Prop :=
  (∀ m : Fin nM, LedgerBalanced (r.ledger m)) ∧
  (∀ m : Fin nM, physicalHeld cg r m = (r.ledger m).held) ∧
  RunNonneg r ∧
  ClosedOutZeroQ r

def AllBoundaryClosed {nM nC nCV : Nat} {Locus : Type} (r : RunState nM nC nCV Locus) : Prop :=
  (∀ c ∈ r.inChannels, c.closed = true) ∧
  (∀ c ∈ r.outChannels, c.closed = true) ∧
  (∀ c ∈ r.unhandledChs, c.closed = true)

/-! ## Compact Algebraic & Order Helpers over `Rat` -/

private theorem r_rearr4 (x y z w : Rat) : x + y + z + w = x + z + (y + w) := by
  rw [Rat.add_assoc x y z, Rat.add_comm y z, ← Rat.add_assoc x z y, Rat.add_assoc (x + z) y w]

private theorem r_shift_d4 (N I O S d : Rat) : (N + d) + I + O + S = N + I + O + (d + S) := by
  rw [Rat.add_assoc N d I, Rat.add_comm d I, ← Rat.add_assoc N I d]
  rw [Rat.add_assoc (N + I) d O, Rat.add_comm d O, ← Rat.add_assoc (N + I) O d]
  rw [Rat.add_assoc (N + I + O) d S]

private theorem r_shift_end4 (N I O S d : Rat) : (N + d) + I + O + S = N + I + O + S + d := by
  rw [r_shift_d4, Rat.add_comm d S, ← Rat.add_assoc]

private theorem r_sub_eq_add_neg (a b : Rat) : a - b = a + -b := Rat.sub_eq_add_neg a b

private theorem r_add_sub_cancel (a b : Rat) : (a + b) - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem r_sub_add_cancel (a b : Rat) : (a - b) + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-b) b, Rat.add_neg_cancel, Rat.add_zero]

private theorem r_add_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) ≤ b) : (0 : Rat) ≤ a + b := by
  have h : (0 : Rat) + 0 ≤ a + b := add_le_add (α := Rat) ha hb
  rw [Rat.zero_add] at h
  exact h

private theorem r_sub_nonneg {a b : Rat} (h : b ≤ a) : (0 : Rat) ≤ a - b :=
  sub_nonneg_of_le (α := Rat) h

private theorem r_settle_lhs (c x1 x2 x3 x4 y1 y2 y3 : Rat) :
    (c + (((x1 + x2) + x3) + x4)) + ((y1 + y2) + y3) =
    ((((x1 + y1) + c) + (x2 + y2)) + (x3 + y3)) + x4 := by
  have p1 : (c + (((x1 + x2) + x3) + x4)) + ((y1 + y2) + y3) =
            (c + ((x1 + x2) + x3)) + ((y1 + y2) + y3) + x4 := by
    rw [← Rat.add_assoc c ((x1 + x2) + x3) x4,
        Rat.add_assoc (c + ((x1 + x2) + x3)) x4 ((y1 + y2) + y3),
        Rat.add_comm x4 ((y1 + y2) + y3), ← Rat.add_assoc]
  rw [p1]; congr 1
  have p2 : (c + ((x1 + x2) + x3)) + ((y1 + y2) + y3) =
            ((c + (x1 + x2)) + (y1 + y2)) + (x3 + y3) := by
    rw [← Rat.add_assoc c (x1 + x2) x3, ← Rat.add_assoc (c + (x1 + x2) + x3) (y1 + y2) y3]
    rw [Rat.add_assoc (c + (x1 + x2)) x3 (y1 + y2), Rat.add_comm x3 (y1 + y2),
        ← Rat.add_assoc (c + (x1 + x2)) (y1 + y2) x3, Rat.add_assoc _ x3 y3]
  rw [p2]; congr 1
  rw [← Rat.add_assoc c x1 x2, ← Rat.add_assoc (c + x1 + x2) y1 y2]
  rw [Rat.add_assoc (c + x1) x2 y1, Rat.add_comm x2 y1,
      ← Rat.add_assoc (c + x1) y1 x2, Rat.add_assoc _ x2 y2]
  congr 1
  rw [Rat.add_comm c x1, Rat.add_assoc x1 c y1, Rat.add_comm c y1, ← Rat.add_assoc x1 y1 c]

private theorem foldl_add_shift {β : Type} (f : β → Rat) (xs : List β) (init : Rat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + f x), ih (f x), Rat.add_assoc]

private theorem foldl_ite_add_shift {β : Type} (p : β → Prop) [DecidablePred p]
    (f : β → Rat) (xs : List β) (init : Rat) :
    xs.foldl (fun acc x => if p x then acc + f x else acc) init =
    init + xs.foldl (fun acc x => if p x then acc + f x else acc) 0 := by
  have h1 : (fun acc x => if p x then acc + f x else acc) =
            (fun acc x => acc + if p x then f x else 0) := by
    funext acc x
    split <;> simp [Rat.add_zero]
  rw [h1]
  exact foldl_add_shift (fun x => if p x then f x else 0) xs init

private theorem foldl_ite_nonneg {β : Type} (p : β → Prop) [DecidablePred p]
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

private theorem physicalHeld_nonneg {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus)
    (hN : ∀ v : Fin nCV, (0 : Rat) ≤ r.nodeAcc v)
    (hI : ∀ b ∈ r.intBufs, (0 : Rat) ≤ b.q)
    (hO : ∀ c ∈ r.outChannels, (0 : Rat) ≤ c.q)
    (hT : ∀ t ∈ r.pendingTokens, (0 : Rat) ≤ t.amount) (m : Fin nM) :
    (0 : Rat) ≤ physicalHeld cg r m := by
  unfold physicalHeld sumNodesAcc sumIntBufs sumOutBufs sumTokens
  exact r_add_nonneg
    (r_add_nonneg
      (r_add_nonneg
        (foldl_ite_nonneg _ _ _ (fun v _ => hN v))
        (foldl_ite_nonneg _ _ _ hI))
      (foldl_ite_nonneg _ _ _ hO))
    (foldl_ite_nonneg _ _ _ hT)

private theorem sumTokens_cons {nM nCV : Nat} {Locus : Type}
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) (m : Fin nM) :
    sumTokens (t :: ts) m = (if t.measureId = m then t.amount else 0) + sumTokens ts m := by
  unfold sumTokens
  simp only [List.foldl_cons]
  split
  · rw [Rat.zero_add, foldl_ite_add_shift]
  · rw [Rat.zero_add]

private theorem sumTokens_append {nM nCV : Nat} {Locus : Type}
    (ts1 ts2 : List (Token nM nCV Locus)) (m : Fin nM) :
    sumTokens (ts1 ++ ts2) m = sumTokens ts1 m + sumTokens ts2 m := by
  induction ts1 with
  | nil => simp [sumTokens, Rat.zero_add]
  | cons t ts ih => simp only [List.cons_append, sumTokens_cons, ih, Rat.add_assoc]

private theorem sumIntBufs_cons {nM nCV : Nat} {Locus : Type}
    (b : IntBuf nM nCV Locus) (bs : List (IntBuf nM nCV Locus)) (m : Fin nM) :
    sumIntBufs (b :: bs) m = (if b.measureId = m then b.q else 0) + sumIntBufs bs m := by
  unfold sumIntBufs
  simp only [List.foldl_cons]
  split
  · rw [Rat.zero_add, foldl_ite_add_shift]
  · rw [Rat.zero_add]

private theorem sumIntBufs_append {nM nCV : Nat} {Locus : Type}
    (bs1 bs2 : List (IntBuf nM nCV Locus)) (m : Fin nM) :
    sumIntBufs (bs1 ++ bs2) m = sumIntBufs bs1 m + sumIntBufs bs2 m := by
  induction bs1 with
  | nil => simp [sumIntBufs, Rat.zero_add]
  | cons b bs ih => simp only [List.cons_append, sumIntBufs_cons, ih, Rat.add_assoc]

private theorem sumOutBufs_cons {nM nC nCV : Nat} {Locus : Type}
    (c : OutChState nM nC nCV Locus) (cs : List (OutChState nM nC nCV Locus)) (m : Fin nM) :
    sumOutBufs (c :: cs) m = (if c.measureId = m then c.q else 0) + sumOutBufs cs m := by
  unfold sumOutBufs
  simp only [List.foldl_cons]
  split
  · rw [Rat.zero_add, foldl_ite_add_shift]
  · rw [Rat.zero_add]

private theorem sumOutBufs_append {nM nC nCV : Nat} {Locus : Type}
    (cs1 cs2 : List (OutChState nM nC nCV Locus)) (m : Fin nM) :
    sumOutBufs (cs1 ++ cs2) m = sumOutBufs cs1 m + sumOutBufs cs2 m := by
  induction cs1 with
  | nil => simp [sumOutBufs, Rat.zero_add]
  | cons c cs ih => simp only [List.cons_append, sumOutBufs_cons, ih, Rat.add_assoc]

private theorem sumNodesAcc_update {nM nC nCV : Nat}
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

/-! ## Safe Clamping Helpers & Non-Negativity Lemmas -/

def clampNonneg (x : Rat) : Rat := if x < 0 then 0 else x

theorem clampNonneg_nonneg (x : Rat) : (0 : Rat) ≤ clampNonneg x := by
  unfold clampNonneg
  split
  · exact Rat.le_refl
  · rename_i hnot
    exact Rat.not_lt.mp hnot

private theorem r_fclamp_bounds {x lo hi : Rat} (h : lo ≤ hi) : lo ≤ fclamp x lo hi ∧ fclamp x lo hi ≤ hi := by
  unfold fclamp
  refine ⟨?_, fmin_le_left (α := Rat) hi (fmax lo x)⟩
  cases Rat.le_total (a := hi) (b := fmax lo x) with
  | inl h1 => rw [fmin_eq_left (α := Rat) h1]; exact h
  | inr h1 => rw [fmin_eq_right (α := Rat) h1]; exact le_fmax_left (α := Rat) lo x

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

private theorem foldl_map_mul_snd {nCV : Nat} (l : List (CoreEdge nCV × Rat)) (k : Rat) :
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

/-! ## Ledger Non-Negativity Combinator Lemmas -/

private theorem ledgerInflow_nonneg {n : Nat} (cg : CoreGraph n nC nCV) (r' : RunState n nC nCV Locus)
    (ledgers : Fin n → MeasureLedger Rat) (hprev : ∀ m, LedgerNonneg (ledgers m))
    (m0 : Fin n) {s : Rat} (hs : (0 : Rat) ≤ s)
    (hEq : r'.ledger = ledgerInflow ledgers m0 s)
    (hHeldEq : ∀ m, physicalHeld cg r' m = (r'.ledger m).held)
    (hPhys0 : ∀ m, (0 : Rat) ≤ physicalHeld cg r' m) :
    ∀ m, LedgerNonneg (r'.ledger m) := by
  intro m
  have hh0 : (0 : Rat) ≤ (r'.ledger m).held := by rw [← hHeldEq m]; exact hPhys0 m
  rw [hEq] at hh0 ⊢
  unfold ledgerInflow at hh0 ⊢
  by_cases hm : m = m0
  · subst hm
    have hp := hprev m
    simp only [↓reduceIte] at hh0 ⊢
    exact ⟨r_add_nonneg hp.1 hs, hp.2.1, hp.2.2.1, hp.2.2.2.1, hh0, hp.2.2.2.2.2⟩
  · simp only [hm, ↓reduceIte]; exact hprev m

private theorem ledgerUnhandled_nonneg {n : Nat} (cg : CoreGraph n nC nCV) (r' : RunState n nC nCV Locus)
    (ledgers : Fin n → MeasureLedger Rat) (hprev : ∀ m, LedgerNonneg (ledgers m))
    (m0 : Fin n) {delta : Rat} (hd : (0 : Rat) ≤ delta)
    (hEq : r'.ledger = ledgerUnhandled ledgers m0 delta)
    (hHeldEq : ∀ m, physicalHeld cg r' m = (r'.ledger m).held)
    (hPhys0 : ∀ m, (0 : Rat) ≤ physicalHeld cg r' m) :
    ∀ m, LedgerNonneg (r'.ledger m) := by
  intro m
  have hh0 : (0 : Rat) ≤ (r'.ledger m).held := by rw [← hHeldEq m]; exact hPhys0 m
  rw [hEq] at hh0 ⊢
  unfold ledgerUnhandled at hh0 ⊢
  by_cases hm : m = m0
  · subst hm
    have hp := hprev m
    simp only [↓reduceIte] at hh0 ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hh0, r_add_nonneg hp.2.2.2.2.2 hd⟩
  · simp only [hm, ↓reduceIte]; exact hprev m

private theorem ledgerConvertHop_nonneg {n : Nat} (cg : CoreGraph n nC nCV) (r' : RunState n nC nCV Locus)
    (ledgers : Fin n → MeasureLedger Rat) (hprev : ∀ m, LedgerNonneg (ledgers m))
    (u v : Fin n) {rate loss mu : Rat}
    (hr : (0 : Rat) ≤ rate) (hl0 : (0 : Rat) ≤ loss) (hl1 : loss ≤ 1) (hmu : (0 : Rat) ≤ mu)
    (hEq : r'.ledger = ledgerConvertHop ledgers u v rate loss mu)
    (hHeldEq : ∀ m, physicalHeld cg r' m = (r'.ledger m).held)
    (hPhys0 : ∀ m, (0 : Rat) ≤ physicalHeld cg r' m) :
    ∀ m, LedgerNonneg (r'.ledger m) := by
  intro m
  have hp := hprev m
  have hh0 : (0 : Rat) ≤ (r'.ledger m).held := by rw [← hHeldEq m]; exact hPhys0 m
  have hco : (0 : Rat) ≤ (1 - loss) * mu := Rat.mul_nonneg (r_sub_nonneg hl1) hmu
  have hun : (0 : Rat) ≤ loss * mu := Rat.mul_nonneg hl0 hmu
  have hci : (0 : Rat) ≤ rate * mu := Rat.mul_nonneg hr hmu
  let L2 := ledgerConvertHop ledgers u v rate loss mu m
  have hL2 : r'.ledger m = L2 := congrFun hEq m
  rw [hL2] at hh0 ⊢
  have h12 : (0 : Rat) ≤ L2.inflow ∧ (0 : Rat) ≤ L2.convIn ∧ (0 : Rat) ≤ L2.convOut ∧
             (0 : Rat) ≤ L2.absorbed ∧ (0 : Rat) ≤ L2.unhandled := by
    dsimp only [L2, ledgerConvertHop]
    by_cases hmu_eq : m = u
    · simp only [hmu_eq, ↓reduceIte]
      by_cases hmv_eq : u = v
      · simp only [hmv_eq, ↓reduceIte]
        rw [← hmv_eq, ← hmu_eq]
        exact ⟨hp.1, r_add_nonneg hp.2.1 hci, r_add_nonneg hp.2.2.1 hco, hp.2.2.2.1, r_add_nonneg hp.2.2.2.2.2 hun⟩
      · simp only [hmv_eq, ↓reduceIte]
        rw [← hmu_eq]
        exact ⟨hp.1, hp.2.1, r_add_nonneg hp.2.2.1 hco, hp.2.2.2.1, r_add_nonneg hp.2.2.2.2.2 hun⟩
    · simp only [hmu_eq, ↓reduceIte]
      by_cases hmv_eq : m = v
      · simp only [hmv_eq, ↓reduceIte]
        rw [← hmv_eq]
        exact ⟨hp.1, r_add_nonneg hp.2.1 hci, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩
      · simp only [hmv_eq, ↓reduceIte]
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩
  exact ⟨h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, hh0, h12.2.2.2.2⟩

private theorem ledgerWorldSettle_nonneg {n : Nat} (cg : CoreGraph n nC nCV) (r' : RunState n nC nCV Locus)
    (ledgers : Fin n → MeasureLedger Rat) (hprev : ∀ m, LedgerNonneg (ledgers m))
    (m0 : Fin n) {Q consumed kept unh : Rat}
    (hc : (0 : Rat) ≤ consumed) (hu : (0 : Rat) ≤ unh)
    (hEq : r'.ledger = ledgerWorldSettle ledgers m0 Q consumed kept unh)
    (hHeldEq : ∀ m, physicalHeld cg r' m = (r'.ledger m).held)
    (hPhys0 : ∀ m, (0 : Rat) ≤ physicalHeld cg r' m) :
    ∀ m, LedgerNonneg (r'.ledger m) := by
  intro m
  have hh0 : (0 : Rat) ≤ (r'.ledger m).held := by rw [← hHeldEq m]; exact hPhys0 m
  rw [hEq] at hh0 ⊢
  unfold ledgerWorldSettle at hh0 ⊢
  by_cases hm : m = m0
  · subst hm
    have hp := hprev m
    simp only [↓reduceIte] at hh0 ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, r_add_nonneg hp.2.2.2.1 hc, hh0, r_add_nonneg hp.2.2.2.2.2 hu⟩
  · simp only [hm, ↓reduceIte]; exact hprev m

/-! ## Top-Level Recursive Buffer/Channel Helpers (Unified Scalar-Pool `mergeLoci` & FIFO In-Place `OutCh`) -/

private def addToIntBuf {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (edgeId : Nat) (m0 : Fin nM) (share : Rat) (locus : Locus) (remDt : Rat) :
    List (IntBuf nM nCV Locus) → Option (W × List (IntBuf nM nCV Locus))
  | [] => none
  | ib :: ibs =>
    if ib.edgeId = edgeId ∧ ib.measureId = m0 then
      let (w', loc') :=
        if ib.q > 0 then adp.mergeLoci w [(ib.locus, ib.q), (locus, share)]
        else (w, locus)
      let avail' := fmax ib.availDt (clampNonneg remDt)
      some (w', { ib with q := ib.q + share, locus := loc', availDt := avail' } :: ibs)
    else
      (addToIntBuf adp w edgeId m0 share locus remDt ibs).map (fun p => (p.1, ib :: p.2))

private theorem addToIntBuf_sum {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w w' : W)
    (edgeId : Nat) (m0 : Fin nM) (share : Rat) (locus : Locus) (remDt : Rat)
    (bufs bufs' : List (IntBuf nM nCV Locus)) (m : Fin nM)
    (h : addToIntBuf adp w edgeId m0 share locus remDt bufs = some (w', bufs')) :
    sumIntBufs bufs' m = sumIntBufs bufs m + (if m0 = m then share else 0) := by
  induction bufs generalizing w' bufs' with
  | nil => cases h
  | cons ib ibs ih =>
    unfold addToIntBuf at h
    split at h
    · rename_i hcond
      cases h
      simp only [sumIntBufs_cons, hcond.2]
      by_cases hm : m0 = m
      · simp only [hm, ↓reduceIte]
        rw [Rat.add_assoc, Rat.add_comm share, ← Rat.add_assoc]
      · simp only [hm, ↓reduceIte, Rat.add_zero]
    · cases hgo : addToIntBuf adp w edgeId m0 share locus remDt ibs with
      | none => rw [hgo] at h; cases h
      | some p =>
        rw [hgo] at h
        cases h
        simp only [sumIntBufs_cons, ih p.1 p.2 hgo, Rat.add_assoc]

private theorem addToIntBuf_nonneg {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w w' : W)
    (edgeId : Nat) (m0 : Fin nM) {share : Rat} (hs : (0 : Rat) ≤ share) (locus : Locus) (remDt : Rat)
    (bufs bufs' : List (IntBuf nM nCV Locus)) (hb0 : ∀ b ∈ bufs, (0 : Rat) ≤ b.q)
    (h : addToIntBuf adp w edgeId m0 share locus remDt bufs = some (w', bufs')) :
    ∀ b ∈ bufs', (0 : Rat) ≤ b.q := by
  induction bufs generalizing w' bufs' with
  | nil => cases h
  | cons ib ibs ih =>
    unfold addToIntBuf at h
    split at h
    · cases h
      intro b hb
      cases hb with
      | head => exact r_add_nonneg (hb0 ib (List.Mem.head _)) hs
      | tail _ hmem => exact hb0 b (List.Mem.tail _ hmem)
    · cases hgo : addToIntBuf adp w edgeId m0 share locus remDt ibs with
      | none => rw [hgo] at h; cases h
      | some p =>
        rw [hgo] at h; cases h
        intro b hb
        cases hb with
        | head => exact hb0 ib (List.Mem.head _)
        | tail _ hmem => exact ih p.1 p.2 (fun y hy => hb0 y (List.Mem.tail _ hy)) hgo b hmem

private def stepOneIntBufList {nM nCV : Nat} {Locus : Type} (targetEdgeId : Nat) :
    List (IntBuf nM nCV Locus) → List (IntBuf nM nCV Locus) × List (Token nM nCV Locus)
  | [] => ([], [])
  | b :: rest =>
    if b.edgeId = targetEdgeId then
      let dt := clampNonneg b.availDt
      let dq := sliceQty b.q dt (clampBandwidth b.bandwidth)
      let q' := b.q - dq
      let bs'' := if q' = 0 then rest else { b with q := q', availDt := 0 } :: rest
      let ts'' :=
        if dq = 0 then []
        else [{ targetNode := b.targetNode, measureId := b.measureId, amount := dq
              , locus := b.locus, isContinuous := true, streamKey := .intEdge b.edgeId
              , remDt := dt, zeroHops := 0 }]
      (bs'', ts'')
    else
      let (bs', ts') := stepOneIntBufList targetEdgeId rest
      (b :: bs', ts')

private theorem stepOneIntBufList_sum {nM nCV : Nat} {Locus : Type} (targetEdgeId : Nat)
    (bs : List (IntBuf nM nCV Locus)) (m : Fin nM) :
    let p := stepOneIntBufList targetEdgeId bs
    sumIntBufs p.1 m + sumTokens p.2 m = sumIntBufs bs m := by
  induction bs with
  | nil => simp [stepOneIntBufList, sumIntBufs, sumTokens, Rat.add_zero]
  | cons b rest ih =>
    dsimp only [stepOneIntBufList]
    split
    · rename_i he
      let dt := clampNonneg b.availDt
      let dq := sliceQty b.q dt (clampBandwidth b.bandwidth)
      let q' := b.q - dq
      have hq_add : q' + dq = b.q := r_sub_add_cancel b.q dq
      have h1 : sumIntBufs (if q' = 0 then rest else { b with q := q', availDt := 0 } :: rest) m =
                (if b.measureId = m then q' else 0) + sumIntBufs rest m := by
        by_cases hq0 : q' = 0
        · simp [hq0, Rat.zero_add]
        · simp [hq0, sumIntBufs_cons]
      have h2 : sumTokens (if dq = 0 then ([] : List (Token nM nCV Locus)) else
                  [{ targetNode := b.targetNode, measureId := b.measureId, amount := dq
                   , locus := b.locus, isContinuous := true, streamKey := .intEdge b.edgeId
                   , remDt := dt, zeroHops := 0 }]) m =
                (if b.measureId = m then dq else 0) := by
        by_cases hdq0 : dq = 0
        · simp [hdq0, sumTokens]
        · simp [hdq0, sumTokens, Rat.zero_add]
      change sumIntBufs (if q' = 0 then rest else { b with q := q', availDt := 0 } :: rest) m +
             sumTokens (if dq = 0 then ([] : List (Token nM nCV Locus)) else
               [{ targetNode := b.targetNode, measureId := b.measureId, amount := dq
                , locus := b.locus, isContinuous := true, streamKey := .intEdge b.edgeId
                , remDt := dt, zeroHops := 0 }]) m =
             sumIntBufs (b :: rest) m
      rw [h1, h2, sumIntBufs_cons]
      by_cases hm : b.measureId = m
      · simp only [hm, ↓reduceIte]
        rw [Rat.add_assoc q', Rat.add_comm (sumIntBufs rest m) dq, ← Rat.add_assoc q' dq, hq_add]
      · simp [hm, Rat.zero_add, Rat.add_zero]
    · simp only [sumIntBufs_cons, Rat.add_assoc]
      rw [ih]

private theorem stepOneIntBufList_nonneg {nM nCV : Nat} {Locus : Type} (targetEdgeId : Nat)
    (bs : List (IntBuf nM nCV Locus)) (hb0 : ∀ b ∈ bs, (0 : Rat) ≤ b.q) :
    (∀ b ∈ (stepOneIntBufList targetEdgeId bs).1, (0 : Rat) ≤ b.q) ∧
    (∀ t ∈ (stepOneIntBufList targetEdgeId bs).2, (0 : Rat) ≤ t.amount) := by
  induction bs with
  | nil => simp [stepOneIntBufList]
  | cons b rest ih =>
    have hih := ih (fun x hx => hb0 x (List.Mem.tail _ hx))
    have hbq := hb0 b (List.Mem.head _)
    simp only [stepOneIntBufList]
    by_cases he : b.edgeId = targetEdgeId
    · simp only [he, ↓reduceIte]
      have hdt : (0 : Rat) ≤ clampNonneg b.availDt := clampNonneg_nonneg b.availDt
      have hsb := sliceQty_bounds b.bandwidth hbq hdt
      refine ⟨?_, ?_⟩
      · intro x hx
        split at hx
        · exact hb0 x (List.Mem.tail _ hx)
        · cases hx with
          | head => exact r_sub_nonneg hsb.2
          | tail _ hm => exact hb0 x (List.Mem.tail _ hm)
      · intro t ht
        split at ht
        · cases ht
        · simp only [List.mem_singleton] at ht; rw [ht]; exact hsb.1
    · simp only [he, ↓reduceIte]
      refine ⟨?_, hih.2⟩
      intro x hx
      cases hx with
      | head => exact hbq
      | tail _ hm => exact hih.1 x hm

/-- Refill an existing continuous `OutCh` matching `(nodeId, measureId, streamKey)`:
    when `c.q > 0` (non-empty scalar pool merge), invokes `adp.mergeLoci`! -/
private def refillOutCh {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (t : Token nM nCV Locus) (tickDt : Rat) :
    List (OutChState nM nC nCV Locus) → Option (W × List (OutChState nM nC nCV Locus) × Nat)
  | [] => none
  | c :: cs =>
    if t.isContinuous ∧ !c.closed ∧ c.nodeId = t.targetNode ∧ c.measureId = t.measureId ∧ c.streamKey = some t.streamKey then
      let (w', loc') :=
        if c.q > 0 ∧ t.amount > 0 then adp.mergeLoci w [(c.locus, c.q), (t.locus, t.amount)]
        else if c.q > 0 then (w, c.locus)
        else (w, t.locus)
      let avail' := fmax c.availDt (clampNonneg (fmin t.remDt tickDt))
      let zh' := max c.zeroHops t.zeroHops
      some (w', { c with q := c.q + t.amount, locus := loc', fedThisTick := true
                       , availDt := avail', zeroHops := zh' } :: cs, c.channelId)
    else
      (refillOutCh adp w t tickDt cs).map (fun p => (p.1, c :: p.2.1, p.2.2))

private theorem refillOutCh_sum_nonneg {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w w' : W)
    (t : Token nM nCV Locus) (ht : (0 : Rat) ≤ t.amount) (tickDt : Rat)
    (cs cs' : List (OutChState nM nC nCV Locus)) (cid : Nat)
    (hO : ∀ c ∈ cs, (0 : Rat) ≤ c.q)
    (h : refillOutCh adp w t tickDt cs = some (w', cs', cid)) :
    (∀ m : Fin nM, sumOutBufs cs' m = sumOutBufs cs m + (if t.measureId = m then t.amount else 0)) ∧
    (∀ c ∈ cs', (0 : Rat) ≤ c.q) ∧
    ((∀ c ∈ cs, c.closed = true → c.q = 0) → ∀ c ∈ cs', c.closed = true → c.q = 0) := by
  induction cs generalizing w' cs' cid with
  | nil => cases h
  | cons c cs ih =>
    unfold refillOutCh at h
    split at h
    · rename_i hcond
      cases h
      refine ⟨?_, ?_, ?_⟩
      · intro m
        simp only [sumOutBufs_cons, hcond.2.2.2.1]
        by_cases hm : t.measureId = m
        · simp only [hm, ↓reduceIte]; rw [Rat.add_assoc, Rat.add_comm t.amount, ← Rat.add_assoc]
        · simp only [hm, ↓reduceIte, Rat.add_zero]
      · intro x hx
        cases hx with
        | head => exact r_add_nonneg (hO c (List.Mem.head _)) ht
        | tail _ hm => exact hO x (List.Mem.tail _ hm)
      · intro hCl x hx hxc
        cases hx with
        | head =>
          have hnc := hcond.2.1
          rw [hxc] at hnc; simp at hnc
        | tail _ hm => exact hCl x (List.Mem.tail _ hm) hxc
    · cases hr : refillOutCh adp w t tickDt cs with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; cases h
        have hih := ih p.1 p.2.1 p.2.2 (fun y hy => hO y (List.Mem.tail _ hy)) hr
        refine ⟨?_, ?_, ?_⟩
        · intro m; simp only [sumOutBufs_cons, hih.1 m, Rat.add_assoc]
        · intro x hx
          cases hx with
          | head => exact hO c (List.Mem.head _)
          | tail _ hm => exact hih.2.1 x hm
        · intro hCl x hx hxc
          cases hx with
          | head => exact hCl c (List.Mem.head _) hxc
          | tail _ hm => exact hih.2.2 (fun y hy => hCl y (List.Mem.tail _ hy)) x hm hxc

/-- In-place FIFO splitter for `OutCh` settlement (preserves exact creation order across ticks!). -/
private def splitActiveOutCh {nM nC nCV : Nat} {Locus : Type} (targetChId : Nat) :
    List (OutChState nM nC nCV Locus) →
    Option (List (OutChState nM nC nCV Locus) × OutChState nM nC nCV Locus × List (OutChState nM nC nCV Locus))
  | [] => none
  | c :: cs =>
    if c.channelId = targetChId ∧ !c.closed then some ([], c, cs)
    else (splitActiveOutCh targetChId cs).map (fun (pre, hit, suf) => (c :: pre, hit, suf))

private theorem splitActiveOutCh_eq {nM nC nCV : Nat} {Locus : Type}
    (targetChId : Nat) (cs pre suf : List (OutChState nM nC nCV Locus))
    (hit : OutChState nM nC nCV Locus)
    (h : splitActiveOutCh targetChId cs = some (pre, hit, suf)) :
    cs = pre ++ (hit :: suf) := by
  induction cs generalizing pre suf hit with
  | nil => cases h
  | cons c cs ih =>
    unfold splitActiveOutCh at h
    split at h
    · cases h; rfl
    · cases hs : splitActiveOutCh targetChId cs with
      | none => rw [hs] at h; cases h
      | some p =>
        rw [hs] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp [ih p.1 p.2.2 p.2.1 hs]

/-! ## Sealed Invariant-Preserving Core Primitives -/

structure VerifiedRun {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (W Locus : Type) where
  world : W
  run   : RunState nM nC nCV Locus
  inv   : RunInv cg run

def emitUnhandled {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (nextId : Nat)
    (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dTau amt : Rat) (locus : Locus)
    (persistKey : Option UnhandledKey) (srcTag : Nat := 0) :
    W × Nat × List (UnhandledChState nM Locus) :=
  if amt ≤ 0 then (w, nextId, chs)
  else
    match persistKey with
    | none =>
      let chId := nextId
      let (w1, _) := adp.openChannel w
        { channelId := chId, direction := .out, instanceId := 0, nodeId := 0
        , measureId := m, conceptId := none
        , params := [], topologyBandwidth := .infinite, locus := locus, sourceTag := srcTag }
      let (w2, _) := adp.stepChannel w1
        { channelId := chId, direction := .out, measureId := m, conceptId := none
        , params := [], dTau := dTau, budget := .finite amt, locus := locus, sourceTag := srcTag }
      let w3 := adp.closeChannel w2
        { channelId := chId, direction := .out, measureId := m, conceptId := none
        , reason := .depleted, params := [], locus := locus, sourceTag := srcTag }
      (w3, nextId + 1, chs)
    | some key =>
      match chs.find? (fun c => !c.closed ∧ c.key = key ∧ c.measureId = m) with
      | some existing =>
        let (w1, _) := adp.stepChannel w
          { channelId := existing.channelId, direction := .out, measureId := m, conceptId := none
          , params := [], dTau := dTau, budget := .finite amt, locus := locus, sourceTag := srcTag }
        let chs' := chs.map (fun c =>
          if c.channelId = existing.channelId then { c with locus := locus, fedThisTick := true } else c)
        (w1, nextId, chs')
      | none =>
        let chId := nextId
        let (w1, _) := adp.openChannel w
          { channelId := chId, direction := .out, instanceId := 0, nodeId := 0
          , measureId := m, conceptId := none
          , params := [], topologyBandwidth := .infinite, locus := locus, sourceTag := srcTag }
        let (w2, _) := adp.stepChannel w1
          { channelId := chId, direction := .out, measureId := m, conceptId := none
          , params := [], dTau := dTau, budget := .finite amt, locus := locus, sourceTag := srcTag }
        let newU : UnhandledChState nM Locus :=
          { channelId := chId, key := key, measureId := m, locus := locus
          , fedThisTick := true, closed := false }
        (w2, nextId + 1, chs ++ [newU])

/-- Primitive 1: Inject inflow `s ≥ 0` from an `IN` channel into `pendingTokens` + `ledgerInflow`. -/
def vrInflow {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (target : Fin nCV) (m0 : Fin nM) (s : Rat)
    (locus : Locus) (isCont : Bool) (sk : StreamKey) (remDt : Rat)
    (hs : (0 : Rat) ≤ s) : VerifiedRun cg W Locus :=
  let tok : Token nM nCV Locus :=
    { targetNode := target, measureId := m0, amount := s, locus := locus
    , isContinuous := isCont, streamKey := sk, remDt := remDt }
  let r' : RunState nM nC nCV Locus :=
    { vr.run with pendingTokens := tok :: vr.run.pendingTokens
                , ledger := ledgerInflow vr.run.ledger m0 s }
  { world := vr.world
  , run := r'
  , inv := by
      have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
        intro m
        have hprev := vr.inv.2.1 m
        simp only [r', physicalHeld, sumTokens_cons, ledgerInflow, tok]
        by_cases hm : m = m0
        · subst hm; simp only [↓reduceIte]
          change sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m +
                 sumOutBufs vr.run.outChannels m + (s + sumTokens vr.run.pendingTokens m) =
                 (vr.run.ledger m).held + s
          rw [← hprev]; unfold physicalHeld
          rw [Rat.add_comm s (sumTokens vr.run.pendingTokens m), ← Rat.add_assoc]
        · have hne : m0 ≠ m := fun h => hm h.symm
          simp only [hm, hne, ↓reduceIte, Rat.zero_add]; exact hprev
      have hT' : ∀ t ∈ r'.pendingTokens, (0 : Rat) ≤ t.amount := by
        intro t ht
        cases ht with
        | head => exact hs
        | tail _ hm => exact vr.inv.2.2.1.2.2.2.1 t hm
      refine ⟨ledgerInflow_balanced vr.run.ledger vr.inv.1 m0 s, hHeldEq, ?_, vr.inv.2.2.2⟩
      refine ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, vr.inv.2.2.1.2.2.1, hT', ?_⟩
      exact ledgerInflow_nonneg cg r' vr.run.ledger vr.inv.2.2.1.2.2.2.2 m0 hs rfl hHeldEq
        (physicalHeld_nonneg cg r' vr.inv.2.2.1.1 vr.inv.2.2.1.2.1 vr.inv.2.2.1.2.2.1 hT') }

/-- Primitive 2: Execute ONE conversion hop `e : ConvEdge nM Rat` on the head of `pendingTokens`. -/
def vrConvertHeadHop {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (e : ConvEdge nM Rat) (dTau : Rat)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts ∧ t.measureId = e.u) : VerifiedRun cg W Locus :=
  match h : vr.run.pendingTokens with
  | [] => False.elim (by rcases htok with ⟨t, ts, heq, _⟩; rw [h] at heq; cases heq)
  | t :: ts =>
    have hmu : t.measureId = e.u := by
      rcases htok with ⟨t', ts', heq, hm⟩; rw [h] at heq; cases heq; exact hm
    let rate' := clampNonneg e.rate
    let loss' := fclamp e.loss 0 1
    let waste := loss' * t.amount
    let pKey := if t.isContinuous then some (.convLoss t.targetNode.val e.u.val e.v.val t.streamKey) else none
    let eu := emitUnhandled adp vr.world vr.run.nextChannelId vr.run.unhandledChs e.u dTau waste t.locus pKey vr.run.sourceTag
    let t' : Token nM nCV Locus := { t with measureId := e.v, amount := rate' * t.amount }
    let r' : RunState nM nC nCV Locus :=
      { vr.run with nextChannelId := eu.2.1
                  , unhandledChs := eu.2.2
                  , pendingTokens := t' :: ts
                  , ledger := ledgerConvertHop vr.run.ledger e.u e.v rate' loss' t.amount }
    { world := eu.1
    , run := r'
    , inv := by
        have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
          intro m
          have hprev := vr.inv.2.1 m
          simp only [physicalHeld, h, sumTokens_cons, hmu] at hprev
          simp only [r', physicalHeld, sumTokens_cons, t', ledgerConvertHop]
          by_cases hmu_eq : m = e.u <;> by_cases hmv_eq : m = e.v
          · subst hmu_eq
            have huv : e.u = e.v := hmv_eq
            simp only [↓reduceIte, huv.symm] at hprev ⊢
            change sumNodesAcc cg vr.run.nodeAcc e.u + sumIntBufs vr.run.intBufs e.u +
                   sumOutBufs vr.run.outChannels e.u + (rate' * t.amount + sumTokens ts e.u) =
                   ((vr.run.ledger e.u).held - t.amount) + rate' * t.amount
            rw [← hprev]
            have hsub : ∀ (B S : Rat), B + (rate' * t.amount + S) = (B + (t.amount + S) - t.amount) + rate' * t.amount :=
              fun B S => by
                rw [Rat.add_comm t.amount S, ← Rat.add_assoc B S t.amount, r_add_sub_cancel,
                    Rat.add_comm (rate' * t.amount) S, ← Rat.add_assoc]
            exact hsub _ _
          · subst hmu_eq
            have hne : e.v ≠ e.u := fun he => hmv_eq he.symm
            simp only [↓reduceIte, hmv_eq, hne, Rat.zero_add] at hprev ⊢
            change sumNodesAcc cg vr.run.nodeAcc e.u + sumIntBufs vr.run.intBufs e.u +
                   sumOutBufs vr.run.outChannels e.u + sumTokens ts e.u =
                   (vr.run.ledger e.u).held - t.amount
            rw [← hprev, Rat.add_comm t.amount (sumTokens ts e.u), ← Rat.add_assoc, r_add_sub_cancel]
          · subst hmv_eq
            have hne : e.u ≠ e.v := fun he => hmu_eq he.symm
            simp only [↓reduceIte, hmu_eq, hne, Rat.zero_add] at hprev ⊢
            change sumNodesAcc cg vr.run.nodeAcc e.v + sumIntBufs vr.run.intBufs e.v +
                   sumOutBufs vr.run.outChannels e.v + (rate' * t.amount + sumTokens ts e.v) =
                   (vr.run.ledger e.v).held + rate' * t.amount
            rw [← hprev, Rat.add_comm (rate' * t.amount) (sumTokens ts e.v), ← Rat.add_assoc]
          · have hne1 : e.u ≠ m := fun he => hmu_eq he.symm
            have hne2 : e.v ≠ m := fun he => hmv_eq he.symm
            simp only [hmu_eq, hmv_eq, hne1, hne2, ↓reduceIte, Rat.zero_add] at hprev ⊢
            exact hprev
        have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
        have hr0 : (0 : Rat) ≤ rate' := clampNonneg_nonneg e.rate
        have hlb := r_fclamp_bounds (x := e.loss) (show (0 : Rat) ≤ 1 by decide +kernel)
        have hT' : ∀ x ∈ r'.pendingTokens, (0 : Rat) ≤ x.amount := by
          intro x hx
          cases hx with
          | head => exact Rat.mul_nonneg hr0 ht0
          | tail _ hm => exact vr.inv.2.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hm)
        refine ⟨ledgerConvertHop_balanced vr.run.ledger vr.inv.1 e.u e.v rate' loss' t.amount, hHeldEq, ?_, vr.inv.2.2.2⟩
        refine ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, vr.inv.2.2.1.2.2.1, hT', ?_⟩
        exact ledgerConvertHop_nonneg cg r' vr.run.ledger vr.inv.2.2.1.2.2.2.2 e.u e.v hr0 hlb.1 hlb.2 ht0 rfl hHeldEq
          (physicalHeld_nonneg cg r' vr.inv.2.2.1.1 vr.inv.2.2.1.2.1 vr.inv.2.2.1.2.2.1 hT') }

def vrConvertHeadAlong {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (route : List (ConvEdge nM Rat)) (dTau : Rat) : VerifiedRun cg W Locus :=
  match route with
  | [] => vr
  | e :: es =>
    match h : vr.run.pendingTokens with
    | [] => vr
    | t :: ts =>
      if hm : t.measureId = e.u then
        let vr1 := vrConvertHeadHop adp vr e dTau ⟨t, ts, h, hm⟩
        vrConvertHeadAlong adp vr1 es dTau
      else vr

/-- Primitive 3: Accumulate head token into `.lif` node `nodeAcc[v]` with exact continuous-inflow
    `β` ODE attenuation (`keptAmt = β * amt`, `leakAmt = amt - keptAmt` via persistent `OUT(NONE)`)
    and `mergeLoci`! -/
def vrAccumulateHeadToNode {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (decay : DecayModel) (vr : VerifiedRun cg W Locus)
    (gamma : Rat)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts ∧ t.measureId = (cg.nodes t.targetNode).measure) :
    VerifiedRun cg W Locus :=
  match h : vr.run.pendingTokens with
  | [] => False.elim (by rcases htok with ⟨t, ts, heq, _⟩; rw [h] at heq; cases heq)
  | t :: ts =>
    have hm : t.measureId = (cg.nodes t.targetNode).measure := by
      rcases htok with ⟨t', ts', heq, hmeq⟩; rw [h] at heq; cases heq; exact hmeq
    let v := t.targetNode
    let m0 := (cg.nodes v).measure
    let beta : Rat :=
      if t.isContinuous && decide (gamma > 0) && decide (t.remDt > 0) then
        fclamp (decay.eval gamma t.remDt).2 0 1
      else 1
    let keptAmt := beta * t.amount
    let leakAmt := t.amount - keptAmt
    let eu := emitUnhandled adp vr.world vr.run.nextChannelId vr.run.unhandledChs m0 t.remDt leakAmt t.locus (some (.nodeLeak v.val)) vr.run.sourceTag
    let oldA := vr.run.nodeAcc v
    let (w', newLoc) :=
      if oldA > 0 ∧ keptAmt > 0 then
        match vr.run.nodeLocus v with
        | some oldL =>
          let (w1, ml) := adp.mergeLoci eu.1 [(oldL, oldA), (t.locus, keptAmt)]
          (w1, some ml)
        | none => (eu.1, some t.locus)
      else if oldA > 0 then (eu.1, vr.run.nodeLocus v)
      else (eu.1, some t.locus)
    let r' : RunState nM nC nCV Locus :=
      { vr.run with nextChannelId := eu.2.1
                  , unhandledChs := eu.2.2
                  , nodeAcc := fun u => if u = v then vr.run.nodeAcc u + keptAmt else vr.run.nodeAcc u
                  , nodeLocus := fun u => if u = v then newLoc else vr.run.nodeLocus u
                  , pendingTokens := ts
                  , ledger := ledgerUnhandled vr.run.ledger m0 leakAmt }
    { world := w'
    , run := r'
    , inv := by
        have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
          intro m
          have hprev := vr.inv.2.1 m
          simp only [physicalHeld, h, sumTokens_cons, hm] at hprev
          simp only [r', physicalHeld, sumNodesAcc_update, ledgerUnhandled, m0]
          by_cases hm_eq : m = (cg.nodes v).measure
          · subst hm_eq
            simp only [v, ↓reduceIte] at hprev ⊢
            change (sumNodesAcc cg vr.run.nodeAcc (cg.nodes t.targetNode).measure + keptAmt) +
                   sumIntBufs vr.run.intBufs (cg.nodes t.targetNode).measure +
                   sumOutBufs vr.run.outChannels (cg.nodes t.targetNode).measure +
                   sumTokens ts (cg.nodes t.targetNode).measure =
                   (vr.run.ledger (cg.nodes t.targetNode).measure).held - leakAmt
            rw [← hprev, r_shift_d4]
            have hkl : keptAmt + leakAmt = t.amount := by
              dsimp only [leakAmt]; rw [Rat.add_comm keptAmt, r_sub_add_cancel]
            have hfin : ∀ (B S : Rat), B + (keptAmt + S) = (B + (t.amount + S)) - leakAmt := fun B S => by
              rw [← hkl, Rat.add_assoc keptAmt leakAmt S, Rat.add_comm leakAmt S, ← Rat.add_assoc keptAmt S leakAmt,
                  ← Rat.add_assoc B (keptAmt + S) leakAmt, r_add_sub_cancel]
            exact hfin _ _
          · have hne : (cg.nodes v).measure ≠ m := fun he => hm_eq he.symm
            simp only [v, hm_eq, hne, ↓reduceIte, Rat.zero_add, Rat.add_zero] at hprev ⊢
            exact hprev
        have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
        have hbeta : (0 : Rat) ≤ beta ∧ beta ≤ 1 := by
          dsimp only [beta]
          split
          · exact r_fclamp_bounds (show (0 : Rat) ≤ 1 by decide +kernel)
          · exact ⟨show (0 : Rat) ≤ 1 by decide +kernel, Rat.le_refl⟩
        have hkept0 : (0 : Rat) ≤ keptAmt := Rat.mul_nonneg hbeta.1 ht0
        have hleak0 : (0 : Rat) ≤ leakAmt := by
          have hle : beta * t.amount ≤ 1 * t.amount := mul_le_mul_of_nonneg_right (α := Rat) hbeta.2 ht0
          rw [Rat.one_mul] at hle
          exact r_sub_nonneg hle
        have hN' : ∀ u : Fin nCV, (0 : Rat) ≤ r'.nodeAcc u := by
          intro u; dsimp only [r']; split
          · exact r_add_nonneg (vr.inv.2.2.1.1 u) hkept0
          · exact vr.inv.2.2.1.1 u
        have hT' : ∀ x ∈ r'.pendingTokens, (0 : Rat) ≤ x.amount :=
          fun x hx => vr.inv.2.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
        refine ⟨ledgerUnhandled_balanced vr.run.ledger vr.inv.1 m0 leakAmt, hHeldEq, ?_, vr.inv.2.2.2⟩
        refine ⟨hN', vr.inv.2.2.1.2.1, vr.inv.2.2.1.2.2.1, hT', ?_⟩
        exact ledgerUnhandled_nonneg cg r' vr.run.ledger vr.inv.2.2.1.2.2.2.2 m0 hleak0 rfl hHeldEq
          (physicalHeld_nonneg cg r' hN' vr.inv.2.2.1.2.1 vr.inv.2.2.1.2.2.1 hT') }

/-- Primitive 4: Leak (continuous 2A-1 pooled) or dead-state flush (discrete) `delta` from `nodeAcc[v]`
    (clamped safely to `[0, nodeAcc v]` so `0 ≤ nodeAcc' v` is guaranteed unconditionally). -/
def vrLeakNode {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (v : Fin nCV) (delta dTau : Rat) (isCont : Bool) : VerifiedRun cg W Locus :=
  let d := fclamp delta 0 (vr.run.nodeAcc v)
  if d ≤ 0 then vr
  else
    let m0 := (cg.nodes v).measure
    let loc := (vr.run.nodeLocus v).getD vr.run.initLocus
    let pKey := if isCont then some (.nodeLeak v.val) else none
    let eu := emitUnhandled adp vr.world vr.run.nextChannelId vr.run.unhandledChs m0 dTau d loc pKey vr.run.sourceTag
    let r' : RunState nM nC nCV Locus :=
      { vr.run with nextChannelId := eu.2.1
                  , unhandledChs := eu.2.2
                  , nodeAcc := fun u => if u = v then vr.run.nodeAcc u + (-d) else vr.run.nodeAcc u
                  , ledger := ledgerUnhandled vr.run.ledger m0 d }
    { world := eu.1
    , run := r'
    , inv := by
        have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
          intro m
          have hprev := vr.inv.2.1 m
          simp only [r', physicalHeld, sumNodesAcc_update, ledgerUnhandled, m0]
          by_cases hm : m = (cg.nodes v).measure
          · subst hm; simp only [↓reduceIte]
            change sumNodesAcc cg vr.run.nodeAcc (cg.nodes v).measure + -d +
                   sumIntBufs vr.run.intBufs (cg.nodes v).measure +
                   sumOutBufs vr.run.outChannels (cg.nodes v).measure +
                   sumTokens vr.run.pendingTokens (cg.nodes v).measure =
                   (vr.run.ledger (cg.nodes v).measure).held - d
            rw [← hprev, r_sub_eq_add_neg]; unfold physicalHeld
            exact r_shift_end4 _ _ _ _ _
          · have hne : (cg.nodes v).measure ≠ m := fun he => hm he.symm
            simp only [hm, hne, ↓reduceIte, Rat.add_zero]; exact hprev
        have hdb := r_fclamp_bounds (x := delta) (vr.inv.2.2.1.1 v)
        have hN' : ∀ u : Fin nCV, (0 : Rat) ≤ r'.nodeAcc u := by
          intro u; dsimp only [r']
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte, ← r_sub_eq_add_neg]
            exact r_sub_nonneg hdb.2
          · simp only [huv, ↓reduceIte]; exact vr.inv.2.2.1.1 u
        refine ⟨ledgerUnhandled_balanced vr.run.ledger vr.inv.1 m0 d, hHeldEq, ?_, vr.inv.2.2.2⟩
        refine ⟨hN', vr.inv.2.2.1.2.1, vr.inv.2.2.1.2.2.1, vr.inv.2.2.1.2.2.2.1, ?_⟩
        exact ledgerUnhandled_nonneg cg r' vr.run.ledger vr.inv.2.2.1.2.2.2.2 m0 hdb.1 rfl hHeldEq
          (physicalHeld_nonneg cg r' hN' vr.inv.2.2.1.2.1 vr.inv.2.2.1.2.2.1 vr.inv.2.2.1.2.2.2.1) }

def routeAllocated {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (m0 : Fin nM) (locus : Locus) (isCont : Bool) (sk : StreamKey) (remDt : Rat)
    (allocs : List (CoreEdge nCV × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (nextZeroHops : Nat := 0) :
    W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) :=
  match allocs with
  | [] => (w, bufs, toks)
  | (e, share) :: rest =>
    if share = 0 then
      routeAllocated adp w m0 locus isCont sk remDt rest bufs toks nextZeroHops
    else
      match e.bandwidth with
      | .infinite =>
        routeAllocated adp w m0 locus isCont sk remDt rest bufs
          ({ targetNode := e.toNode, measureId := m0, amount := share, locus := locus
           , isContinuous := isCont, streamKey := sk, remDt := remDt
           , zeroHops := nextZeroHops } :: toks)
          nextZeroHops
      | .finite b =>
        match addToIntBuf adp w e.edgeId m0 share locus remDt bufs with
        | some (w1, bufs') =>
          routeAllocated adp w1 m0 locus isCont sk remDt rest bufs' toks nextZeroHops
        | none =>
          let newBuf : IntBuf nM nCV Locus :=
            { edgeId := e.edgeId, targetNode := e.toNode
            , measureId := m0, bandwidth := .finite (clampNonneg b), q := share
            , locus := locus, availDt := clampNonneg remDt }
          routeAllocated adp w m0 locus isCont sk remDt rest (bufs ++ [newBuf]) toks nextZeroHops

theorem routeAllocated_sum {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (m0 : Fin nM) (locus : Locus) (isCont : Bool) (sk : StreamKey) (remDt : Rat)
    (allocs : List (CoreEdge nCV × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (m : Fin nM) (nextZeroHops : Nat := 0) :
    let res := routeAllocated adp w m0 locus isCont sk remDt allocs bufs toks nextZeroHops
    sumIntBufs res.2.1 m + sumTokens res.2.2 m =
    sumIntBufs bufs m + sumTokens toks m +
    (if m0 = m then allocs.foldl (fun acc p => acc + p.2) 0 else 0) := by
  have hbt : ∀ (B T s R : Rat), B + (s + T) + R = (B + T) + (s + R) := fun B T s R => by
    rw [Rat.add_comm s T, ← Rat.add_assoc B T s, Rat.add_assoc (B + T) s R]
  have hbi : ∀ (B T s R : Rat), (B + s) + T + R = (B + T) + (s + R) := fun B T s R => by
    rw [Rat.add_assoc B s T, Rat.add_comm s T, ← Rat.add_assoc B T s, Rat.add_assoc (B + T) s R]
  induction allocs generalizing w bufs toks with
  | nil => simp [routeAllocated, Rat.add_zero]
  | cons p rest ih =>
    rcases p with ⟨e, share⟩
    simp only [routeAllocated, List.foldl_cons, Rat.zero_add]
    rw [foldl_add_shift (fun q : CoreEdge nCV × Rat => q.2) rest share]
    by_cases hs0 : share = 0
    · simp only [hs0, ↓reduceIte, Rat.zero_add]
      exact ih w bufs toks
    · simp only [hs0, ↓reduceIte]
      cases e.bandwidth with
      | infinite =>
        rw [ih]; simp only [sumTokens_cons]
        by_cases hm : m0 = m
        · simp only [hm, ↓reduceIte]; exact hbt _ _ _ _
        · simp only [hm, ↓reduceIte, Rat.zero_add, Rat.add_zero]
      | finite b =>
        cases hadd : addToIntBuf adp w e.edgeId m0 share locus remDt bufs with
        | some p1 =>
          rw [ih, addToIntBuf_sum adp w p1.1 e.edgeId m0 share locus remDt bufs p1.2 m hadd]
          by_cases hm : m0 = m
          · simp only [hm, ↓reduceIte]; exact hbi _ _ _ _
          · simp only [hm, ↓reduceIte, Rat.add_zero]
        | none =>
          rw [ih, sumIntBufs_append, sumIntBufs_cons]
          have hnil : sumIntBufs ([] : List (IntBuf nM nCV Locus)) m = 0 := rfl
          rw [hnil, Rat.add_zero]
          by_cases hm : m0 = m
          · simp only [hm, ↓reduceIte]; exact hbi _ _ _ _
          · simp only [hm, ↓reduceIte, Rat.add_zero]

theorem routeAllocated_nonneg {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (m0 : Fin nM) (locus : Locus) (isCont : Bool) (sk : StreamKey) (remDt : Rat)
    (allocs : List (CoreEdge nCV × Rat)) (hal : ∀ p ∈ allocs, (0 : Rat) ≤ p.2)
    (bufs : List (IntBuf nM nCV Locus)) (hb0 : ∀ b ∈ bufs, (0 : Rat) ≤ b.q)
    (toks : List (Token nM nCV Locus)) (ht0 : ∀ t ∈ toks, (0 : Rat) ≤ t.amount)
    (nextZeroHops : Nat := 0) :
    let res := routeAllocated adp w m0 locus isCont sk remDt allocs bufs toks nextZeroHops
    (∀ b ∈ res.2.1, (0 : Rat) ≤ b.q) ∧ (∀ t ∈ res.2.2, (0 : Rat) ≤ t.amount) := by
  induction allocs generalizing w bufs toks with
  | nil => exact ⟨hb0, ht0⟩
  | cons p rest ih =>
    rcases p with ⟨e, share⟩
    have hs : (0 : Rat) ≤ share := hal (e, share) (List.Mem.head _)
    have hrest : ∀ q ∈ rest, (0 : Rat) ≤ q.2 := fun q hq => hal q (List.Mem.tail _ hq)
    simp only [routeAllocated]
    by_cases hs0 : share = 0
    · simp only [hs0, ↓reduceIte]; exact ih w hrest bufs hb0 toks ht0
    · simp only [hs0, ↓reduceIte]
      cases e.bandwidth with
      | infinite =>
        apply ih w hrest bufs hb0
        intro t ht; cases ht with
        | head => exact hs
        | tail _ hm => exact ht0 t hm
      | finite b =>
        cases hadd : addToIntBuf adp w e.edgeId m0 share locus remDt bufs with
        | some p1 =>
          exact ih p1.1 hrest p1.2 (addToIntBuf_nonneg adp w p1.1 e.edgeId m0 hs locus remDt bufs p1.2 hb0 hadd) toks ht0
        | none =>
          apply ih w hrest _ _ toks ht0
          intro x hx
          rw [List.mem_append, List.mem_singleton] at hx
          cases hx with
          | inl hm => exact hb0 x hm
          | inr heq => rw [heq]; exact hs

/-- Primitive 5A: Fire discrete threshold quantum `amt` (`0 ≤ amt ≤ nodeAcc[v]`) from `.lif` node `v`. -/
def vrFireFromNode {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (v : Fin nCV) (amt dTau : Rat) (locus : Locus) (es : List (CoreEdge nCV))
    (hamt : (0 : Rat) ≤ amt ∧ amt ≤ vr.run.nodeAcc v) : VerifiedRun cg W Locus :=
  let m0 := (cg.nodes v).measure
  let sk := StreamKey.lifPulse v.val
  let al := allocateEdges es amt
  let allocs := al.1
  let rem := al.2
  let rt := routeAllocated adp vr.world m0 locus false sk dTau allocs vr.run.intBufs vr.run.pendingTokens
  let w1 := rt.1; let bufs' := rt.2.1; let toks' := rt.2.2
  let eu := emitUnhandled adp w1 vr.run.nextChannelId vr.run.unhandledChs m0 dTau rem locus none vr.run.sourceTag
  let r' : RunState nM nC nCV Locus :=
    { vr.run with nextChannelId := eu.2.1
                , unhandledChs := eu.2.2
                , nodeAcc := fun u => if u = v then vr.run.nodeAcc u + (-amt) else vr.run.nodeAcc u
                , intBufs := bufs'
                , pendingTokens := toks'
                , ledger := ledgerUnhandled vr.run.ledger m0 rem }
  { world := eu.1
  , run := r'
  , inv := by
      have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
        intro m
        have hprev := vr.inv.2.1 m
        have halloc := allocateEdges_sum es amt
        have hroute := routeAllocated_sum adp vr.world m0 locus false sk dTau allocs vr.run.intBufs vr.run.pendingTokens m
        dsimp only [m0] at halloc hroute
        simp only [r', physicalHeld, sumNodesAcc_update, ledgerUnhandled, m0, bufs', toks', rt]
        rw [r_rearr4 _ (sumIntBufs _ m) (sumOutBufs vr.run.outChannels m) (sumTokens _ m), hroute]
        by_cases hm : m = (cg.nodes v).measure
        · subst hm; simp only [↓reduceIte]
          change (sumNodesAcc cg vr.run.nodeAcc (cg.nodes v).measure + -amt) +
                 sumOutBufs vr.run.outChannels (cg.nodes v).measure +
                 (sumIntBufs vr.run.intBufs (cg.nodes v).measure + sumTokens vr.run.pendingTokens (cg.nodes v).measure +
                  allocs.foldl (fun acc p => acc + p.2) 0) =
                 (vr.run.ledger (cg.nodes v).measure).held - rem
          rw [← hprev]; unfold physicalHeld
          rw [r_rearr4 (sumNodesAcc cg vr.run.nodeAcc _) (sumIntBufs vr.run.intBufs _) (sumOutBufs vr.run.outChannels _) (sumTokens vr.run.pendingTokens _)]
          have hA_eq : allocs.foldl (fun acc p => acc + p.2) 0 = amt + -rem := by
            have := congrArg (fun z => z - rem) halloc
            rw [r_add_sub_cancel] at this; rw [this, r_sub_eq_add_neg]
          rw [hA_eq, r_sub_eq_add_neg]
          have hfin : ∀ (N O B : Rat), (N + -amt) + O + (B + (amt + -rem)) = (N + O + B) + -rem := fun N O B => by
            calc (N + -amt) + O + (B + (amt + -rem))
                = (N + O + B) + (-amt + (amt + -rem)) := by
                    rw [Rat.add_assoc N (-amt) O, Rat.add_comm (-amt) O, ← Rat.add_assoc N O (-amt)]
                    rw [Rat.add_assoc (N + O) (-amt) (B + (amt + -rem)),
                        Rat.add_comm (-amt) (B + (amt + -rem)),
                        Rat.add_assoc B (amt + -rem) (-amt),
                        ← Rat.add_assoc (N + O) B ((amt + -rem) + -amt),
                        Rat.add_comm (amt + -rem) (-amt)]
              _ = (N + O + B) + -rem := by
                    rw [← Rat.add_assoc (-amt) amt (-rem), Rat.add_comm (-amt) amt,
                        Rat.add_neg_cancel, Rat.zero_add]
          exact hfin _ _ _
        · have hne : (cg.nodes v).measure ≠ m := fun he => hm he.symm
          simp only [hm, hne, ↓reduceIte, Rat.add_zero]
          rw [← hprev]; unfold physicalHeld
          exact (r_rearr4 _ _ _ _).symm
      have hal_nn := allocateEdges_nonneg es hamt.1
      have hrt_nn := routeAllocated_nonneg adp vr.world m0 locus false sk dTau allocs hal_nn.1
        vr.run.intBufs vr.inv.2.2.1.2.1 vr.run.pendingTokens vr.inv.2.2.1.2.2.2.1
      have hN' : ∀ u : Fin nCV, (0 : Rat) ≤ r'.nodeAcc u := by
        intro u; dsimp only [r']
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte, ← r_sub_eq_add_neg]; exact r_sub_nonneg hamt.2
        · simp only [huv, ↓reduceIte]; exact vr.inv.2.2.1.1 u
      refine ⟨ledgerUnhandled_balanced vr.run.ledger vr.inv.1 m0 rem, hHeldEq, ?_, vr.inv.2.2.2⟩
      refine ⟨hN', hrt_nn.1, vr.inv.2.2.1.2.2.1, hrt_nn.2, ?_⟩
      exact ledgerUnhandled_nonneg cg r' vr.run.ledger vr.inv.2.2.1.2.2.2.2 m0 hal_nn.2 rfl hHeldEq
        (physicalHeld_nonneg cg r' hN' hrt_nn.1 vr.inv.2.2.1.2.2.1 hrt_nn.2) }

/-- Primitive 5B: Route head token of `pendingTokens` through a pure `.router` node
    (flushing sub-`quantumEpsilon` dust on ALL contractive zero-latency cycles via Pigeonhole `zeroHops ≥ nCV`,
    including continuous streams, without ever dropping tiny-`dTau` slices on acyclic DAG paths!). -/
def vrRouteHeadInternal {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dTau qEps : Rat)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts) : VerifiedRun cg W Locus :=
  match h : vr.run.pendingTokens with
  | [] => False.elim (by rcases htok with ⟨t, ts, heq⟩; rw [h] at heq; cases heq)
  | t :: ts =>
    let v := t.targetNode
    let m0 := t.measureId
    if decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps) then
      let pKey := if t.isContinuous then some (.routerSpill v.val t.streamKey) else none
      let eu := emitUnhandled adp vr.world vr.run.nextChannelId vr.run.unhandledChs m0 dTau t.amount t.locus pKey vr.run.sourceTag
      let r' : RunState nM nC nCV Locus :=
        { vr.run with nextChannelId := eu.2.1
                    , unhandledChs := eu.2.2
                    , pendingTokens := ts
                    , ledger := ledgerUnhandled vr.run.ledger m0 t.amount }
      { world := eu.1
      , run := r'
      , inv := by
          have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
            intro m
            have hprev := vr.inv.2.1 m
            simp only [physicalHeld, h, sumTokens_cons] at hprev
            simp only [r', physicalHeld, ledgerUnhandled, m0]
            by_cases hm : m = t.measureId
            · subst hm; simp only [↓reduceIte] at hprev ⊢
              change sumNodesAcc cg vr.run.nodeAcc t.measureId + sumIntBufs vr.run.intBufs t.measureId +
                     sumOutBufs vr.run.outChannels t.measureId + sumTokens ts t.measureId =
                     (vr.run.ledger t.measureId).held - t.amount
              rw [← hprev, Rat.add_comm t.amount (sumTokens ts t.measureId), ← Rat.add_assoc, r_add_sub_cancel]
            · have hne : t.measureId ≠ m := fun he => hm he.symm
              simp only [hm, hne, ↓reduceIte, Rat.zero_add] at hprev ⊢; exact hprev
          have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
          have hT' : ∀ x ∈ r'.pendingTokens, (0 : Rat) ≤ x.amount :=
            fun x hx => vr.inv.2.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
          refine ⟨ledgerUnhandled_balanced vr.run.ledger vr.inv.1 m0 t.amount, hHeldEq, ?_, vr.inv.2.2.2⟩
          refine ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, vr.inv.2.2.1.2.2.1, hT', ?_⟩
          exact ledgerUnhandled_nonneg cg r' vr.run.ledger vr.inv.2.2.1.2.2.2.2 m0 ht0 rfl hHeldEq
            (physicalHeld_nonneg cg r' vr.inv.2.2.1.1 vr.inv.2.2.1.2.1 vr.inv.2.2.1.2.2.1 hT') }
    else
      let es := coreOutEdges cg v
      let al := allocateEdges es t.amount
      let allocs := al.1
      let rem := al.2
      let rt := routeAllocated adp vr.world m0 t.locus t.isContinuous t.streamKey t.remDt allocs vr.run.intBufs ts (t.zeroHops + 1)
      let w1 := rt.1; let bufs' := rt.2.1; let toks' := rt.2.2
      let pKey := if t.isContinuous then some (.routerSpill v.val t.streamKey) else none
      let eu := emitUnhandled adp w1 vr.run.nextChannelId vr.run.unhandledChs m0 dTau rem t.locus pKey vr.run.sourceTag
      let r' : RunState nM nC nCV Locus :=
        { vr.run with nextChannelId := eu.2.1
                    , unhandledChs := eu.2.2
                    , intBufs := bufs'
                    , pendingTokens := toks'
                    , ledger := ledgerUnhandled vr.run.ledger m0 rem }
      { world := eu.1
      , run := r'
      , inv := by
          have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
            intro m
            have hprev := vr.inv.2.1 m
            have halloc := allocateEdges_sum es t.amount
            have hroute := routeAllocated_sum adp vr.world m0 t.locus t.isContinuous t.streamKey t.remDt allocs vr.run.intBufs ts m (t.zeroHops + 1)
            dsimp only [m0] at halloc hroute
            simp only [physicalHeld, h, sumTokens_cons] at hprev
            simp only [r', physicalHeld, ledgerUnhandled, m0, bufs', toks', rt]
            rw [r_rearr4 _ (sumIntBufs _ m) (sumOutBufs vr.run.outChannels m) (sumTokens _ m), hroute]
            by_cases hm : m = t.measureId
            · subst hm; simp only [↓reduceIte] at hprev ⊢
              change sumNodesAcc cg vr.run.nodeAcc t.measureId + sumOutBufs vr.run.outChannels t.measureId +
                     (sumIntBufs vr.run.intBufs t.measureId + sumTokens ts t.measureId +
                      allocs.foldl (fun acc p => acc + p.2) 0) =
                     (vr.run.ledger t.measureId).held - rem
              rw [← hprev]
              rw [r_rearr4 (sumNodesAcc cg vr.run.nodeAcc _) (sumIntBufs vr.run.intBufs _) (sumOutBufs vr.run.outChannels _) (t.amount + sumTokens ts _)]
              have hA_eq : allocs.foldl (fun acc p => acc + p.2) 0 = t.amount + -rem := by
                have := congrArg (fun z => z - rem) halloc
                rw [r_add_sub_cancel] at this; rw [this, r_sub_eq_add_neg]
              rw [hA_eq, r_sub_eq_add_neg]
              have hfin : ∀ (NO I S : Rat), NO + (I + S + (t.amount + -rem)) = NO + (I + (t.amount + S)) + -rem :=
                fun NO I S => by
                  rw [← Rat.add_assoc (I + S) t.amount (-rem), ← Rat.add_assoc NO]
                  congr 1; rw [Rat.add_assoc I S t.amount, Rat.add_comm S t.amount]
              exact hfin _ _ _
            · have hne : t.measureId ≠ m := fun he => hm he.symm
              simp only [hm, hne, ↓reduceIte, Rat.zero_add, Rat.add_zero] at hprev ⊢
              rw [← hprev]; exact (r_rearr4 _ _ _ _).symm
          have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
          have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
            fun x hx => vr.inv.2.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
          have hal_nn := allocateEdges_nonneg es ht0
          have hrt_nn := routeAllocated_nonneg adp vr.world m0 t.locus t.isContinuous t.streamKey t.remDt allocs hal_nn.1
            vr.run.intBufs vr.inv.2.2.1.2.1 ts hts0 (t.zeroHops + 1)
          refine ⟨ledgerUnhandled_balanced vr.run.ledger vr.inv.1 m0 rem, hHeldEq, ?_, vr.inv.2.2.2⟩
          refine ⟨vr.inv.2.2.1.1, hrt_nn.1, vr.inv.2.2.1.2.2.1, hrt_nn.2, ?_⟩
          exact ledgerUnhandled_nonneg cg r' vr.run.ledger vr.inv.2.2.1.2.2.2.2 m0 hal_nn.2 rfl hHeldEq
            (physicalHeld_nonneg cg r' vr.inv.2.2.1.1 hrt_nn.1 vr.inv.2.2.1.2.2.1 hrt_nn.2) }

/-- Primitive 6: Step ONE finite-B internal Skorokhod buffer (`targetEdgeId`) ONCE for its `availDt`
    (enabling multi-stage `IntBuf₁ → IntBuf₂ → OutCh` exact substep invariance while preserving 2B-1 cycle double-buffering!). -/
def vrStepOneIntBuf {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (targetEdgeId : Nat) : VerifiedRun cg W Locus :=
  let st := stepOneIntBufList targetEdgeId vr.run.intBufs
  let newBufs := st.1
  let emittedToks := st.2
  let r' : RunState nM nC nCV Locus :=
    { vr.run with intBufs := newBufs, pendingTokens := emittedToks ++ vr.run.pendingTokens }
  { world := vr.world
  , run := r'
  , inv := by
      have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
        intro m
        have hprev := vr.inv.2.1 m
        have hs := stepOneIntBufList_sum targetEdgeId vr.run.intBufs m
        dsimp only at hs
        simp only [r', physicalHeld, sumTokens_append, newBufs, emittedToks, st]
        rw [← hprev]; unfold physicalHeld
        have hfin : ∀ (N I' O E T0 I0 : Rat), I' + E = I0 →
            N + I' + O + (E + T0) = N + I0 + O + T0 := fun N I' O E T0 I0 he => by
          rw [← Rat.add_assoc (N + I' + O) E T0]
          congr 1
          rw [Rat.add_assoc (N + I') O E, Rat.add_comm O E,
              ← Rat.add_assoc (N + I') E O, Rat.add_assoc N I' E, he]
        exact hfin _ _ _ _ _ _ hs
      have hst_nn := stepOneIntBufList_nonneg targetEdgeId vr.run.intBufs vr.inv.2.2.1.2.1
      have hT' : ∀ t ∈ r'.pendingTokens, (0 : Rat) ≤ t.amount := by
        intro t ht; rw [List.mem_append] at ht
        cases ht with
        | inl h1 => exact hst_nn.2 t h1
        | inr h2 => exact vr.inv.2.2.1.2.2.2.1 t h2
      refine ⟨vr.inv.1, hHeldEq, ?_, vr.inv.2.2.2⟩
      exact ⟨vr.inv.2.2.1.1, hst_nn.1, vr.inv.2.2.1.2.2.1, hT', vr.inv.2.2.1.2.2.2.2⟩ }

/-- Primitive 7: Feed head token into an `OutCh` on `.worldOut` node `v` (FIFO append on open,
    unified `mergeLoci` on non-empty refill, records `availDt` & `closedOnOpen` for Stage-2 Causal Wave!). -/
def vrFeedHeadToOutCh {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts)
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat)
    (instId origNodeId : Nat) (tickDt : Rat) :
    VerifiedRun cg W Locus × Nat × Bool :=
  match h : vr.run.pendingTokens with
  | [] => False.elim (by rcases htok with ⟨t, ts, heq⟩; rw [h] at heq; cases heq)
  | t :: ts =>
    let v := t.targetNode
    let m0 := t.measureId
    have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
    have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
      fun x hx => vr.inv.2.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
    match href : refillOutCh adp vr.world t tickDt vr.run.outChannels with
    | some (w1, chs', cid) =>
      let r' : RunState nM nC nCV Locus :=
        { vr.run with outChannels := chs', pendingTokens := ts }
      ({ world := w1
       , run := r'
       , inv := by
           have hrp := refillOutCh_sum_nonneg adp vr.world w1 t ht0 tickDt vr.run.outChannels chs' cid
             vr.inv.2.2.1.2.2.1 href
           have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
             intro m
             have hprev := vr.inv.2.1 m
             simp only [physicalHeld, h, sumTokens_cons] at hprev
             simp only [r', physicalHeld, hrp.1 m]
             rw [← hprev]
             rw [← Rat.add_assoc (sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m) (sumOutBufs vr.run.outChannels m),
                 Rat.add_assoc]
           refine ⟨vr.inv.1, hHeldEq, ?_, ?_⟩
           · exact ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, hrp.2.1, hts0, vr.inv.2.2.1.2.2.2.2⟩
           · intro hnc; exact hrp.2.2 (vr.inv.2.2.2 hnc) }, cid, false)
    | none =>
      let cid := vr.run.nextChannelId
      let fsk : StreamKey := if t.isContinuous then t.streamKey else .outFlow cid
      let openInfo : ChannelOpenInfo nM nC Locus :=
        { channelId := cid, direction := .out, instanceId := instId, nodeId := origNodeId
        , measureId := m0, conceptId := some conceptId
        , params := params, topologyBandwidth := topoB, locus := t.locus
        , sourceTag := vr.run.sourceTag }
      let (w1raw, reply) := adp.openChannel vr.world openInfo
      let w1 :=
        match reply.effectiveB with
        | .finite b =>
          if b < 0 then adp.onDiagnostic w1raw { code := .bandwidthClamped, channelId := cid }
          else w1raw
        | .infinite => w1raw
      let effB := clampBandwidth reply.effectiveB
      let loc1 := reply.newLocus.getD t.locus
      let newCh : OutChState nM nC nCV Locus :=
        { channelId := cid, nodeId := v, measureId := m0, conceptId := conceptId
        , params := params, effB := effB, q := t.amount, locus := loc1
        , streamKey := if t.isContinuous then some t.streamKey else none
        , flowStreamKey := fsk
        , fedThisTick := true, steppedThisTick := false, closed := false
        , woken := false
        , availDt := clampNonneg (fmin t.remDt tickDt)
        , closedOnOpen := reply.shouldClose
        , zeroHops := t.zeroHops }
      let r' : RunState nM nC nCV Locus :=
        { vr.run with nextChannelId := cid + 1
                    , outChannels := vr.run.outChannels ++ [newCh]
                    , pendingTokens := ts }
      ({ world := w1
       , run := r'
       , inv := by
           have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
             intro m
             have hprev := vr.inv.2.1 m
             simp only [physicalHeld, h, sumTokens_cons] at hprev
             simp only [r', physicalHeld, sumOutBufs_append, sumOutBufs_cons, newCh, m0]
             change sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m +
                    (sumOutBufs vr.run.outChannels m + ((if t.measureId = m then t.amount else 0) + 0)) +
                    sumTokens ts m = (vr.run.ledger m).held
             rw [Rat.add_zero, ← hprev]
             rw [← Rat.add_assoc (sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m) (sumOutBufs vr.run.outChannels m),
                 Rat.add_assoc]
           have hO' : ∀ c ∈ r'.outChannels, (0 : Rat) ≤ c.q := by
             intro c hc; rw [List.mem_append, List.mem_singleton] at hc
             cases hc with
             | inl h1 => exact vr.inv.2.2.1.2.2.1 c h1
             | inr h2 => rw [h2]; exact ht0
           refine ⟨vr.inv.1, hHeldEq, ?_, ?_⟩
           · exact ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, hO', hts0, vr.inv.2.2.1.2.2.2.2⟩
           · intro hnc c hc hcl
             rw [List.mem_append, List.mem_singleton] at hc
             cases hc with
             | inl h1 => exact vr.inv.2.2.2 hnc c h1 hcl
             | inr h2 => rw [h2] at hcl; cases hcl }, cid, reply.shouldClose)

def routeMatchList {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (m0 : Fin nM) (isCont : Bool) (sk : StreamKey) (remDt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus)) :
    W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) × List (Locus × Rat) × Rat :=
  match items with
  | [] => (w, bufs, toks, [], 0)
  | (rep, mu) :: rest =>
    let al := allocateEdges matchEdges mu
    let rt := routeAllocated adp w m0 rep.hitLocus isCont sk remDt al.1 bufs toks
    let rm := routeMatchList adp rt.1 m0 isCont sk remDt matchEdges rest rt.2.1 rt.2.2
    (rm.1, rm.2.1, rm.2.2.1, (rep.hitLocus, al.2) :: rm.2.2.2.1, al.2 + rm.2.2.2.2)

theorem routeMatchList_sum {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (m0 : Fin nM) (isCont : Bool) (sk : StreamKey) (remDt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (m : Fin nM) :
    let res := routeMatchList adp w m0 isCont sk remDt matchEdges items bufs toks
    sumIntBufs res.2.1 m + sumTokens res.2.2.1 m + (if m0 = m then res.2.2.2.2 else 0) =
    sumIntBufs bufs m + sumTokens toks m + (if m0 = m then sumList (items.map (·.2)) else 0) := by
  induction items generalizing w bufs toks with
  | nil =>
    simp only [routeMatchList, List.map_nil, sumList]
    rfl
  | cons item rest ih =>
    rcases item with ⟨rep, mu⟩
    simp only [routeMatchList, List.map_cons, sumList]
    have halloc := allocateEdges_sum matchEdges mu
    have hroute := routeAllocated_sum adp w m0 rep.hitLocus isCont sk remDt (allocateEdges matchEdges mu).1 bufs toks m
    have hih := ih (routeAllocated adp w m0 rep.hitLocus isCont sk remDt (allocateEdges matchEdges mu).1 bufs toks).1
                   (routeAllocated adp w m0 rep.hitLocus isCont sk remDt (allocateEdges matchEdges mu).1 bufs toks).2.1
                   (routeAllocated adp w m0 rep.hitLocus isCont sk remDt (allocateEdges matchEdges mu).1 bufs toks).2.2
    dsimp only at halloc hroute hih
    by_cases hm : m0 = m
    · subst hm
      simp only [↓reduceIte] at hroute hih ⊢
      let R := routeMatchList adp
        (routeAllocated adp w m0 rep.hitLocus isCont sk remDt (allocateEdges matchEdges mu).1 bufs toks).1
        m0 isCont sk remDt matchEdges rest
        (routeAllocated adp w m0 rep.hitLocus isCont sk remDt (allocateEdges matchEdges mu).1 bufs toks).2.1
        (routeAllocated adp w m0 rep.hitLocus isCont sk remDt (allocateEdges matchEdges mu).1 bufs toks).2.2
      change sumIntBufs R.2.1 m0 + sumTokens R.2.2.1 m0 + ((allocateEdges matchEdges mu).2 + R.2.2.2.2) =
             sumIntBufs bufs m0 + sumTokens toks m0 + (mu + sumList (rest.map (·.2)))
      rw [Rat.add_comm (allocateEdges matchEdges mu).2 R.2.2.2.2, ← Rat.add_assoc, hih, hroute]
      have hfin : ∀ (B A S U : Rat), A + U = mu → (B + A + S) + U = B + (mu + S) := fun B A S U he => by
        rw [Rat.add_assoc B A S, Rat.add_assoc B (A + S) U, Rat.add_assoc A S U,
            Rat.add_comm S U, ← Rat.add_assoc A U S, he]
      exact hfin _ _ _ _ halloc
    · simp only [hm, ↓reduceIte, Rat.add_zero] at hroute hih ⊢
      rw [hih, hroute]

theorem routeMatchList_nonneg {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (m0 : Fin nM) (isCont : Bool) (sk : StreamKey) (remDt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat)) (hit0 : ∀ p ∈ items, (0 : Rat) ≤ p.2)
    (bufs : List (IntBuf nM nCV Locus)) (hb0 : ∀ b ∈ bufs, (0 : Rat) ≤ b.q)
    (toks : List (Token nM nCV Locus)) (ht0 : ∀ t ∈ toks, (0 : Rat) ≤ t.amount) :
    let res := routeMatchList adp w m0 isCont sk remDt matchEdges items bufs toks
    (∀ b ∈ res.2.1, (0 : Rat) ≤ b.q) ∧ (∀ t ∈ res.2.2.1, (0 : Rat) ≤ t.amount) ∧ (0 : Rat) ≤ res.2.2.2.2 := by
  induction items generalizing w bufs toks with
  | nil => exact ⟨hb0, ht0, Rat.le_refl⟩
  | cons item rest ih =>
    rcases item with ⟨rep, mu⟩
    have hmu0 : (0 : Rat) ≤ mu := hit0 (rep, mu) (List.Mem.head _)
    have hal := allocateEdges_nonneg matchEdges hmu0
    let rt := routeAllocated adp w m0 rep.hitLocus isCont sk remDt (allocateEdges matchEdges mu).1 bufs toks
    have hrt := routeAllocated_nonneg adp w m0 rep.hitLocus isCont sk remDt (allocateEdges matchEdges mu).1 hal.1
      bufs hb0 toks ht0
    have hih := ih rt.1 (fun q hq => hit0 q (List.Mem.tail _ hq)) rt.2.1 hrt.1 rt.2.2 hrt.2
    exact ⟨hih.1, hih.2.1, r_add_nonneg hal.2 hih.2.2⟩

private theorem zip_map_snd {α β : Type} (xs : List α) (f : α → β) :
    (xs.zip (xs.map f)).map (·.2) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.zip_cons_cons, ih]

private theorem zip_snd_mem {α β : Type} (xs : List α) (ys : List β) {p : α × β}
    (hp : p ∈ xs.zip ys) : p.2 ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at hp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hp
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      cases hp with
      | inl h1 => rw [h1]; exact List.Mem.head _
      | inr h2 => exact List.Mem.tail _ (ih ys h2)

def cleanWeightSum {nCV : Nat} (es : List (CoreEdge nCV)) : Rat :=
  (es.map (fun e => (e, clampNonneg e.weight))).foldl (fun acc p => acc + p.2) 0

def allocateFlow {nCV : Nat} (es : List (CoreEdge nCV)) (dq : Rat) : List (CoreEdge nCV × Rat) :=
  let clean := es.map (fun e => (e, clampNonneg e.weight))
  let W : Rat := clean.foldl (fun acc p => acc + p.2) 0
  if W ≤ 1 then
    clean.map (fun p => (p.1, p.2 * dq))
  else
    clean.map (fun p => (p.1, (p.2 / W) * dq))

private theorem cleanWeightSum_nonneg {nCV : Nat} (es : List (CoreEdge nCV)) :
    (0 : Rat) ≤ cleanWeightSum es := by
  unfold cleanWeightSum
  have hgen : ∀ (l : List (CoreEdge nCV)) (init : Rat), (0 : Rat) ≤ init →
      (0 : Rat) ≤ (l.map (fun e => (e, clampNonneg e.weight))).foldl (fun acc p => acc + p.2) init := by
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons e es ih =>
      intro init hi
      simp only [List.map_cons, List.foldl_cons]
      exact ih _ (r_add_nonneg hi (clampNonneg_nonneg e.weight))
  exact hgen es 0 Rat.le_refl

theorem allocateFlow_sum {nCV : Nat} (es : List (CoreEdge nCV)) (dq : Rat) :
    (allocateFlow es dq).foldl (fun acc p => acc + p.2) 0 =
    fclamp (cleanWeightSum es) 0 1 * dq := by
  unfold allocateFlow cleanWeightSum
  let clean := es.map (fun e => (e, clampNonneg e.weight))
  let W : Rat := clean.foldl (fun acc p => acc + p.2) 0
  have hW0 : (0 : Rat) ≤ W := cleanWeightSum_nonneg es
  have hmax : fmax (0 : Rat) W = W := by
    unfold fmax; split
    · rfl
    · rename_i hn; exact False.elim (hn hW0)
  change (if W ≤ 1 then clean.map (fun p => (p.1, p.2 * dq))
          else clean.map (fun p => (p.1, (p.2 / W) * dq))).foldl (fun acc p => acc + p.2) 0 =
         fmin (1 : Rat) (fmax (0 : Rat) W) * dq
  rw [hmax]
  by_cases hW : W ≤ 1
  · simp only [hW, ↓reduceIte, foldl_map_mul_snd]
    rw [fmin_eq_right (α := Rat) hW]
  · simp only [hW, ↓reduceIte]
    have h1leW : (1 : Rat) ≤ W := Rat.le_of_lt (Rat.not_le.mp hW)
    rw [fmin_eq_left (α := Rat) h1leW, Rat.one_mul]
    have hWne : W ≠ 0 := fun he => hW (by rw [he]; decide +kernel)
    have hdiv : clean.map (fun p => (p.1, (p.2 / W) * dq)) =
                clean.map (fun p => (p.1, p.2 * (dq / W))) := by
      apply List.map_congr_left
      intro p _
      simp only [Prod.mk.injEq, true_and]
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm W⁻¹ dq]
    rw [hdiv, foldl_map_mul_snd, Rat.div_def, Rat.mul_comm dq W⁻¹, ← Rat.mul_assoc,
        Rat.mul_inv_cancel W hWne, Rat.one_mul]

theorem allocateFlow_nonneg {nCV : Nat} (es : List (CoreEdge nCV)) {dq : Rat} (hdq : (0 : Rat) ≤ dq) :
    ∀ p ∈ allocateFlow es dq, (0 : Rat) ≤ p.2 := by
  unfold allocateFlow
  let clean := es.map (fun e => (e, clampNonneg e.weight))
  let W : Rat := clean.foldl (fun acc p => acc + p.2) 0
  change ∀ p ∈ (if W ≤ 1 then clean.map (fun p => (p.1, p.2 * dq))
                else clean.map (fun p => (p.1, (p.2 / W) * dq))), (0 : Rat) ≤ p.2
  by_cases hW : W ≤ 1
  · simp only [hW, ↓reduceIte]
    intro p hp; rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨e, _, rfl⟩
    exact Rat.mul_nonneg (clampNonneg_nonneg e.weight) hdq
  · simp only [hW, ↓reduceIte]
    have hgt1 : (1 : Rat) < W := Rat.not_le.mp hW
    have h0le : (0 : Rat) ≤ W := Rat.le_trans (show (0 : Rat) ≤ 1 by decide +kernel) (Rat.le_of_lt hgt1)
    have hWne : W ≠ 0 := fun he => hW (by rw [he]; decide +kernel)
    have hWinv := OGMR.inv_pos (α := Rat) ⟨h0le, hWne.symm⟩
    intro p hp; rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨e, _, rfl⟩
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (clampNonneg_nonneg e.weight) hWinv.1) hdq

def hasReadyLifNode {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) : Bool :=
  (List.finRange nCV).any (fun v =>
    match cg.nodes v with
    | .lif _ theta _ => decide (theta > 0 ∧ r.nodeAcc v ≥ theta)
    | _ => false)

private def indexFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: indexFrom (i + 1) xs

/-- Helper for `OutCh` step callback + clamping diagnostics (`closedOnOpen = true` is a pure `(w, {})` no-op!). -/
private def vrCallOutStep {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (closedOnOpen isWakeAtZero : Bool)
    (cid : Nat) (m0 : Fin nM) (cId : Fin nC) (params : List Rat)
    (dtActual dq budget : Rat) (loc : Locus) (srcTag : Nat) :
    W × StepReply Locus :=
  if closedOnOpen then (w, {})
  else
    let didStep := isWakeAtZero || decide (dq > 0)
    if !didStep then (w, {})
    else
      let stRes := adp.stepChannel w
        { channelId := cid, direction := .out, measureId := m0
        , conceptId := some cId, params := params, dTau := dtActual
        , budget := .finite budget, locus := loc, sourceTag := srcTag }
      let stepRep := stRes.2
      let w1a :=
        if decide (stepRep.amount < 0) || decide (stepRep.amount > budget) then
          adp.onDiagnostic stRes.1 { code := .consumedClamped, channelId := cid }
        else stRes.1
      let matchHasNeg := stepRep.matchList.any (fun r => decide (r.gain < 0))
      let matchPosSum := sumList (stepRep.matchList.map (fun r => clampNonneg r.gain))
      let w1 :=
        if matchHasNeg || decide (matchPosSum > 1) then
          adp.onDiagnostic w1a { code := .matchGainClamped, channelId := cid }
        else w1a
      (w1, stepRep)

@[inline] private def letIn {α β : Type} (x : α) (f : α → β) : β := f x

private theorem pred_letIn_snd {W R α : Type} (P : R → Prop) (x : α) (f : α → W × R)
    (h : ∀ a, a = x → P (f a).2) : P (letIn x f).2 :=
  h x rfl

private theorem absorbed_letIn_snd {nM nC nCV : Nat} {W Locus α : Type}
    (x : α) (f : α → W × RunState nM nC nCV Locus) (m : Fin nM) (v : Rat)
    (h : ∀ a, a = x → ((f a).2.ledger m).absorbed = v) : ((letIn x f).2.ledger m).absorbed = v :=
  h x rfl

/-- Pure computational body of `vrSettleOutChAt` (separated from `.inv` so proof terms stay opaque to reduction). -/
private def vrSettleOutChWorldRun {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (pre : List (OutChState nM nC nCV Locus)) (ch : OutChState nM nC nCV Locus) (suf : List (OutChState nM nC nCV Locus))
    (dTau : Rat) (forceCloseIfEmpty isWakeAtZero : Bool) (closeRemDt : Rat) (closedOnOpen : Bool) :
    W × RunState nM nC nCV Locus :=
    let v := ch.nodeId
    let m0 := ch.measureId
    let Q := ch.q
    let dt := clampNonneg dTau
    let isZeroSlice := closedOnOpen || isWakeAtZero
    let effBStep : Bandwidth Rat := if isZeroSlice then .finite 0 else clampBandwidth ch.effB
    let dtActual : Rat :=
      if isZeroSlice then 0
      else match ch.effB with
        | .infinite => dt
        | .finite b =>
          if decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (Q < b * dt) then Q / b else dt
    let flowEdges := coreExitEdges cg v .flow
    let matchEdges := coreExitEdges cg v .match_
    let restEdges := coreExitEdges cg v .rest
    let W_flow : Rat := fclamp (cleanWeightSum flowEdges) 0 1
    let dq := sliceQty Q dtActual effBStep
    let budget := (1 - W_flow) * dq
    letIn (vrCallOutStep adp vr.world closedOnOpen isWakeAtZero ch.channelId m0 ch.conceptId ch.params dtActual dq budget ch.locus vr.run.sourceTag) fun outCall =>
    let w1 := outCall.1
    let stepRep := outCall.2
    let loc1 := stepRep.newLocus.getD ch.locus
    let consumed := fclamp stepRep.amount 0 budget
    let normMatches := normalizeMatches stepRep.matchList
    let gains := normMatches.map (·.gain)
    let isWorldClose := closedOnOpen || stepRep.shouldClose
    let finalLoc := loc1
    let q_after := Q - dq
    let hasUpstreamDeferred := !vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run
    let isDepletedClose :=
      (!isWakeAtZero) && (q_after = 0) &&
      (forceCloseIfEmpty || ch.streamKey.isNone || (!ch.fedThisTick && decide (dt > 0) && !hasUpstreamDeferred))
    let closing := isWorldClose || isDepletedClose
    let out := channelStep Q dtActual W_flow consumed gains effBStep closing
    let dtStream : Rat := dtActual
    let dtClose : Rat :=
      if isZeroSlice then clampNonneg closeRemDt
      else match ch.effB with
        | .infinite => dt
        | .finite _ => clampNonneg (dt - dtActual)
    let exitRemDt : Rat := if closing then dtClose else dtStream
    let sk := ch.flowStreamKey
    let flowCont : Bool := ch.streamKey.isSome || (match ch.effB with | .finite b => decide (b > 0) | .infinite => false)
    let flowAllocs := allocateFlow flowEdges dq
    letIn (routeAllocated adp w1 m0 loc1 flowCont sk dtStream flowAllocs vr.run.intBufs vr.run.pendingTokens (ch.zeroHops + 1)) fun rt1 =>
    let w2 := rt1.1; let bufs1 := rt1.2.1; let toks1 := rt1.2.2
    let matchCont := (!closing) || ((q_after = 0) && ch.streamKey.isSome)
    let matchPairs := normMatches.zip out.mu_matches
    letIn (routeMatchList adp w2 m0 matchCont sk exitRemDt matchEdges matchPairs bufs1 toks1) fun rm2 =>
    let w3 := rm2.1; let bufs2 := rm2.2.1; let toks2 := rm2.2.2.1
    let matchUnhList := rm2.2.2.2.1; let matchUnhSum := rm2.2.2.2.2
    let restCont := (!closing) || ((q_after = 0) && ch.streamKey.isSome)
    let restAl := allocateEdges restEdges out.mu_rest
    let restAllocs := restAl.1
    let restRem := restAl.2
    letIn (routeAllocated adp w3 m0 finalLoc restCont sk exitRemDt restAllocs bufs2 toks2) fun rt3 =>
    let w4 := rt3.1; let bufs3 := rt3.2.1; let toks3 := rt3.2.2
    let restPKey := if restCont then some (.restSpill v.val sk) else none
    letIn ((indexFrom 0 matchUnhList).foldl (fun (acc : W × Nat × List (UnhandledChState nM Locus)) ip =>
        let mpk := if matchCont then some (.matchSpill v.val ip.1 sk) else none
        emitUnhandled adp acc.1 acc.2.1 acc.2.2 m0 exitRemDt ip.2.2 ip.2.1 mpk vr.run.sourceTag)
        (w4, vr.run.nextChannelId, vr.run.unhandledChs)) fun eu2 =>
    letIn (emitUnhandled adp eu2.1 eu2.2.1 eu2.2.2 m0 exitRemDt restRem finalLoc restPKey vr.run.sourceTag) fun eu3 =>
    let w5 :=
      if closing then
        let reason := if isWorldClose then CloseReason.byWorld else CloseReason.depleted
        adp.closeChannel eu3.1
          { channelId := ch.channelId, direction := .out, measureId := m0
          , conceptId := some ch.conceptId, reason := reason, params := ch.params
          , locus := finalLoc, sourceTag := vr.run.sourceTag }
      else eu3.1
    let ch' : OutChState nM nC nCV Locus :=
      { ch with q := out.q_next, locus := finalLoc, closed := closing
              , steppedThisTick := ch.steppedThisTick || !isWakeAtZero
              , woken := false
              , closedOnOpen := false }
    let keptRot : Rat := flowAllocs.foldl (fun a p => a + p.2) 0 +
                         (sumList out.mu_matches - matchUnhSum) +
                         restAllocs.foldl (fun a p => a + p.2) 0
    let kept := keptRot + out.q_next
    let unh := matchUnhSum + restRem
    let r' : RunState nM nC nCV Locus :=
      { vr.run with nextChannelId := eu3.2.1
                  , unhandledChs := eu3.2.2
                  , intBufs := bufs3
                  , outChannels := pre ++ (ch' :: suf)
                  , pendingTokens := toks3
                  , ledger := ledgerWorldSettle vr.run.ledger m0 Q consumed kept unh }
    (w5, r')

private theorem vrSettleOutChWorldRun_inv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (targetChId : Nat)
    (pre : List (OutChState nM nC nCV Locus)) (ch : OutChState nM nC nCV Locus) (suf : List (OutChState nM nC nCV Locus))
    (hsp : splitActiveOutCh targetChId vr.run.outChannels = some (pre, ch, suf))
    (dTau : Rat) (forceCloseIfEmpty isWakeAtZero : Bool) (closeRemDt : Rat) (closedOnOpen : Bool) :
    RunInv cg (vrSettleOutChWorldRun adp vr pre ch suf dTau forceCloseIfEmpty isWakeAtZero closeRemDt closedOnOpen).2 := by
        unfold vrSettleOutChWorldRun
        dsimp only
        apply pred_letIn_snd (RunInv cg); intro outCall _
        apply pred_letIn_snd (RunInv cg); intro rt1 hrt1
        apply pred_letIn_snd (RunInv cg); intro rm2 hrm2
        apply pred_letIn_snd (RunInv cg); intro rt3 hrt3
        apply pred_letIn_snd (RunInv cg); intro eu2 _
        apply pred_letIn_snd (RunInv cg); intro eu3 _
        let v := ch.nodeId
        let m0 := ch.measureId
        let Q := ch.q
        let dt := clampNonneg dTau
        let isZeroSlice := closedOnOpen || isWakeAtZero
        let effBStep : Bandwidth Rat := if isZeroSlice then .finite 0 else clampBandwidth ch.effB
        let dtActual : Rat :=
          if isZeroSlice then 0
          else match ch.effB with
            | .infinite => dt
            | .finite b =>
              if decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (Q < b * dt) then Q / b else dt
        let flowEdges := coreExitEdges cg v .flow
        let matchEdges := coreExitEdges cg v .match_
        let restEdges := coreExitEdges cg v .rest
        let W_flow : Rat := fclamp (cleanWeightSum flowEdges) 0 1
        let dq := sliceQty Q dtActual effBStep
        let budget := (1 - W_flow) * dq
        let w1 := outCall.1
        let stepRep := outCall.2
        let loc1 := stepRep.newLocus.getD ch.locus
        let consumed := fclamp stepRep.amount 0 budget
        let normMatches := normalizeMatches stepRep.matchList
        let gains := normMatches.map (·.gain)
        let isWorldClose := closedOnOpen || stepRep.shouldClose
        let finalLoc := loc1
        let q_after := Q - dq
        let hasUpstreamDeferred := !vr.run.pendingTokens.isEmpty || hasReadyLifNode cg vr.run
        let isDepletedClose :=
          (!isWakeAtZero) && (q_after = 0) &&
          (forceCloseIfEmpty || ch.streamKey.isNone || (!ch.fedThisTick && decide (dt > 0) && !hasUpstreamDeferred))
        let closing := isWorldClose || isDepletedClose
        let out := channelStep Q dtActual W_flow consumed gains effBStep closing
        let dtStream : Rat := dtActual
        let dtClose : Rat :=
          if isZeroSlice then clampNonneg closeRemDt
          else match ch.effB with
            | .infinite => dt
            | .finite _ => clampNonneg (dt - dtActual)
        let exitRemDt : Rat := if closing then dtClose else dtStream
        let sk := ch.flowStreamKey
        let flowCont : Bool := ch.streamKey.isSome || (match ch.effB with | .finite b => decide (b > 0) | .infinite => false)
        let flowAllocs := allocateFlow flowEdges dq
        let w2 := rt1.1; let bufs1 := rt1.2.1; let toks1 := rt1.2.2
        let matchCont := (!closing) || ((q_after = 0) && ch.streamKey.isSome)
        let matchPairs := normMatches.zip out.mu_matches
        let w3 := rm2.1; let bufs2 := rm2.2.1; let toks2 := rm2.2.2.1
        let matchUnhList := rm2.2.2.2.1; let matchUnhSum := rm2.2.2.2.2
        let restCont := (!closing) || ((q_after = 0) && ch.streamKey.isSome)
        let restAl := allocateEdges restEdges out.mu_rest
        let restAllocs := restAl.1
        let restRem := restAl.2
        let w4 := rt3.1; let bufs3 := rt3.2.1; let toks3 := rt3.2.2
        let ch' : OutChState nM nC nCV Locus :=
          { ch with q := out.q_next, locus := finalLoc, closed := closing
                  , steppedThisTick := ch.steppedThisTick || !isWakeAtZero
                  , woken := false
                  , closedOnOpen := false }
        let keptRot : Rat := flowAllocs.foldl (fun a p => a + p.2) 0 +
                             (sumList out.mu_matches - matchUnhSum) +
                             restAllocs.foldl (fun a p => a + p.2) 0
        let kept := keptRot + out.q_next
        let unh := matchUnhSum + restRem
        let r' : RunState nM nC nCV Locus :=
          { vr.run with nextChannelId := eu3.2.1
                      , unhandledChs := eu3.2.2
                      , intBufs := bufs3
                      , outChannels := pre ++ (ch' :: suf)
                      , pendingTokens := toks3
                      , ledger := ledgerWorldSettle vr.run.ledger m0 Q consumed kept unh }
        change RunInv cg r'
        have hcs_eq := splitActiveOutCh_eq targetChId vr.run.outChannels pre suf ch hsp
        have hflow_sum : flowAllocs.foldl (fun a p => a + p.2) 0 + (0 : Rat) = out.mu_flow := by
          dsimp only [flowAllocs, out, channelStep, W_flow, dq]
          rw [Rat.add_zero]
          exact allocateFlow_sum flowEdges (sliceQty Q dtActual effBStep)
        have hrest_sum := allocateEdges_sum restEdges out.mu_rest
        dsimp only at hrest_sum
        have hcons : (((out.mu_flow + consumed) + sumList out.mu_matches) + out.mu_rest) + out.q_next = Q :=
          theorem1_conservation Q dtActual W_flow consumed gains effBStep closing
        have hQ_eq : (consumed + kept) + unh = Q := by
          have hunh0 : unh = (0 : Rat) + matchUnhSum + restRem := by dsimp only [unh]; rw [Rat.zero_add]
          rw [hunh0]
          change (consumed + (((flowAllocs.foldl (fun a p => a + p.2) 0 + (sumList out.mu_matches - matchUnhSum)) +
                 restAllocs.foldl (fun a p => a + p.2) 0) + out.q_next)) + (((0 : Rat) + matchUnhSum) + restRem) = Q
          rw [r_settle_lhs, hflow_sum, r_sub_add_cancel]
          change (((out.mu_flow + consumed) + sumList out.mu_matches) +
                 ((allocateEdges restEdges out.mu_rest).1.foldl (fun a p => a + p.2) 0 + (allocateEdges restEdges out.mu_rest).2)) +
                 out.q_next = Q
          rw [hrest_sum]
          exact hcons
        have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
          intro m
          have hprev := vr.inv.2.1 m
          have hrout1 := routeAllocated_sum adp w1 m0 loc1 flowCont sk dtStream flowAllocs vr.run.intBufs vr.run.pendingTokens m (ch.zeroHops + 1)
          have hrout2 := routeMatchList_sum adp w2 m0 matchCont sk exitRemDt matchEdges matchPairs bufs1 toks1 m
          have hrout3 := routeAllocated_sum adp w3 m0 finalLoc restCont sk exitRemDt restAllocs bufs2 toks2 m
          rw [← hrt1] at hrout1
          rw [← hrm2] at hrout2
          rw [← hrt3] at hrout3
          dsimp only [m0] at hrout1 hrout2 hrout3
          have hzip : matchPairs.map (·.2) = out.mu_matches := by
            dsimp only [matchPairs, out, channelStep, gains]
            let f : Rat → Rat := fun g =>
              g ⊠ (if closing then ((𝟙 ⊟ W_flow) ⊠ sliceQty Q dtActual effBStep ⊟ consumed) ⊞ (Q ⊟ sliceQty Q dtActual effBStep)
                   else (𝟙 ⊟ W_flow) ⊠ sliceQty Q dtActual effBStep ⊟ consumed)
            change (normMatches.zip ((normMatches.map (·.gain)).map f)).map (·.2) = (normMatches.map (·.gain)).map f
            rw [List.map_map]
            exact zip_map_snd normMatches (f ∘ (·.gain))
          rw [hzip] at hrout2
          simp only [physicalHeld, hcs_eq, sumOutBufs_append, sumOutBufs_cons] at hprev
          simp only [r', physicalHeld, sumOutBufs_append, sumOutBufs_cons, ch', ledgerWorldSettle, m0]
          rw [r_rearr4 _ (sumIntBufs bufs3 m) _ (sumTokens toks3 m)]
          by_cases hm : m = ch.measureId
          · subst hm
            simp only [↓reduceIte] at hprev hrout1 hrout2 hrout3 ⊢
            change sumNodesAcc cg vr.run.nodeAcc ch.measureId +
                   (sumOutBufs pre ch.measureId + (out.q_next + sumOutBufs suf ch.measureId)) +
                   (sumIntBufs rt3.2.1 ch.measureId + sumTokens rt3.2.2 ch.measureId) =
                   ((vr.run.ledger ch.measureId).held - Q) + (keptRot + out.q_next)
            rw [← hprev]
            rw [r_rearr4 (sumNodesAcc cg vr.run.nodeAcc _) (sumIntBufs vr.run.intBufs _)
                         (sumOutBufs pre _ + (ch.q + sumOutBufs suf _)) (sumTokens vr.run.pendingTokens _)]
            have h2' : sumIntBufs rm2.2.1 ch.measureId + sumTokens rm2.2.2.1 ch.measureId =
                       sumIntBufs rt1.2.1 ch.measureId + sumTokens rt1.2.2 ch.measureId + (sumList out.mu_matches - matchUnhSum) := by
              have := congrArg (fun z => z - matchUnhSum) hrout2
              rw [r_add_sub_cancel] at this
              exact this.trans (by rw [r_sub_eq_add_neg, Rat.add_assoc, ← r_sub_eq_add_neg])
            have hbuf3 : sumIntBufs rt3.2.1 ch.measureId + sumTokens rt3.2.2 ch.measureId =
                         sumIntBufs vr.run.intBufs ch.measureId + sumTokens vr.run.pendingTokens ch.measureId + keptRot := by
              rw [hrout3]; dsimp only [bufs2, toks2]; rw [h2', hrout1]; dsimp only [keptRot]
              rw [Rat.add_assoc, Rat.add_assoc]
              congr 1; exact (Rat.add_assoc _ _ _).symm
            rw [hbuf3]
            have hpre_comm : ∀ (P x S : Rat), P + (x + S) = x + (P + S) := fun P x S => by
              rw [← Rat.add_assoc P x S, Rat.add_comm P x, Rat.add_assoc x P S]
            rw [hpre_comm (sumOutBufs pre ch.measureId) out.q_next (sumOutBufs suf ch.measureId)]
            rw [hpre_comm (sumOutBufs pre ch.measureId) ch.q (sumOutBufs suf ch.measureId)]
            have hfin : ∀ (N Orest B : Rat),
                N + (out.q_next + Orest) + (B + keptRot) =
                ((N + (Q + Orest) + B) - Q) + (keptRot + out.q_next) := fun N Orest B => by
              have hsubQ : (N + (Q + Orest) + B) - Q = N + Orest + B := by
                have : N + (Q + Orest) + B = (N + Orest + B) + Q := by
                  rw [Rat.add_comm Q Orest, ← Rat.add_assoc N Orest Q,
                      Rat.add_assoc (N + Orest) Q B, Rat.add_comm Q B, ← Rat.add_assoc (N + Orest) B Q]
                rw [this, r_add_sub_cancel]
              rw [hsubQ]
              rw [Rat.add_comm out.q_next Orest, ← Rat.add_assoc N Orest out.q_next,
                  Rat.add_assoc (N + Orest) out.q_next (B + keptRot),
                  Rat.add_comm out.q_next (B + keptRot),
                  Rat.add_assoc B keptRot out.q_next,
                  ← Rat.add_assoc (N + Orest) B (keptRot + out.q_next)]
            exact hfin _ _ _
          · have hne : ch.measureId ≠ m := fun he => hm he.symm
            simp only [hm, hne, ↓reduceIte, Rat.zero_add, Rat.add_zero] at hprev hrout1 hrout2 hrout3 ⊢
            rw [← hprev]
            rw [r_rearr4 (sumNodesAcc cg vr.run.nodeAcc m) (sumIntBufs vr.run.intBufs m)
                         (sumOutBufs pre m + sumOutBufs suf m) (sumTokens vr.run.pendingTokens m)]
            dsimp only [bufs3, toks3, bufs2, toks2, bufs1, toks1]
            rw [hrout3, hrout2, hrout1]
        have hch_mem : ch ∈ vr.run.outChannels := by
          rw [hcs_eq, List.mem_append]; exact Or.inr (List.Mem.head _)
        have hQ0 : (0 : Rat) ≤ Q := vr.inv.2.2.1.2.2.1 ch hch_mem
        have hdt_nn : (0 : Rat) ≤ dt := clampNonneg_nonneg dTau
        have hdtAct0 : (0 : Rat) ≤ dtActual := by
          change (0 : Rat) ≤ (if isZeroSlice then 0 else match ch.effB with
            | .infinite => dt
            | .finite b =>
              if decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (Q < b * dt) then Q / b else dt)
          cases isZeroSlice
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases ch.effB with
            | infinite => exact hdt_nn
            | finite b =>
              by_cases hcnd : (decide (b > 0) && (ch.streamKey.isNone || !ch.fedThisTick) && decide (Q < b * dt)) = true
              · simp only [hcnd]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
                have hbpos := hcnd.1.1
                have hbinv := OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hbpos, Rat.ne_of_lt hbpos⟩
                rw [Rat.div_def]; exact Rat.mul_nonneg hQ0 hbinv.1
              · simp only [hcnd, Bool.false_eq_true, ↓reduceIte]; exact hdt_nn
          · simp only [↓reduceIte]; exact Rat.le_refl
        have hBStep : match effBStep with | .finite b => (0 : Rat) ≤ b | .infinite => True := by
          change match (if isZeroSlice then Bandwidth.finite (0 : Rat) else clampBandwidth ch.effB) with
            | .finite b => (0 : Rat) ≤ b | .infinite => True
          cases isZeroSlice
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact clampBandwidth_nonneg ch.effB
          · simp only [↓reduceIte]; exact Rat.le_refl
        have hWf : (0 : Rat) ≤ W_flow ∧ W_flow ≤ 1 :=
          r_fclamp_bounds (show (0 : Rat) ≤ 1 by decide +kernel)
        have hdq0 : (0 : Rat) ≤ dq := by
          dsimp only [dq]
          cases hB : effBStep with
          | infinite => exact hQ0
          | finite b =>
            rw [hB] at hBStep
            exact le_fmin (α := Rat) hQ0 (Rat.mul_nonneg hBStep hdtAct0)
        have hbud0 : (0 : Rat) ≤ budget := Rat.mul_nonneg (r_sub_nonneg hWf.2) hdq0
        have hcons_b := r_fclamp_bounds (x := stepRep.amount) hbud0
        have hnm := normalizeMatches_bounds stepRep.matchList
        have ht1 := theorem1_nonneg Q dtActual W_flow consumed gains effBStep closing
          hQ0 hdtAct0 (by cases hB : effBStep with | infinite => trivial | finite b => rw [hB] at hBStep; exact hBStep)
          hWf.1 hWf.2 hcons_b.1 hcons_b.2 hnm.1 hnm.2
        have hfl_nn := allocateFlow_nonneg flowEdges ht1.1
        have hrt1_nn := routeAllocated_nonneg adp w1 m0 loc1 flowCont sk dtStream flowAllocs hfl_nn
          vr.run.intBufs vr.inv.2.2.1.2.1 vr.run.pendingTokens vr.inv.2.2.1.2.2.2.1 (ch.zeroHops + 1)
        rw [← hrt1] at hrt1_nn
        have hmp_nn : ∀ p ∈ matchPairs, (0 : Rat) ≤ p.2 :=
          fun p hp => ht1.2.2.2.2.2.1 p.2 (zip_snd_mem _ _ hp)
        have hrm2_nn := routeMatchList_nonneg adp w2 m0 matchCont sk exitRemDt matchEdges matchPairs hmp_nn
          bufs1 hrt1_nn.1 toks1 hrt1_nn.2
        rw [← hrm2] at hrm2_nn
        have hrest_nn := allocateEdges_nonneg restEdges ht1.2.2.2.2.2.2.1
        have hrt3_nn := routeAllocated_nonneg adp w3 m0 finalLoc restCont sk exitRemDt restAllocs hrest_nn.1
          bufs2 hrm2_nn.1 toks2 hrm2_nn.2.1
        rw [← hrt3] at hrt3_nn
        have hO' : ∀ c ∈ r'.outChannels, (0 : Rat) ≤ c.q := by
          intro c hc
          rw [List.mem_append, List.mem_cons] at hc
          cases hc with
          | inl hpre =>
            exact vr.inv.2.2.1.2.2.1 c (by rw [hcs_eq, List.mem_append]; exact Or.inl hpre)
          | inr hcs2 =>
            cases hcs2 with
            | inl hch' => rw [hch']; exact ht1.2.2.2.2.2.2.2
            | inr hsuf =>
              exact vr.inv.2.2.1.2.2.1 c (by rw [hcs_eq, List.mem_append]; exact Or.inr (List.Mem.tail _ hsuf))
        have hunh0 : (0 : Rat) ≤ unh := r_add_nonneg hrm2_nn.2.2 hrest_nn.2
        refine ⟨ledgerWorldSettle_balanced vr.run.ledger vr.inv.1 m0 Q consumed kept unh hQ_eq, hHeldEq, ?_, ?_⟩
        · refine ⟨vr.inv.2.2.1.1, hrt3_nn.1, hO', hrt3_nn.2, ?_⟩
          exact ledgerWorldSettle_nonneg cg r' vr.run.ledger vr.inv.2.2.1.2.2.2.2 m0 hcons_b.1 hunh0 rfl hHeldEq
            (physicalHeld_nonneg cg r' vr.inv.2.2.1.1 hrt3_nn.1 hO' hrt3_nn.2)
        · intro hnc c hc hcl
          rw [List.mem_append, List.mem_cons] at hc
          cases hc with
          | inl hpre =>
            exact vr.inv.2.2.2 hnc c (by rw [hcs_eq, List.mem_append]; exact Or.inl hpre) hcl
          | inr hcs2 =>
            cases hcs2 with
            | inl hch' =>
              rw [hch'] at hcl ⊢
              change (if closing then (0 : Rat) else Q - dq) = 0
              have hcl_eq : closing = true := hcl
              simp [hcl_eq]
            | inr hsuf =>
              exact vr.inv.2.2.2 hnc c (by rw [hcs_eq, List.mem_append]; exact Or.inr (List.Mem.tail _ hsuf)) hcl

def vrSettleOutChAt {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (targetChId : Nat) (dTau : Rat) (forceCloseIfEmpty : Bool)
    (isWakeAtZero : Bool := false) (closeRemDt : Rat := dTau)
    (closedOnOpen : Bool := false) : VerifiedRun cg W Locus :=
  match hsp : splitActiveOutCh targetChId vr.run.outChannels with
  | none => vr
  | some (pre, ch, suf) =>
    let wr := vrSettleOutChWorldRun adp vr pre ch suf dTau forceCloseIfEmpty isWakeAtZero closeRemDt closedOnOpen
    { world := wr.1
    , run := wr.2
    , inv := vrSettleOutChWorldRun_inv adp vr targetChId pre ch suf hsp dTau forceCloseIfEmpty isWakeAtZero closeRemDt closedOnOpen }

/-! ## High-Level Core Runtime API (`createRunCore`, `wakeChannelCore`, `stepRunCore`, `cancelRunCore`) -/

private theorem sumIntBufs_map_const_q {nM nCV : Nat} {Locus : Type}
    (f : IntBuf nM nCV Locus → IntBuf nM nCV Locus)
    (hf : ∀ b, (f b).measureId = b.measureId ∧ (f b).q = b.q)
    (bs : List (IntBuf nM nCV Locus)) (m : Fin nM) :
    sumIntBufs (bs.map f) m = sumIntBufs bs m := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, sumIntBufs_cons, (hf b).1, (hf b).2, ih]

private theorem sumOutBufs_map_const_q {nM nC nCV : Nat} {Locus : Type}
    (f : OutChState nM nC nCV Locus → OutChState nM nC nCV Locus)
    (hf : ∀ c, (f c).measureId = c.measureId ∧ (f c).q = c.q)
    (cs : List (OutChState nM nC nCV Locus)) (m : Fin nM) :
    sumOutBufs (cs.map f) m = sumOutBufs cs m := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, sumOutBufs_cons, (hf c).1, (hf c).2, ih]

def isOpenWakeTarget {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) (cid : Nat) : Bool :=
  (r.inChannels.any (fun c => decide (c.channelId = cid) && !c.closed)) ||
  (r.outChannels.any (fun c => decide (c.channelId = cid) && !c.closed))

/-- Payload-free 1-bit wakeup signal (`ogmrRunWakeChannel`): passes ZERO state mutations outside Core!
    Marks an open `InCh` or `OutCh` so Stage 0 of the next `stepRunCore` invokes `stepChannel(dTau = 0, budget = 0)`
    strictly inside Core's callback BEFORE any `dt > 0` slicing or `FLOW`! -/
def wakeChannelCore {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (cid : Nat) : VerifiedRun cg W Locus :=
  if vr.run.status ≠ .active then vr
  else
    let r' : RunState nM nC nCV Locus :=
      { vr.run with
          inChannels := vr.run.inChannels.map (fun c =>
            if c.channelId = cid ∧ !c.closed then { c with woken := true } else c)
        , outChannels := vr.run.outChannels.map (fun c =>
            if c.channelId = cid ∧ !c.closed then { c with woken := true } else c) }
    { world := vr.world
    , run := r'
    , inv := by
        have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
          intro m
          dsimp only [r', physicalHeld]
          rw [sumOutBufs_map_const_q _ (fun c => by split <;> exact ⟨rfl, rfl⟩)]
          exact vr.inv.2.1 m
        have hO' : ∀ c ∈ r'.outChannels, (0 : Rat) ≤ c.q := by
          intro c hc; rw [List.mem_map] at hc
          rcases hc with ⟨c0, hc0, rfl⟩
          split <;> exact vr.inv.2.2.1.2.2.1 c0 hc0
        refine ⟨vr.inv.1, hHeldEq, ?_, ?_⟩
        · exact ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, hO', vr.inv.2.2.1.2.2.2.1, vr.inv.2.2.1.2.2.2.2⟩
        · intro hnc c hc hcl
          rw [List.mem_map] at hc
          rcases hc with ⟨c0, hc0, rfl⟩
          by_cases hcnd : c0.channelId = cid ∧ (!c0.closed) = true
          · simp only [hcnd] at hcl ⊢
            exact vr.inv.2.2.2 hnc c0 hc0 hcl
          · simp only [hcnd, ↓reduceIte] at hcl ⊢
            exact vr.inv.2.2.2 hnc c0 hc0 hcl }

/-- Status-checked `ogmrRunWakeChannel` C11 API mirror (SPEC-3 aligned):
    - `cid = 0` → `.error .invalidArgument` (`OGMR_STATUS_INVALID_ARGUMENT`)
    - `status ≠ .active` (`.finished` or `.cancelled`) → `.error .invalidState` (`OGMR_STATUS_INVALID_STATE`)
    - unknown / not-yet-opened / closed / terminal `OUT(NONE)` `cid` → `.error .notFound` (`OGMR_STATUS_NOT_FOUND`)
    - valid open `IN` or `OUT(concept)` `cid` on `.active` Run → `.ok (wakeChannelCore vr cid)` -/
def wakeChannelChecked {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (cid : Nat) :
    Except ApiStatus (VerifiedRun cg W Locus) :=
  if cid = 0 then
    .error .invalidArgument
  else if vr.run.status ≠ .active then
    .error .invalidState
  else if !isOpenWakeTarget vr.run cid then
    .error .notFound
  else
    .ok (wakeChannelCore vr cid)

/-- Zero-callback `createRunCore` (C11 Contract): fires ZERO Adapter callbacks during creation;
    entry `IN` channels are opened deterministically at the start of the first `stepRunCore` call! -/
def createRunCore {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (w0 : W) (initLocus : Locus) (sourceTag : Nat := 0) :
    VerifiedRun cg W Locus :=
  let r0 : RunState nM nC nCV Locus :=
    { status := .active
    , inEntriesOpened := false
    , initLocus := initLocus
    , sourceTag := sourceTag
    , nextChannelId := 1
    , nodeAcc := fun _ => 0
    , nodeLocus := fun _ => none
    , nodeDecayedDt := fun _ => 0
    , intBufs := []
    , inChannels := []
    , outChannels := []
    , unhandledChs := []
    , pendingTokens := []
    , ledger := fun _ => zeroLedger }
  { world := w0
  , run := r0
  , inv := by
      have hHeldEq : ∀ m : Fin nM, physicalHeld cg r0 m = (r0.ledger m).held := by
        intro m
        simp only [r0, physicalHeld, sumIntBufs, sumOutBufs, sumTokens, zeroLedger]
        have hnodes : sumNodesAcc cg (fun _ => 0) m = 0 := by
          unfold sumNodesAcc
          have hzero : ∀ (l : List (Fin nCV)),
              l.foldl (fun acc v => if (cg.nodes v).measure = m then acc + (0 : Rat) else acc) 0 = 0 := by
            intro l
            induction l with
            | nil => rfl
            | cons v vs ih =>
              simp only [List.foldl_cons]
              split
              · rw [Rat.add_zero]; exact ih
              · exact ih
          exact hzero (List.finRange nCV)
        rw [hnodes]
        change (0 : Rat) + 0 + 0 + 0 = 0
        decide +kernel
      refine ⟨fun _ => zeroLedger_balanced, hHeldEq, ?_, ?_⟩
      · dsimp only [RunNonneg, r0]
        refine ⟨fun _ => Rat.le_refl, ?_, ?_, ?_, ?_⟩
        · intro _ h; cases h
        · intro _ h; cases h
        · intro _ h; cases h
        · intro _; exact ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
      · intro _ _ h; cases h }

/-- Open all auto-`IN` entries once on the very first `stepRunCore` call (deferred from `createRunCore`). -/
def vrEnsureInEntriesOpened {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  if vr.run.inEntriesOpened then vr
  else
    let initLoc := vr.run.initLocus
    let srcTag := vr.run.sourceTag
    let (wFinal, inChs, nextId) :=
      cg.inEntries.foldl (fun (acc : W × List (InChState nM nCV Locus) × Nat) p =>
        let cid := acc.2.2
        let openInfo : ChannelOpenInfo nM nC Locus :=
          { channelId := cid, direction := .inp, instanceId := p.instanceId, nodeId := p.originNodeId
          , measureId := p.measure, conceptId := none, params := []
          , topologyBandwidth := p.topoB, locus := initLoc, sourceTag := srcTag }
        let (w1raw, rep) := adp.openChannel acc.1 openInfo
        let w1 :=
          match rep.effectiveB with
          | .finite b =>
            if b < 0 then adp.onDiagnostic w1raw { code := .bandwidthClamped, channelId := cid }
            else w1raw
          | .infinite => w1raw
        let effB := clampBandwidth rep.effectiveB
        let loc1 := rep.newLocus.getD initLoc
        let closed0 := rep.shouldClose
        let w2 :=
          if closed0 then
            adp.closeChannel w1
              { channelId := cid, direction := .inp, measureId := p.measure
              , conceptId := none, reason := .byWorld, params := [], locus := loc1, sourceTag := srcTag }
          else w1
        let ch : InChState nM nCV Locus :=
          { channelId := cid, targetNode := p.targetNode, measureId := p.measure
          , effB := effB, locus := loc1, closed := closed0 }
        (w2, acc.2.1 ++ [ch], cid + 1)) (vr.world, [], vr.run.nextChannelId)
    { world := wFinal
    , run := { vr.run with inEntriesOpened := true, nextChannelId := nextId, inChannels := inChs }
    , inv := vr.inv }

/-- Stage 0a: Process woken `IN` channels strictly at `dTau = 0, budget = 0, supplied = 0`
    (1:1 aligned with C11 `ogmrRunWakeChannel` contract: control-only pre-step `SetLocus / Close`,
    eliminating `IN(B = ∞)` double-stepping and double-decay!). -/
def vrWakeInChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    VerifiedRun cg W Locus :=
  let wokenIds := vr.run.inChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)
  wokenIds.foldl (fun cur cid =>
    match cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
    | none => cur
    | some ch =>
      let (w1raw, rep) := adp.stepChannel cur.world
        { channelId := ch.channelId, direction := .inp, measureId := ch.measureId
        , conceptId := none, params := [], dTau := 0, budget := .finite 0
        , locus := ch.locus, sourceTag := cur.run.sourceTag }
      let w1 :=
        if rep.amount ≠ 0 then adp.onDiagnostic w1raw { code := .suppliedClamped, channelId := ch.channelId }
        else w1raw
      let loc1 := rep.newLocus.getD ch.locus
      let isClosing := rep.shouldClose
      let w2 :=
        if isClosing then
          adp.closeChannel w1
            { channelId := ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, reason := .byWorld, params := [], locus := loc1
            , sourceTag := cur.run.sourceTag }
        else w1
      { world := w2
      , run := { cur.run with inChannels := cur.run.inChannels.map (fun c =>
          if c.channelId = cid then
            { c with locus := loc1, closed := isClosing, woken := false }
          else c) }
      , inv := cur.inv }) vr

/-- Stage 1: Step all active `IN` channels strictly obeying `0 ≤ supplied ≤ effB * dt` (zero `B = 0` cheat!)
    and preserving 2A-1 continuous identity (`StreamKey.inCh cid`)! -/
def vrStepInChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dTau : Rat) :
    VerifiedRun cg W Locus :=
  let dt := clampNonneg dTau
  let chIds := vr.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none)
  chIds.foldl (fun cur cid =>
    match cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
    | none => cur
    | some ch =>
      let (w1, supplied, loc1, isClosing) :=
        match ch.effB with
        | .infinite =>
          let (wRaw, rep) := adp.stepChannel cur.world
            { channelId := ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, params := [], dTau := dt, budget := .infinite
            , locus := ch.locus, sourceTag := cur.run.sourceTag }
          let w' :=
            if rep.amount < 0 then adp.onDiagnostic wRaw { code := .suppliedClamped, channelId := ch.channelId }
            else wRaw
          (w', clampNonneg rep.amount, rep.newLocus.getD ch.locus, rep.shouldClose)
        | .finite b =>
          let cap := b * dt
          if cap > 0 then
            let (wRaw, rep) := adp.stepChannel cur.world
              { channelId := ch.channelId, direction := .inp, measureId := ch.measureId
              , conceptId := none, params := [], dTau := dt, budget := .finite cap
              , locus := ch.locus, sourceTag := cur.run.sourceTag }
            let w' :=
              if rep.amount < 0 ∨ rep.amount > cap then
                adp.onDiagnostic wRaw { code := .suppliedClamped, channelId := ch.channelId }
              else wRaw
            (w', fclamp rep.amount 0 cap, rep.newLocus.getD ch.locus, rep.shouldClose)
          else (cur.world, 0, ch.locus, false)
      let w2 :=
        if isClosing then
          adp.closeChannel w1
            { channelId := ch.channelId, direction := .inp, measureId := ch.measureId
            , conceptId := none, reason := .byWorld, params := [], locus := loc1
            , sourceTag := cur.run.sourceTag }
        else w1
      let cur2 : VerifiedRun cg W Locus :=
        { world := w2
        , run := { cur.run with inChannels := cur.run.inChannels.map (fun c =>
            if c.channelId = cid then
              { c with locus := loc1, closed := isClosing, woken := false }
            else c) }
        , inv := cur.inv }
      let isCont : Bool := match ch.effB with
        | .finite b => decide (b > 0)
        | .infinite => !isClosing
      if hsup : supplied > 0 then
        vrInflow cur2 ch.targetNode ch.measureId supplied loc1 isCont (.inCh ch.channelId) dt (Rat.le_of_lt hsup)
      else cur2) vr

/-- Decay sub-threshold `.lif` nodes with `γ > 0`:
    - When `useRemaining = false` (`StepMode.fixed`), decays every sub-threshold `.lif` over `dTau`;
    - When `useRemaining = true` (post-Stage-2 `StepMode.exactSubstep`), decays each sub-threshold `.lif`
      over its exact un-decayed remainder `clampNonneg (dTau - cur.run.nodeDecayedDt v)`!
    - Never decays deferred ready `.lif` nodes (`curA ≥ theta`),
    - Only flushes sub-`quantumEpsilon` dust when `!upstreamLive` (so 60-FPS active trickle inflows are never wiped!). -/
private theorem runInv_with_nodeDecayedDt {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {Locus : Type}
    (r : RunState nM nC nCV Locus) (h : RunInv cg r) (nd : Fin nCV → Rat) :
    RunInv cg { r with nodeDecayedDt := nd } := h

def vrSetNodeDecayedDt {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (nd : Fin nCV → Rat) : VerifiedRun cg W Locus :=
  { world := vr.world
  , run := { vr.run with nodeDecayedDt := nd }
  , inv := runInv_with_nodeDecayedDt vr.run vr.inv nd }

def vrDecayAllNodes {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (dTau : Rat) (useRemaining : Bool := false) : VerifiedRun cg W Locus :=
  if dTau ≤ 0 then vr
  else
    let qEps := clampNonneg cfg.quantumEpsilon
    let upstreamLive : Bool :=
      (vr.run.inChannels.any (fun c => !c.closed)) ||
      (vr.run.intBufs.any (fun b => decide (b.q > 0))) ||
      (!vr.run.pendingTokens.isEmpty) ||
      (vr.run.outChannels.any (fun c => !c.closed && decide (c.q > 0)))
    (List.finRange nCV).foldl (fun cur v =>
      let effDt : Rat := if useRemaining then clampNonneg (dTau - cur.run.nodeDecayedDt v) else dTau
      if effDt ≤ 0 then cur
      else
        match cg.nodes v with
        | .lif _ theta gamma =>
          let curA := cur.run.nodeAcc v
          if gamma > 0 ∧ curA > 0 ∧ curA < theta then
            let (alpha, _) := cfg.decayModel.eval gamma effDt
            let a' := fclamp alpha 0 1
            let rawDelta := (1 - a') * curA
            let rem := curA - rawDelta
            let delta := if !upstreamLive ∧ qEps > 0 ∧ rem < qEps then curA else rawDelta
            let cur1 := vrLeakNode adp cur v delta effDt true
            vrSetNodeDecayedDt cur1 (fun u => if u = v then dTau else cur1.run.nodeDecayedDt u)
          else cur
        | _ => cur) vr

/-- Decay a single `.lif` node `v` over sub-interval `tau` (capped by remaining tick decay budget
    `tickDt - nodeDecayedDt v` so parallel continuous streams never double-decay `A(0)`!). -/
def vrDecaySingleLifNode {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (v : Fin nCV) (theta gamma tau tickDt : Rat) : VerifiedRun cg W Locus :=
  let stepTau := fmin (clampNonneg tau) (clampNonneg (tickDt - vr.run.nodeDecayedDt v))
  if stepTau ≤ 0 then vr
  else
    let vrMarked := vrSetNodeDecayedDt vr
      (fun u => if u = v then vr.run.nodeDecayedDt u + stepTau else vr.run.nodeDecayedDt u)
    let curA := vrMarked.run.nodeAcc v
    if gamma > 0 ∧ curA > 0 ∧ curA < theta then
      let (alpha, _) := cfg.decayModel.eval gamma stepTau
      let a' := fclamp alpha 0 1
      let rawDelta := (1 - a') * curA
      vrLeakNode adp vrMarked v rawDelta stepTau true
    else vrMarked

/-- Split head token `t` into sub-interval token `t₁` (`amt₁ ∈ [0, t.amount]`, `remDt := tau₀`)
    followed immediately by `t₂` (`t.amount - amt₁`, `remDt := remDt₂`) when `t.amount - amt₁ > 0`! -/
def vrSplitHeadToken {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (amt1Raw tau0 remDt2 : Rat)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts) : VerifiedRun cg W Locus :=
  match h : vr.run.pendingTokens with
  | [] => False.elim (by rcases htok with ⟨t, ts, heq⟩; rw [h] at heq; cases heq)
  | t :: ts =>
    have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
    have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
      fun x hx => vr.inv.2.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
    let amt1 := fclamp amt1Raw 0 t.amount
    let amt2 := t.amount - amt1
    let t1 : Token nM nCV Locus := { t with amount := amt1, remDt := tau0 }
    let t2 : Token nM nCV Locus := { t with amount := amt2, remDt := remDt2 }
    let toks' : List (Token nM nCV Locus) :=
      if amt2 = 0 then t1 :: ts else t1 :: t2 :: ts
    let r' : RunState nM nC nCV Locus := { vr.run with pendingTokens := toks' }
    { world := vr.world
    , run := r'
    , inv := by
        have hb1 := r_fclamp_bounds (x := amt1Raw) ht0
        have ha2 : (0 : Rat) ≤ amt2 := r_sub_nonneg hb1.2
        have hadd12 : amt1 + amt2 = t.amount := by
          dsimp only [amt2]; rw [Rat.add_comm amt1, r_sub_add_cancel]
        have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
          intro m
          have hprev := vr.inv.2.1 m
          simp only [physicalHeld, h, sumTokens_cons] at hprev
          simp only [r', physicalHeld]
          rw [← hprev]
          congr 1
          dsimp only [toks']
          by_cases hz2 : amt2 = 0
          · have heq1 : amt1 = t.amount := by rw [← hadd12, hz2, Rat.add_zero]
            simp [hz2, sumTokens_cons, t1, heq1]
          · simp only [hz2, ↓reduceIte, sumTokens_cons, t1, t2]
            by_cases hm : t.measureId = m
            · simp only [hm, ↓reduceIte]; rw [← Rat.add_assoc amt1 amt2, hadd12]
            · simp [hm, Rat.zero_add]
        have hT' : ∀ x ∈ r'.pendingTokens, (0 : Rat) ≤ x.amount := by
          intro x hx; dsimp only [r', toks'] at hx
          by_cases hz2 : amt2 = 0
          · simp only [hz2, ↓reduceIte] at hx
            cases hx with | head => exact hb1.1 | tail _ hm => exact hts0 x hm
          · simp only [hz2, ↓reduceIte] at hx
            cases hx with
            | head => exact hb1.1
            | tail _ h2 =>
              cases h2 with | head => exact ha2 | tail _ hm => exact hts0 x hm
        refine ⟨vr.inv.1, hHeldEq, ?_, vr.inv.2.2.2⟩
        exact ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, vr.inv.2.2.1.2.2.1, hT', vr.inv.2.2.1.2.2.2.2⟩ }

/-- 32-step exact rational bisection for `StepMode.exactSubstep` `.lif` threshold crossing `τ₀ ∈ [0, dTau]`. -/
def bisectLifCrossing (decay : DecayModel) (availDecay : Rat)
    (theta gamma a0 amt dTau : Rat) : Rat :=
  if dTau ≤ 0 ∨ amt ≤ 0 then dTau
  else if gamma ≤ 0 then
    fclamp (((theta - a0) * dTau) / amt) 0 dTau
  else
    let evalAt (tau : Rat) : Rat :=
      let dTauEff := fmin (clampNonneg tau) (clampNonneg availDecay)
      let aFactor := if dTauEff > 0 then fclamp (decay.eval gamma dTauEff).1 0 1 else 1
      let bFactor := fclamp (decay.eval gamma tau).2 0 1
      aFactor * a0 + bFactor * (amt * (tau / dTau))
    let rec go : Nat → Rat → Rat → Rat
      | 0, _, hi => hi
      | k + 1, lo, hi =>
        let mid := (lo + hi) / 2
        if evalAt mid ≥ theta then go k lo mid else go k mid hi
    fclamp (go 32 0 dTau) 0 dTau

/-- Shared-fuel LIF fire loop (prevents `O(fuel²)` quadratic blowup!). -/
def vrFireWhileReady {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (v : Fin nCV) (theta remDt : Rat) :
    VerifiedRun cg W Locus → Nat → VerifiedRun cg W Locus × Nat
  | cur, 0 => (cur, 0)
  | cur, fuel' + 1 =>
    if h : theta > 0 ∧ cur.run.nodeAcc v ≥ theta then
      let fireLoc := (cur.run.nodeLocus v).getD cur.run.initLocus
      let cur1 := vrFireFromNode adp cur v theta remDt fireLoc (coreOutEdges cg v) ⟨Rat.le_of_lt h.1, h.2⟩
      vrFireWhileReady adp v theta remDt cur1 fuel'
    else (cur, fuel' + 1)

/-- Pure CoreIR Cascade: resolves `B = ∞` internal hops, conversions, `.lif` thresholds (both `fixed` & `exactSubstep`!),
    and deposits `.worldOut` tokens into `OutCh` buffers (with `zeroHops ≥ nCV` cycle dust flush on BOTH `.router` & `.worldOut`!).
    All `OutCh` and `IntBuf` slicing is unified strictly in the Stage-2 Causal Wave Loop (`vrRunStage2Wave`)! -/
def vrResolveCascade {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel : Nat) :
    VerifiedRun cg W Locus × Nat :=
  match fuel with
  | 0 => (vr, 0)
  | fuel' + 1 =>
    match h : vr.run.pendingTokens with
    | [] =>
      match (List.finRange nCV).find? (fun v =>
        match cg.nodes v with
        | .lif _ theta _ => decide (theta > 0 ∧ vr.run.nodeAcc v ≥ theta)
        | _ => false) with
      | none => (vr, fuel' + 1)
      | some v =>
        match cg.nodes v with
        | .lif _ theta _ =>
          if hfire : theta > 0 ∧ vr.run.nodeAcc v ≥ theta then
            let fireLoc := (vr.run.nodeLocus v).getD vr.run.initLocus
            let vr1 := vrFireFromNode adp vr v theta tickDt fireLoc (coreOutEdges cg v)
              ⟨Rat.le_of_lt hfire.1, hfire.2⟩
            vrResolveCascade clex adp cfg vr1 tickDt fuel'
          else (vr, fuel' + 1)
        | _ => (vr, fuel' + 1)
    | t :: ts =>
      let v := t.targetNode
      let nd := cg.nodes v
      if hne : t.measureId ≠ nd.measure then
        match clex.routes t.measureId nd.measure with
        | some route =>
          let vr1 := vrConvertHeadAlong adp vr route.edges t.remDt
          vrResolveCascade clex adp cfg vr1 tickDt fuel'
        | none =>
          let eu := emitUnhandled adp vr.world vr.run.nextChannelId vr.run.unhandledChs t.measureId t.remDt t.amount t.locus none vr.run.sourceTag
          let r1 : RunState nM nC nCV Locus :=
            { vr.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, pendingTokens := ts
                        , ledger := ledgerUnhandled vr.run.ledger t.measureId t.amount }
          let vr1 : VerifiedRun cg W Locus :=
            { world := eu.1
            , run := r1
            , inv := by
                have hHeldEq : ∀ m : Fin nM, physicalHeld cg r1 m = (r1.ledger m).held := by
                  intro m
                  have hprev := vr.inv.2.1 m
                  simp only [physicalHeld, h, sumTokens_cons] at hprev
                  simp only [r1, physicalHeld, ledgerUnhandled]
                  by_cases hm : m = t.measureId
                  · subst hm; simp only [↓reduceIte] at hprev ⊢
                    change sumNodesAcc cg vr.run.nodeAcc t.measureId + sumIntBufs vr.run.intBufs t.measureId +
                           sumOutBufs vr.run.outChannels t.measureId + sumTokens ts t.measureId =
                           (vr.run.ledger t.measureId).held - t.amount
                    rw [← hprev, Rat.add_comm t.amount (sumTokens ts t.measureId), ← Rat.add_assoc, r_add_sub_cancel]
                  · have hne' : t.measureId ≠ m := fun he => hm he.symm
                    simp only [hm, hne', ↓reduceIte, Rat.zero_add] at hprev ⊢; exact hprev
                have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
                have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
                  fun x hx => vr.inv.2.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
                refine ⟨ledgerUnhandled_balanced vr.run.ledger vr.inv.1 t.measureId t.amount, hHeldEq, ?_, vr.inv.2.2.2⟩
                refine ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, vr.inv.2.2.1.2.2.1, hts0, ?_⟩
                exact ledgerUnhandled_nonneg cg r1 vr.run.ledger vr.inv.2.2.1.2.2.2.2 t.measureId ht0 rfl hHeldEq
                  (physicalHeld_nonneg cg r1 vr.inv.2.2.1.1 vr.inv.2.2.1.2.1 vr.inv.2.2.1.2.2.1 hts0) }
          vrResolveCascade clex adp cfg vr1 tickDt fuel'
      else
        have hmeq : t.measureId = (cg.nodes v).measure := Classical.byContradiction hne
        let qEps := clampNonneg cfg.quantumEpsilon
        match cg.nodes v with
        | .router _ =>
          let vr1 := vrRouteHeadInternal adp vr t.remDt qEps ⟨t, ts, h⟩
          vrResolveCascade clex adp cfg vr1 tickDt fuel'
        | .lif _ theta gamma =>
          match cfg.stepMode with
          | .fixed =>
            let vr1 := vrAccumulateHeadToNode adp cfg.decayModel vr gamma ⟨t, ts, h, hmeq⟩
            let fireRes := vrFireWhileReady adp v theta t.remDt vr1 fuel'
            vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
          | .exactSubstep =>
            let a0 := vr.run.nodeAcc v
            let availDecay := clampNonneg (tickDt - vr.run.nodeDecayedDt v)
            let effFullDecay := fmin (clampNonneg t.remDt) availDecay
            if t.isContinuous && decide (theta > 0) && decide (a0 < theta) && decide (t.remDt > 0) && decide (t.amount > 0) then
              let aFull := if decide (effFullDecay > 0) && decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma effFullDecay).1 0 1 else 1
              let bFull := if decide (gamma > 0) then fclamp (cfg.decayModel.eval gamma t.remDt).2 0 1 else 1
              let aEnd := aFull * a0 + bFull * t.amount
              if aEnd ≥ theta then
                let tau0 := bisectLifCrossing cfg.decayModel availDecay theta gamma a0 t.amount t.remDt
                let remAfter := clampNonneg (t.remDt - tau0)
                let amt1 := t.amount * (tau0 / t.remDt)
                let vrSp := vrSplitHeadToken vr amt1 tau0 remAfter ⟨t, ts, h⟩
                let vrDec := vrDecaySingleLifNode adp cfg vrSp v theta gamma tau0 tickDt
                match hsp2 : vrDec.run.pendingTokens with
                | [] => vrResolveCascade clex adp cfg vrDec tickDt fuel'
                | t1 :: ts1 =>
                  if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                    let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hsp2, hm1⟩
                    let fireRes := vrFireWhileReady adp v theta remAfter vrAcc fuel'
                    vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
                  else
                    vrResolveCascade clex adp cfg vrDec tickDt fuel'
              else
                let vrDec := vrDecaySingleLifNode adp cfg vr v theta gamma t.remDt tickDt
                match hdec : vrDec.run.pendingTokens with
                | [] => vrResolveCascade clex adp cfg vrDec tickDt fuel'
                | t1 :: ts1 =>
                  if hm1 : t1.measureId = (cg.nodes t1.targetNode).measure then
                    let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨t1, ts1, hdec, hm1⟩
                    let fireRes := vrFireWhileReady adp v theta t.remDt vrAcc fuel'
                    vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
                  else
                    vrResolveCascade clex adp cfg vrDec tickDt fuel'
            else
              let vr1 := vrAccumulateHeadToNode adp cfg.decayModel vr gamma ⟨t, ts, h, hmeq⟩
              let fireRes := vrFireWhileReady adp v theta t.remDt vr1 fuel'
              vrResolveCascade clex adp cfg fireRes.1 tickDt (min fireRes.2 fuel')
        | .worldOut _ conceptId params topoB instId origNodeId =>
          if decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps) then
            let pKey := if t.isContinuous then some (.routerSpill v.val t.streamKey) else none
            let eu := emitUnhandled adp vr.world vr.run.nextChannelId vr.run.unhandledChs t.measureId t.remDt t.amount t.locus pKey vr.run.sourceTag
            let r1 : RunState nM nC nCV Locus :=
              { vr.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2, pendingTokens := ts
                          , ledger := ledgerUnhandled vr.run.ledger t.measureId t.amount }
            let vr1 : VerifiedRun cg W Locus :=
              { world := eu.1
              , run := r1
              , inv := by
                  have hHeldEq : ∀ m : Fin nM, physicalHeld cg r1 m = (r1.ledger m).held := by
                    intro m
                    have hprev := vr.inv.2.1 m
                    simp only [physicalHeld, h, sumTokens_cons] at hprev
                    simp only [r1, physicalHeld, ledgerUnhandled]
                    by_cases hm : m = t.measureId
                    · subst hm; simp only [↓reduceIte] at hprev ⊢
                      change sumNodesAcc cg vr.run.nodeAcc t.measureId + sumIntBufs vr.run.intBufs t.measureId +
                             sumOutBufs vr.run.outChannels t.measureId + sumTokens ts t.measureId =
                             (vr.run.ledger t.measureId).held - t.amount
                      rw [← hprev, Rat.add_comm t.amount (sumTokens ts t.measureId), ← Rat.add_assoc, r_add_sub_cancel]
                    · have hne' : t.measureId ≠ m := fun he => hm he.symm
                      simp only [hm, hne', ↓reduceIte, Rat.zero_add] at hprev ⊢; exact hprev
                  have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
                  have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
                    fun x hx => vr.inv.2.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
                  refine ⟨ledgerUnhandled_balanced vr.run.ledger vr.inv.1 t.measureId t.amount, hHeldEq, ?_, vr.inv.2.2.2⟩
                  refine ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, vr.inv.2.2.1.2.2.1, hts0, ?_⟩
                  exact ledgerUnhandled_nonneg cg r1 vr.run.ledger vr.inv.2.2.1.2.2.2.2 t.measureId ht0 rfl hHeldEq
                    (physicalHeld_nonneg cg r1 vr.inv.2.2.1.1 vr.inv.2.2.1.2.1 vr.inv.2.2.1.2.2.1 hts0) }
            vrResolveCascade clex adp cfg vr1 tickDt fuel'
          else
            let (vr1, _, _) := vrFeedHeadToOutCh adp vr ⟨t, ts, h⟩ conceptId params topoB instId origNodeId tickDt
            vrResolveCascade clex adp cfg vr1 tickDt fuel'
termination_by fuel
decreasing_by all_goals omega

/-- Unified Stage-2 Causal Wave Loop:
    1. Slices each `IntBuf` (`edgeId ∉ steppedEdges ∧ q > 0 ∧ availDt > 0`) at most ONCE/tick and cascades refills;
    2. Settles each `closedOnOpen` or `B_eff = ∞` `OutCh` (`!steppedThisTick`) at most ONCE/tick (restoring Theorem 1C on diamonds!);
    3. Settles each finite-`B` `OutCh` (`!steppedThisTick ∧ q > 0 ∧ availDt > 0 ∧ effB ≠ .finite 0`) at most ONCE/tick and cascades outputs! -/
def vrRunStage2Wave {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat)
    (steppedEdges : List Nat) (fuel : Nat) :
    Nat → VerifiedRun cg W Locus × Nat × List Nat
  | 0 => (vr, fuel, steppedEdges)
  | waveFuel + 1 =>
    if fuel = 0 then (vr, 0, steppedEdges)
    else
      match vr.run.intBufs.find? (fun b =>
        !(steppedEdges.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0)) with
      | some ib =>
        let vr1 := vrStepOneIntBuf vr ib.edgeId
        let (vr2, fuel') := vrResolveCascade clex adp cfg vr1 tickDt fuel
        vrRunStage2Wave clex adp cfg vr2 tickDt (ib.edgeId :: steppedEdges) fuel' waveFuel
      | none =>
        match vr.run.outChannels.find? (fun c =>
          !c.closed && !c.steppedThisTick &&
          (c.closedOnOpen || (decide (c.q > 0) && decide (c.effB = .infinite)))) with
        | some ch =>
          let vr1 :=
            if ch.closedOnOpen then
              vrSettleOutChAt adp vr ch.channelId 0 false false ch.availDt true
            else
              vrSettleOutChAt adp vr ch.channelId ch.availDt false
          let (vr2, fuel') := vrResolveCascade clex adp cfg vr1 tickDt (fuel - 1)
          vrRunStage2Wave clex adp cfg vr2 tickDt steppedEdges fuel' waveFuel
        | none =>
          match vr.run.outChannels.find? (fun c =>
            !c.closed && !c.steppedThisTick &&
            decide (c.q > 0) && decide (c.availDt > 0) && decide (c.effB ≠ .finite 0)) with
          | some ch =>
            let vr1 := vrSettleOutChAt adp vr ch.channelId ch.availDt false
            let (vr2, fuel') := vrResolveCascade clex adp cfg vr1 tickDt (fuel - 1)
            vrRunStage2Wave clex adp cfg vr2 tickDt steppedEdges fuel' waveFuel
          | none => (vr, fuel, steppedEdges)

/-- Close genuinely drained channels (guarding against `hasPending || hasReadyLif` fuel truncation!). -/
def vrCloseDrainedChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dt : Rat) : VerifiedRun cg W Locus :=
  let hasOpenIn := vr.run.inChannels.any (fun c => !c.closed)
  let hasIntBuf := vr.run.intBufs.any (fun b => b.q > 0)
  let hasActiveOutQ := vr.run.outChannels.any (fun c => !c.closed && decide (c.q > 0))
  let hasPending := !vr.run.pendingTokens.isEmpty
  let hasReadyLif := hasReadyLifNode cg vr.run
  let truncatedUpstream := hasPending || hasReadyLif
  let canFeedMore := hasOpenIn || hasIntBuf || hasActiveOutQ || truncatedUpstream
  let timeElapsed := decide (dt > 0)
  let toCloseIds := vr.run.outChannels.filterMap (fun c =>
    if !c.closed ∧ c.q = 0 ∧ (!canFeedMore || (timeElapsed && !c.fedThisTick && !truncatedUpstream)) then
      some c.channelId
    else none)
  let vr1 := toCloseIds.foldl (fun cur cid => vrSettleOutChAt adp cur cid 0 true) vr
  let hasOpenIn1 := vr1.run.inChannels.any (fun c => !c.closed)
  let hasOpenOut1 := vr1.run.outChannels.any (fun c => !c.closed)
  let hasIntBuf1 := vr1.run.intBufs.any (fun b => b.q > 0)
  let hasPending1 := !vr1.run.pendingTokens.isEmpty
  let hasReadyLif1 := hasReadyLifNode cg vr1.run
  let truncated1 := hasPending1 || hasReadyLif1
  let hasLeaking1 := (List.finRange nCV).any (fun v =>
    match cg.nodes v with
    | .lif _ _ gamma => decide (gamma > 0 ∧ vr1.run.nodeAcc v > 0)
    | _ => false)
  let anyActiveSource := hasOpenIn1 || hasOpenOut1 || hasIntBuf1 || truncated1 || hasLeaking1
  let (w', uch') := vr1.run.unhandledChs.foldl
    (fun (acc : W × List (UnhandledChState nM Locus)) u =>
      if !u.closed ∧ (!anyActiveSource || (timeElapsed && !u.fedThisTick && !truncated1)) then
        let w1 := adp.closeChannel acc.1
          { channelId := u.channelId, direction := .out, measureId := u.measureId
          , conceptId := none, reason := .depleted, params := [], locus := u.locus
          , sourceTag := vr1.run.sourceTag }
        (w1, acc.2 ++ [{ u with closed := true }])
      else (acc.1, acc.2 ++ [u])) (vr1.world, [])
  { world := w', run := { vr1.run with unhandledChs := uch' }, inv := vr1.inv }

def vrCheckTerminationAndFlush {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    VerifiedRun cg W Locus :=
  let isCancelled := decide (vr.run.status = .cancelled)
  let hasOpenIn := vr.run.inChannels.any (fun c => !c.closed)
  let hasOpenOut := vr.run.outChannels.any (fun c => !c.closed)
  let hasOpenUnh := vr.run.unhandledChs.any (fun c => !c.closed)
  let hasIntBuf := vr.run.intBufs.any (fun b => b.q > 0)
  let hasPending := !vr.run.pendingTokens.isEmpty
  let hasReadyLif := hasReadyLifNode cg vr.run
  let hasLeaking := (List.finRange nCV).any (fun v =>
    match cg.nodes v with
    | .lif _ _ gamma => decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
    | _ => false)
  if hkeep : isCancelled || hasOpenIn || hasOpenOut || hasOpenUnh || hasIntBuf || hasPending || hasReadyLif || hasLeaking then
    vr
  else
    let vrFlushed := (List.finRange nCV).foldl (fun cur v =>
      let a := cur.run.nodeAcc v
      if a > 0 then vrLeakNode adp cur v a 0 false else cur) vr
    { world := vrFlushed.world
    , run := { vrFlushed.run with status := .finished }
    , inv := by
        have hpres : ∀ (l : List (Fin nCV)) (cur : VerifiedRun cg W Locus),
            (l.foldl (fun acc v => if acc.run.nodeAcc v > 0 then vrLeakNode adp acc v (acc.run.nodeAcc v) 0 false else acc) cur).run.outChannels = cur.run.outChannels := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons v vs ih =>
            intro cur0; simp only [List.foldl_cons]
            have h1 := ih (if cur0.run.nodeAcc v > 0 then vrLeakNode adp cur0 v (cur0.run.nodeAcc v) 0 false else cur0)
            have h2 : (if cur0.run.nodeAcc v > 0 then vrLeakNode adp cur0 v (cur0.run.nodeAcc v) 0 false else cur0).run.outChannels = cur0.run.outChannels := by
              by_cases hgt : cur0.run.nodeAcc v > 0
              · simp only [hgt, ↓reduceIte, vrLeakNode]
                split <;> rfl
              · simp [hgt]
            exact h1.trans h2
        have hp := hpres (List.finRange nCV) vr
        have hnc : vr.run.status ≠ .cancelled := by
          intro hcan
          have h1 : isCancelled = true := decide_eq_true hcan
          simp [h1] at hkeep
        refine ⟨vrFlushed.inv.1, vrFlushed.inv.2.1, vrFlushed.inv.2.2.1, ?_⟩
        intro _ c hc hcl
        dsimp only [vrFlushed] at hc
        rw [hp] at hc
        exact vr.inv.2.2.2 hnc c hc hcl }

def vrResetTickFlags {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (dt : Rat) : VerifiedRun cg W Locus :=
  let r' : RunState nM nC nCV Locus :=
    { vr.run with
        nodeDecayedDt := fun _ => 0
      , intBufs := vr.run.intBufs.map (fun b => { b with availDt := dt })
      , outChannels := vr.run.outChannels.map (fun c =>
          { c with fedThisTick := false, steppedThisTick := false
                 , availDt := if !c.closed && decide (c.q > 0) then dt else 0 })
      , unhandledChs := vr.run.unhandledChs.map (fun c => { c with fedThisTick := false }) }
  { world := vr.world
  , run := r'
  , inv := by
      have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
        intro m
        dsimp only [r', physicalHeld]
        rw [sumIntBufs_map_const_q (fun b => { b with availDt := dt }) (fun _ => ⟨rfl, rfl⟩)]
        rw [sumOutBufs_map_const_q (fun c => { c with fedThisTick := false, steppedThisTick := false, availDt := if !c.closed && decide (c.q > 0) then dt else 0 }) (fun _ => ⟨rfl, rfl⟩)]
        exact vr.inv.2.1 m
      have hI' : ∀ b ∈ r'.intBufs, (0 : Rat) ≤ b.q := by
        intro b hb; rw [List.mem_map] at hb
        rcases hb with ⟨b0, hb0, rfl⟩
        exact vr.inv.2.2.1.2.1 b0 hb0
      have hO' : ∀ c ∈ r'.outChannels, (0 : Rat) ≤ c.q := by
        intro c hc; rw [List.mem_map] at hc
        rcases hc with ⟨c0, hc0, rfl⟩
        exact vr.inv.2.2.1.2.2.1 c0 hc0
      refine ⟨vr.inv.1, hHeldEq, ?_, ?_⟩
      · exact ⟨vr.inv.2.2.1.1, hI', hO', vr.inv.2.2.1.2.2.2.1, vr.inv.2.2.1.2.2.2.2⟩
      · intro hnc c hc hcl
        rw [List.mem_map] at hc
        rcases hc with ⟨c0, hc0, rfl⟩
        exact vr.inv.2.2.2 hnc c0 hc0 hcl }

def vrWakeOutChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dt : Rat) :
    VerifiedRun cg W Locus :=
  let wokenOutIds := vr.run.outChannels.filterMap (fun c => if !c.closed && c.woken then some c.channelId else none)
  wokenOutIds.foldl (fun cur cid => vrSettleOutChAt adp cur cid 0 false true dt) vr

def vrEmitMaxActDiag {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (steppedEdges : List Nat) (fuelFinal : Nat)
    (vr6raw : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  let hasUnfinishedWave :=
    (!vr6raw.run.pendingTokens.isEmpty) ||
    hasReadyLifNode cg vr6raw.run ||
    (vr6raw.run.intBufs.any (fun b => !(steppedEdges.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0))) ||
    (vr6raw.run.outChannels.any (fun c => !c.closed && !c.steppedThisTick &&
      (c.closedOnOpen || (decide (c.q > 0) && (decide (c.effB = .infinite) || (decide (c.availDt > 0) && decide (c.effB ≠ .finite 0)))))))
  if fuelFinal = 0 && hasUnfinishedWave then
    { vr6raw with world := adp.onDiagnostic vr6raw.world { code := .activationLimitHit, channelId := 0 } }
  else vr6raw

def stepRunStage0 {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dt : Rat) : VerifiedRun cg W Locus × Nat :=
  let vr0a := vrEnsureInEntriesOpened adp vr
  let vr0 := vrResetTickFlags vr0a dt
  let vr0w1 := vrWakeInChannels adp vr0
  let vr0w2 := vrWakeOutChannels adp vr0w1 dt
  vrResolveCascade clex adp cfg vr0w2 dt cfg.maxActivationsPerStep

def stepRunStage1 {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (p0 : VerifiedRun cg W Locus × Nat) (dt : Rat) : VerifiedRun cg W Locus × Nat :=
  let vr1 := vrStepInChannels adp p0.1 dt
  match cfg.stepMode with
  | .fixed =>
    let vr2 := vrDecayAllNodes adp cfg vr1 dt false
    vrResolveCascade clex adp cfg vr2 dt p0.2
  | .exactSubstep =>
    vrResolveCascade clex adp cfg vr1 dt p0.2

def stepRunStage2 {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (p1 : VerifiedRun cg W Locus × Nat) (dt : Rat) : VerifiedRun cg W Locus :=
  let waveBound := cg.edges.length + p1.2 + 16
  match vrRunStage2Wave clex adp cfg p1.1 dt [] p1.2 waveBound with
  | (vr5, fuel3, steppedEdges) =>
    match vrResolveCascade clex adp cfg vr5 dt fuel3 with
    | (vr6a, fuelFinal) =>
      let vr6raw :=
        match cfg.stepMode with
        | .fixed => vr6a
        | .exactSubstep => vrDecayAllNodes adp cfg vr6a dt true
      vrEmitMaxActDiag adp steppedEdges fuelFinal vr6raw

def stepRunCore {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat) :
    VerifiedRun cg W Locus :=
  if vr.run.status ≠ .active then vr
  else
    let dt := clampNonneg dTau
    let vr6 := stepRunStage2 clex adp cfg (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr dt) dt) dt
    vrCheckTerminationAndFlush adp (vrCloseDrainedChannels adp vr6 dt)

/-- Status-checked `ogmrRunStep` C11 API mirror (SPEC-3 aligned):
    - `dTau < 0` → `.error .invalidArgument` (`OGMR_STATUS_INVALID_ARGUMENT`)
    - `status ≠ .active` (`.finished` or `.cancelled`) → `.error .invalidState` (`OGMR_STATUS_INVALID_STATE`)
    - `dTau ≥ 0 ∧ status = .active` → `.ok (stepRunCore clex cg adp cfg vr dTau)` -/
def stepRunChecked {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat) :
    Except ApiStatus (VerifiedRun cg W Locus) :=
  if dTau < 0 then
    .error .invalidArgument
  else if vr.run.status ≠ .active then
    .error .invalidState
  else
    .ok (stepRunCore clex cg adp cfg vr dTau)

/-- Clean `cancelRunCore`: guards `.active`, directly closes EVERY open `IN` / `OUT` / `OUT(NONE)`
    channel with `CloseReason.cancelled` and its own live `locus` (ZERO `stepChannel`, ZERO cascades!),
    leaving remaining buffered measure frozen cleanly in `ledger.held` (preserving `RunInv`!). -/
def cancelRunCore {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  if vr.run.status ≠ .active then vr
  else
    let res1 := vr.run.inChannels.foldl (fun (acc : W × List (InChState nM nCV Locus)) c =>
      if !c.closed then
        let w' := adp.closeChannel acc.1
          { channelId := c.channelId, direction := .inp, measureId := c.measureId
          , conceptId := none, reason := .cancelled, params := [], locus := c.locus
          , sourceTag := vr.run.sourceTag }
        (w', acc.2 ++ [{ c with closed := true, woken := false }])
      else (acc.1, acc.2 ++ [c])) (vr.world, [])
    let w1 := res1.1; let inChs' := res1.2
    let res2 := vr.run.outChannels.foldl (fun (acc : W × List (OutChState nM nC nCV Locus)) c =>
      if !c.closed then
        let w' := adp.closeChannel acc.1
          { channelId := c.channelId, direction := .out, measureId := c.measureId
          , conceptId := some c.conceptId, reason := .cancelled, params := c.params
          , locus := c.locus, sourceTag := vr.run.sourceTag }
        (w', acc.2 ++ [{ c with closed := true, woken := false }])
      else (acc.1, acc.2 ++ [c])) (w1, [])
    let w2 := res2.1; let outChs' := res2.2
    let res3 := vr.run.unhandledChs.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
      if !u.closed then
        let w' := adp.closeChannel acc.1
          { channelId := u.channelId, direction := .out, measureId := u.measureId
          , conceptId := none, reason := .cancelled, params := [], locus := u.locus
          , sourceTag := vr.run.sourceTag }
        (w', acc.2 ++ [{ u with closed := true }])
      else (acc.1, acc.2 ++ [u])) (w2, [])
    let w3 := res3.1; let unh' := res3.2
    let r' : RunState nM nC nCV Locus :=
      { vr.run with status := .cancelled, inChannels := inChs', outChannels := outChs', unhandledChs := unh' }
    { world := w3
    , run := r'
    , inv := by
        have hout_eq : ∀ (cs : List (OutChState nM nC nCV Locus)) (wInit : W) (accInit : List (OutChState nM nC nCV Locus)),
            (∀ m, sumOutBufs (cs.foldl (fun (acc : W × List (OutChState nM nC nCV Locus)) c =>
              if !c.closed then
                let w' := adp.closeChannel acc.1
                  { channelId := c.channelId, direction := .out, measureId := c.measureId
                  , conceptId := some c.conceptId, reason := .cancelled, params := c.params
                  , locus := c.locus, sourceTag := vr.run.sourceTag }
                (w', acc.2 ++ [{ c with closed := true, woken := false }])
              else (acc.1, acc.2 ++ [c])) (wInit, accInit)).2 m =
              sumOutBufs accInit m + sumOutBufs cs m) ∧
            ((∀ x ∈ accInit, (0 : Rat) ≤ x.q) → (∀ x ∈ cs, (0 : Rat) ≤ x.q) →
              ∀ x ∈ (cs.foldl (fun (acc : W × List (OutChState nM nC nCV Locus)) c =>
                if !c.closed then
                  let w' := adp.closeChannel acc.1
                    { channelId := c.channelId, direction := .out, measureId := c.measureId
                    , conceptId := some c.conceptId, reason := .cancelled, params := c.params
                    , locus := c.locus, sourceTag := vr.run.sourceTag }
                  (w', acc.2 ++ [{ c with closed := true, woken := false }])
                else (acc.1, acc.2 ++ [c])) (wInit, accInit)).2, (0 : Rat) ≤ x.q) := by
          intro cs
          induction cs with
          | nil =>
            intro _ accInit
            exact ⟨fun m => by simp [sumOutBufs, Rat.add_zero], fun hacc _ => hacc⟩
          | cons c cs ih =>
            intro wInit accInit
            simp only [List.foldl_cons]
            refine ⟨?_, ?_⟩
            · intro m
              split
              · rw [(ih _ _).1 m, sumOutBufs_append, sumOutBufs_cons, sumOutBufs_cons]
                simp [sumOutBufs, Rat.add_zero, Rat.add_assoc]
              · rw [(ih _ _).1 m, sumOutBufs_append, sumOutBufs_cons, sumOutBufs_cons]
                simp [sumOutBufs, Rat.add_zero, Rat.add_assoc]
            · intro hacc hcs
              have hc0 := hcs c (List.Mem.head _)
              have hcs_rest : ∀ x ∈ cs, (0 : Rat) ≤ x.q := fun x hx => hcs x (List.Mem.tail _ hx)
              split
              · apply (ih _ _).2 _ hcs_rest
                intro x hx; rw [List.mem_append, List.mem_singleton] at hx
                cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]; exact hc0
              · apply (ih _ _).2 _ hcs_rest
                intro x hx; rw [List.mem_append, List.mem_singleton] at hx
                cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]; exact hc0
        have hHeldEq : ∀ m : Fin nM, physicalHeld cg r' m = (r'.ledger m).held := by
          intro m
          simp only [r', physicalHeld, outChs', res2]
          rw [(hout_eq vr.run.outChannels w1 []).1 m]
          simp only [sumOutBufs, List.foldl_nil, Rat.zero_add]
          exact vr.inv.2.1 m
        have hO' : ∀ x ∈ r'.outChannels, (0 : Rat) ≤ x.q :=
          (hout_eq vr.run.outChannels w1 []).2 (fun _ h => by cases h) vr.inv.2.2.1.2.2.1
        refine ⟨vr.inv.1, hHeldEq, ?_, fun hnc => False.elim (hnc rfl)⟩
        exact ⟨vr.inv.2.2.1.1, vr.inv.2.2.1.2.1, hO', vr.inv.2.2.1.2.2.2.1, vr.inv.2.2.1.2.2.2.2⟩ }

def runStepsCore {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (schedule : List ((W → W) × List Nat × Rat)) :
    VerifiedRun cg W Locus :=
  schedule.foldl (fun cur (mutW, wakeIds, dt) =>
    let curW : VerifiedRun cg W Locus := { cur with world := mutW cur.world }
    let cur1 := wakeIds.foldl wakeChannelCore curW
    stepRunCore clex cg adp cfg cur1 dt) vr

/-- Status-checked `ogmrRunCancel` C11 API mirror (SPEC-3 aligned):
    - `status ≠ .active` (`.finished` or `.cancelled`) → `.error .invalidState` (`OGMR_STATUS_INVALID_STATE`)
    - `status = .active` → `.ok (cancelRunCore cg adp vr)` -/
def cancelRunChecked {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) :
    Except ApiStatus (VerifiedRun cg W Locus) :=
  if vr.run.status ≠ .active then
    .error .invalidState
  else
    .ok (cancelRunCore cg adp vr)

/-! ## Surface API Wrappers (Compact Single-`Node` `FlowGraph` → Lowered Pure `CoreGraph`) -/

def createRun {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (w0 : W) (initLocus : Locus) (sourceTag : Nat := 0) :
    VerifiedRun (lowerGraph clex g) W Locus :=
  createRunCore (lowerGraph clex g) w0 initLocus sourceTag

def wakeChannel {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (vr : VerifiedRun (lowerGraph clex g) W Locus) (cid : Nat) :
    VerifiedRun (lowerGraph clex g) W Locus :=
  wakeChannelCore vr cid

def stepRun {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) (dTau : Rat) :
    VerifiedRun (lowerGraph clex g) W Locus :=
  stepRunCore clex (lowerGraph clex g) adp cfg vr dTau

def cancelRun {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) : VerifiedRun (lowerGraph clex g) W Locus :=
  cancelRunCore (lowerGraph clex g) adp vr

def wakeChannelApi {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (vr : VerifiedRun (lowerGraph clex g) W Locus) (cid : Nat) :
    Except ApiStatus (VerifiedRun (lowerGraph clex g) W Locus) :=
  wakeChannelChecked vr cid

def stepRunApi {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) (dTau : Rat) :
    Except ApiStatus (VerifiedRun (lowerGraph clex g) W Locus) :=
  stepRunChecked clex (lowerGraph clex g) adp cfg vr dTau

def cancelRunApi {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) :
    Except ApiStatus (VerifiedRun (lowerGraph clex g) W Locus) :=
  cancelRunChecked (lowerGraph clex g) adp vr

def runSteps {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) (schedule : List ((W → W) × List Nat × Rat)) :
    VerifiedRun (lowerGraph clex g) W Locus :=
  runStepsCore clex (lowerGraph clex g) adp cfg vr schedule

/-! ## Universal Meta-Theorems Over the Pure-Callback Executable Core Engine! -/

theorem engine_createRun_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type} (w0 : W) (initLocus : Locus) :
    RunInv (lowerGraph clex g) (createRun clex g w0 initLocus).run :=
  (createRun clex g w0 initLocus).inv

theorem engine_wakeChannel_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type}
    (vr : VerifiedRun (lowerGraph clex g) W Locus) (cid : Nat) :
    RunInv (lowerGraph clex g) (wakeChannel clex g vr cid).run :=
  (wakeChannel clex g vr cid).inv

theorem engine_stepRun_preserves_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type} (adp : Adapter nM nC W Locus)
    (cfg : RunConfig) (vr : VerifiedRun (lowerGraph clex g) W Locus) (dTau : Rat) :
    RunInv (lowerGraph clex g) (stepRun clex g adp cfg vr dTau).run :=
  (stepRun clex g adp cfg vr dTau).inv

theorem engine_runSteps_preserves_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type} (adp : Adapter nM nC W Locus)
    (cfg : RunConfig) (vr : VerifiedRun (lowerGraph clex g) W Locus)
    (schedule : List ((W → W) × List Nat × Rat)) :
    RunInv (lowerGraph clex g) (runSteps clex g adp cfg vr schedule).run :=
  (runSteps clex g adp cfg vr schedule).inv

theorem engine_cancelRun_inv {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) :
    RunInv (lowerGraph clex g) (cancelRun clex g adp vr).run :=
  (cancelRun clex g adp vr).inv

/-- Universal Cancel-Closes-All Theorem: cancelling ANY active Run guarantees `.cancelled` AND
    `AllBoundaryClosed` across ALL `inChannels`, `outChannels`, and `unhandledChs`! -/
theorem engine_cancelRun_all_closed {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) (hact : vr.run.status = .active) :
    (cancelRunCore cg adp vr).run.status = .cancelled ∧
    AllBoundaryClosed (cancelRunCore cg adp vr).run := by
  have hne : ¬ (vr.run.status ≠ .active) := fun h => h hact
  unfold cancelRunCore
  simp only [hne, ↓reduceIte]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · have hfold : ∀ (cs : List (InChState nM nCV Locus)) (wInit : W) (accInit : List (InChState nM nCV Locus)),
        (∀ x ∈ accInit, x.closed = true) →
        ∀ x ∈ (cs.foldl (fun (acc : W × List (InChState nM nCV Locus)) c =>
          if !c.closed then
            let w' := adp.closeChannel acc.1
              { channelId := c.channelId, direction := .inp, measureId := c.measureId
              , conceptId := none, reason := .cancelled, params := [], locus := c.locus
              , sourceTag := vr.run.sourceTag }
            (w', acc.2 ++ [{ c with closed := true, woken := false }])
          else (acc.1, acc.2 ++ [c])) (wInit, accInit)).2, x.closed = true := by
      intro cs
      induction cs with
      | nil => intro _ _ hacc; exact hacc
      | cons c cs ih =>
        intro wInit accInit hacc
        simp only [List.foldl_cons]
        cases hc : c.closed
        · simp only [Bool.not_false, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]; exact hc
    exact hfold vr.run.inChannels vr.world [] (fun _ h => by cases h)
  · have hfold : ∀ (cs : List (OutChState nM nC nCV Locus)) (wInit : W) (accInit : List (OutChState nM nC nCV Locus)),
        (∀ x ∈ accInit, x.closed = true) →
        ∀ x ∈ (cs.foldl (fun (acc : W × List (OutChState nM nC nCV Locus)) c =>
          if !c.closed then
            let w' := adp.closeChannel acc.1
              { channelId := c.channelId, direction := .out, measureId := c.measureId
              , conceptId := some c.conceptId, reason := .cancelled, params := c.params
              , locus := c.locus, sourceTag := vr.run.sourceTag }
            (w', acc.2 ++ [{ c with closed := true, woken := false }])
          else (acc.1, acc.2 ++ [c])) (wInit, accInit)).2, x.closed = true := by
      intro cs
      induction cs with
      | nil => intro _ _ hacc; exact hacc
      | cons c cs ih =>
        intro wInit accInit hacc
        simp only [List.foldl_cons]
        cases hc : c.closed
        · simp only [Bool.not_false, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]; exact hc
    exact hfold vr.run.outChannels _ [] (fun _ h => by cases h)
  · have hfold : ∀ (cs : List (UnhandledChState nM Locus)) (wInit : W) (accInit : List (UnhandledChState nM Locus)),
        (∀ x ∈ accInit, x.closed = true) →
        ∀ x ∈ (cs.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
          if !u.closed then
            let w' := adp.closeChannel acc.1
              { channelId := u.channelId, direction := .out, measureId := u.measureId
              , conceptId := none, reason := .cancelled, params := [], locus := u.locus
              , sourceTag := vr.run.sourceTag }
            (w', acc.2 ++ [{ u with closed := true }])
          else (acc.1, acc.2 ++ [u])) (wInit, accInit)).2, x.closed = true := by
      intro cs
      induction cs with
      | nil => intro _ _ hacc; exact hacc
      | cons u cs ih =>
        intro wInit accInit hacc
        simp only [List.foldl_cons]
        cases hu : u.closed
        · simp only [Bool.not_false, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply ih; intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          cases hx with | inl h1 => exact hacc x h1 | inr h2 => rw [h2]; exact hu
    exact hfold vr.run.unhandledChs _ [] (fun _ h => by cases h)

theorem engine_finished_all_closed {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (hwas : vr.run.status = .active)
    (hfin : (vrCheckTerminationAndFlush adp vr).run.status = .finished) :
    AllBoundaryClosed (vrCheckTerminationAndFlush adp vr).run := by
  unfold vrCheckTerminationAndFlush at hfin ⊢
  dsimp only at hfin ⊢
  split at hfin
  · rw [hwas] at hfin; cases hfin
  · rename_i hcond
    have hnoIn : vr.run.inChannels.any (fun c => !c.closed) = false := by
      cases h1 : vr.run.inChannels.any (fun c => !c.closed)
      · rfl
      · simp [h1] at hcond
    have hnoOut : vr.run.outChannels.any (fun c => !c.closed) = false := by
      cases h2 : vr.run.outChannels.any (fun c => !c.closed)
      · rfl
      · simp [h2] at hcond
    have hnoUnh : vr.run.unhandledChs.any (fun c => !c.closed) = false := by
      cases h3 : vr.run.unhandledChs.any (fun c => !c.closed)
      · rfl
      · simp [h3] at hcond
    have hleak_chs : ∀ (l : List (Fin nCV)) (cur : VerifiedRun cg W Locus),
        let r' := (l.foldl (fun acc v => if acc.run.nodeAcc v > 0 then vrLeakNode adp acc v (acc.run.nodeAcc v) 0 false else acc) cur).run
        r'.inChannels = cur.run.inChannels ∧ r'.outChannels = cur.run.outChannels ∧ r'.unhandledChs = cur.run.unhandledChs := by
      intro l
      induction l with
      | nil => intro cur; exact ⟨rfl, rfl, rfl⟩
      | cons v vs ih =>
        intro cur
        simp only [List.foldl_cons]
        have hstep : ∀ (cur0 : VerifiedRun cg W Locus),
            (if cur0.run.nodeAcc v > 0 then vrLeakNode adp cur0 v (cur0.run.nodeAcc v) 0 false else cur0).run.inChannels = cur0.run.inChannels ∧
            (if cur0.run.nodeAcc v > 0 then vrLeakNode adp cur0 v (cur0.run.nodeAcc v) 0 false else cur0).run.outChannels = cur0.run.outChannels ∧
            (if cur0.run.nodeAcc v > 0 then vrLeakNode adp cur0 v (cur0.run.nodeAcc v) 0 false else cur0).run.unhandledChs = cur0.run.unhandledChs := by
          intro cur0
          by_cases hgt : cur0.run.nodeAcc v > 0
          · simp only [hgt, ↓reduceIte, vrLeakNode]
            by_cases hd : fclamp (cur0.run.nodeAcc v) 0 (cur0.run.nodeAcc v) ≤ 0
            · simp [hd]
            · simp [hd, emitUnhandled]
          · simp [hgt]
        have h1 := ih (if cur.run.nodeAcc v > 0 then vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false else cur)
        have h2 := hstep cur
        exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
    have hch := hleak_chs (List.finRange nCV) vr
    split
    · rename_i hbad; exact False.elim (hcond hbad)
    · unfold AllBoundaryClosed
      dsimp only
      rw [hch.1, hch.2.1, hch.2.2]
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        have hmem := List.any_eq_false.mp hnoIn c hc
        cases hccl : c.closed
        · simp [hccl] at hmem
        · rfl
      · intro c hc
        have hmem := List.any_eq_false.mp hnoOut c hc
        cases hccl : c.closed
        · simp [hccl] at hmem
        · rfl
      · intro c hc
        have hmem := List.any_eq_false.mp hnoUnh c hc
        cases hccl : c.closed
        · simp [hccl] at hmem
        · rfl

/-! ## Additional Universal Theorems: Padé `[0/3]`, N1 `normalizeMatches`, Zero-Held Conservation, Terminal No-Ops & `ChannelIdInv` -/

private theorem rat_lt_of_le_ne' {a b : Rat} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · exact False.elim (hne (Rat.le_antisymm hle (Rat.not_lt.mp hlt)))

private theorem rat_mul_pos_e {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) : (0 : Rat) < a * b := by
  have hp := OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt ha, Rat.ne_of_lt ha⟩ ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩
  exact rat_lt_of_le_ne' hp.1 hp.2

private theorem rat_div_pos_e {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) : (0 : Rat) < a / b := by
  have hp := OGMR.div_pos (α := Rat) ⟨Rat.le_of_lt ha, Rat.ne_of_lt ha⟩ ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩
  exact rat_lt_of_le_ne' hp.1 hp.2

private theorem rat_add_pos_of_pos_of_nonneg {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) ≤ b) :
    (0 : Rat) < a + b := by
  have h1 : a + 0 ≤ a + b := (Rat.add_le_add_left (c := a)).mpr hb
  rw [Rat.add_zero] at h1
  exact rat_lt_of_le_ne' (Rat.le_trans (Rat.le_of_lt ha) h1)
    (fun heq => Rat.ne_of_lt ha (Rat.le_antisymm (Rat.le_of_lt ha) (heq ▸ h1)))

private theorem rat_add_lt_add_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  have ha : a + c < b + c := by
    rw [Rat.add_comm a c, Rat.add_comm b c]
    exact (Rat.add_lt_add_left (c := c)).mpr h1
  have hb : b + c ≤ b + d := (Rat.add_le_add_left (c := b)).mpr h2
  exact rat_lt_of_le_ne' (Rat.le_trans (Rat.le_of_lt ha) hb)
    (fun heq => Rat.ne_of_lt ha (Rat.le_antisymm (Rat.le_of_lt ha) (heq ▸ hb)))

private theorem rat_pos_of_gt_one {z : Rat} (hz : (1 : Rat) < z) : (0 : Rat) < z :=
  rat_lt_of_le_ne' (Rat.le_trans (show (0 : Rat) ≤ 1 by decide +kernel) (Rat.le_of_lt hz))
    (fun h0 => Rat.not_le.mpr hz (by rw [← h0]; decide +kernel))

private theorem rat_div_lt_one_of_pos_lt {a b : Rat} (ha : (0 : Rat) < a) (hab : a < b) : a / b < 1 := by
  have hb : (0 : Rat) < b := rat_lt_of_le_ne' (Rat.le_trans (Rat.le_of_lt ha) (Rat.le_of_lt hab))
    (fun h0 => Rat.ne_of_lt ha (Rat.le_antisymm (Rat.le_of_lt ha) (h0 ▸ Rat.le_of_lt hab)))
  have hbinv := OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩
  have hbinv_pos : (0 : Rat) < b⁻¹ := rat_lt_of_le_ne' hbinv.1 hbinv.2
  rw [Rat.div_def]
  have hmul : a * b⁻¹ < b * b⁻¹ := by
    have hsub : (0 : Rat) < (b - a) * b⁻¹ := rat_mul_pos_e
      (rat_lt_of_le_ne' (r_sub_nonneg (Rat.le_of_lt hab)) (fun h => Rat.ne_of_lt hab (by
        have := congrArg (· + a) h
        rw [Rat.zero_add, r_sub_add_cancel] at this; exact this))) hbinv_pos
    have hexp : (b - a) * b⁻¹ = b * b⁻¹ - a * b⁻¹ := by
      rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
    rw [hexp] at hsub
    have hadd := (Rat.add_lt_add_left (c := a * b⁻¹)).mpr hsub
    rw [Rat.add_zero, Rat.add_comm (a * b⁻¹), r_sub_add_cancel] at hadd
    exact hadd
  rwa [Rat.mul_inv_cancel b (Rat.ne_of_gt hb)] at hmul

private theorem rat_div_lt_div_iff_pos {a b c d : Rat}
    (hb : (0 : Rat) < b) (hd : (0 : Rat) < d) (hcross : a * d < c * b) :
    a / b < c / d := by
  have hbinv := OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩
  have hdinv := OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hd, Rat.ne_of_lt hd⟩
  have hinv_pos : (0 : Rat) < b⁻¹ * d⁻¹ :=
    rat_mul_pos_e (rat_lt_of_le_ne' hbinv.1 hbinv.2) (rat_lt_of_le_ne' hdinv.1 hdinv.2)
  have hdiff_pos : (0 : Rat) < (c * b - a * d) * (b⁻¹ * d⁻¹) :=
    rat_mul_pos_e (rat_lt_of_le_ne' (r_sub_nonneg (Rat.le_of_lt hcross))
      (fun h => Rat.ne_of_lt hcross (by
        have := congrArg (· + a * d) h
        rw [Rat.zero_add, r_sub_add_cancel] at this; exact this))) hinv_pos
  have hcb : (c * b) * (b⁻¹ * d⁻¹) = c / d := by
    rw [← Rat.mul_assoc (c * b) b⁻¹ d⁻¹, Rat.mul_assoc c b b⁻¹,
        Rat.mul_inv_cancel b (Rat.ne_of_gt hb), Rat.mul_one, ← Rat.div_def]
  have had : (a * d) * (b⁻¹ * d⁻¹) = a / b := by
    rw [Rat.mul_comm b⁻¹ d⁻¹, ← Rat.mul_assoc (a * d) d⁻¹ b⁻¹, Rat.mul_assoc a d d⁻¹,
        Rat.mul_inv_cancel d (Rat.ne_of_gt hd), Rat.mul_one, ← Rat.div_def]
  have hexp : (c * b - a * d) * (b⁻¹ * d⁻¹) = c / d - a / b := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, hcb, had, ← Rat.sub_eq_add_neg]
  rw [hexp] at hdiff_pos
  have hadd := (Rat.add_lt_add_left (c := a / b)).mpr hdiff_pos
  rw [Rat.add_zero, Rat.add_comm (a / b), r_sub_add_cancel] at hadd
  exact hadd

def pade03PolyP (x : Rat) : Rat :=
  1 + x / 2 + (x * x) / 6

private theorem pade03Den_eq_one_add_mul_P (x : Rat) :
    pade03Den x = 1 + x * pade03PolyP x := by
  unfold pade03Den pade03PolyP
  have h2 : x * (x / 2) = (x * x) / 2 := by
    rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc]
  have h6 : x * ((x * x) / 6) = (x * x * x) / 6 := by
    rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc, ← Rat.mul_assoc]
  rw [Rat.mul_add, Rat.mul_add, Rat.mul_one, h2, h6, ← Rat.add_assoc, ← Rat.add_assoc]

theorem pade03Den_gt_one {x : Rat} (hx : (0 : Rat) < x) : (1 : Rat) < pade03Den x := by
  have hP_pos : (0 : Rat) < pade03PolyP x := by
    unfold pade03PolyP
    have hx2 : (0 : Rat) < x / 2 := rat_div_pos_e hx (by decide +kernel)
    have hx6 : (0 : Rat) < (x * x) / 6 := rat_div_pos_e (rat_mul_pos_e hx hx) (by decide +kernel)
    exact rat_add_pos_of_pos_of_nonneg
      (rat_add_pos_of_pos_of_nonneg (by decide +kernel) (Rat.le_of_lt hx2))
      (Rat.le_of_lt hx6)
  rw [pade03Den_eq_one_add_mul_P]
  have hmul : (0 : Rat) < x * pade03PolyP x := rat_mul_pos_e hx hP_pos
  have hadd := (Rat.add_lt_add_left (c := 1)).mpr hmul
  rwa [Rat.add_zero] at hadd

theorem pade03Beta_eq_polyP_div_den {x : Rat} (hx : (0 : Rat) < x) :
    pade03Beta x = pade03PolyP x / pade03Den x := by
  unfold pade03Beta
  have hnotle : ¬ (x ≤ 0) := Rat.not_le.mpr hx
  simp only [hnotle, ↓reduceIte]
  have hden_pos : (0 : Rat) < pade03Den x := rat_pos_of_gt_one (pade03Den_gt_one hx)
  have hden_ne : pade03Den x ≠ 0 := Rat.ne_of_gt hden_pos
  have hx_ne : x ≠ 0 := Rat.ne_of_gt hx
  have h1 : 1 - 1 / pade03Den x = (x * pade03PolyP x) / pade03Den x := by
    have hd : (1 : Rat) = pade03Den x * (pade03Den x)⁻¹ := (Rat.mul_inv_cancel _ hden_ne).symm
    calc 1 - 1 / pade03Den x
        = pade03Den x * (pade03Den x)⁻¹ - 1 * (pade03Den x)⁻¹ := by
            rw [Rat.div_def]; exact congrArg (fun z => z - 1 * (pade03Den x)⁻¹) hd
      _ = (pade03Den x - 1) * (pade03Den x)⁻¹ := by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
      _ = (x * pade03PolyP x) / pade03Den x := by
            rw [pade03Den_eq_one_add_mul_P, Rat.add_comm 1, r_add_sub_cancel, ← Rat.div_def]
  rw [h1, Rat.div_def, Rat.div_def (x * pade03PolyP x), Rat.mul_assoc x (pade03PolyP x),
      Rat.mul_comm x (pade03PolyP x * (pade03Den x)⁻¹),
      Rat.mul_assoc (pade03PolyP x * (pade03Den x)⁻¹) x x⁻¹,
      Rat.mul_inv_cancel x hx_ne, Rat.mul_one, ← Rat.div_def]

/-- **Padé `[0/3]` Positivity & Sub-Unity Bounds Theorem**:
    For every `x = γ · dTau > 0`, `0 < α(x) < 1` and `0 < β(x) < 1`! -/
theorem pade03_bounds {x : Rat} (hx : (0 : Rat) < x) :
    (0 : Rat) < pade03Alpha x ∧ pade03Alpha x < 1 ∧
    (0 : Rat) < pade03Beta x ∧ pade03Beta x < 1 := by
  have hnotle : ¬ (x ≤ 0) := Rat.not_le.mpr hx
  have hden1 := pade03Den_gt_one hx
  have hden0 : (0 : Rat) < pade03Den x := rat_pos_of_gt_one hden1
  have hP0 : (0 : Rat) < pade03PolyP x := by
    unfold pade03PolyP
    exact rat_add_pos_of_pos_of_nonneg
      (rat_add_pos_of_pos_of_nonneg (by decide +kernel) (Rat.le_of_lt (rat_div_pos_e hx (by decide +kernel))))
      (Rat.le_of_lt (rat_div_pos_e (rat_mul_pos_e hx hx) (by decide +kernel)))
  have hP_lt_den : pade03PolyP x < pade03Den x := by
    -- `pade03Den x - pade03PolyP x = x/2 + x²/3 + x³/6 > 0`
    have hdiff : pade03Den x = pade03PolyP x + (x / 2 + (x * x) / 3 + (x * x * x) / 6) := by
      unfold pade03Den pade03PolyP
      have hhalf : x = x / 2 + x / 2 := by
        have : ((1 : Rat) / 2 + (1 : Rat) / 2) * x = 1 * x := by congr 1; decide +kernel
        rw [Rat.one_mul, Rat.add_mul] at this
        have hd : ∀ z : Rat, ((1 : Rat) / 2) * z = z / 2 := fun z => by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        rw [hd] at this; exact this.symm
      have hsq : (x * x) / 2 = (x * x) / 6 + (x * x) / 3 := by
        have : ((1 : Rat) / 6 + (1 : Rat) / 3) * (x * x) = ((1 : Rat) / 2) * (x * x) := by
          congr 1; decide +kernel
        rw [Rat.add_mul] at this
        have hd : ∀ (z c : Rat), ((1 : Rat) / c) * z = z / c := fun z c => by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        rw [hd, hd, hd] at this; exact this.symm
      calc
        1 + x + (x * x) / 2 + (x * x * x) / 6
          = 1 + (x / 2 + x / 2) + ((x * x) / 6 + (x * x) / 3) + (x * x * x) / 6 := by
            rw [← hhalf, ← hsq]
        _ = (1 + x / 2 + (x * x) / 6) + (x / 2 + (x * x) / 3 + (x * x * x) / 6) := by
            have hrearr : ∀ (a b1 b2 c1 c2 d : Rat),
                a + (b1 + b2) + (c1 + c2) + d = (a + b1 + c1) + (b2 + c2 + d) := fun a b1 b2 c1 c2 d => by
              rw [← Rat.add_assoc a b1 b2, Rat.add_assoc (a + b1) b2 (c1 + c2),
                  ← Rat.add_assoc b2 c1 c2, Rat.add_comm b2 c1, Rat.add_assoc c1 b2 c2,
                  ← Rat.add_assoc (a + b1) c1 (b2 + c2), Rat.add_assoc (a + b1 + c1) (b2 + c2) d]
            exact hrearr _ _ _ _ _ _
    have hrem_pos : (0 : Rat) < x / 2 + (x * x) / 3 + (x * x * x) / 6 :=
      rat_add_pos_of_pos_of_nonneg
        (rat_add_pos_of_pos_of_nonneg (rat_div_pos_e hx (by decide +kernel))
          (Rat.le_of_lt (rat_div_pos_e (rat_mul_pos_e hx hx) (by decide +kernel))))
        (Rat.le_of_lt (rat_div_pos_e (rat_mul_pos_e (rat_mul_pos_e hx hx) hx) (by decide +kernel)))
    rw [hdiff]
    have h := (Rat.add_lt_add_left (c := pade03PolyP x)).mpr hrem_pos
    rwa [Rat.add_zero] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pade03Alpha, hnotle, ↓reduceIte]
    exact rat_div_pos_e (by decide +kernel) hden0
  · simp only [pade03Alpha, hnotle, ↓reduceIte]
    exact rat_div_lt_one_of_pos_lt (by decide +kernel) hden1
  · rw [pade03Beta_eq_polyP_div_den hx]
    exact rat_div_pos_e hP0 hden0
  · rw [pade03Beta_eq_polyP_div_den hx]
    exact rat_div_lt_one_of_pos_lt hP0 hP_lt_den

/-- **Padé `[0/3]` L-Stability & Zero-Rebound Theorem**:
    For every `x ≥ 0`, `0 < pade03Alpha x ≤ 1 / (1 + x)` (and strictly `< 1 / (1 + x)` for `x > 0`),
    proving asymptotic convergence `α(x) → 0` as `x → ∞` with zero sign-flip oscillation! -/
theorem pade03_l_stable {x : Rat} (hx : (0 : Rat) < x) :
    pade03Alpha x < 1 / (1 + x) := by
  have hnotle : ¬ (x ≤ 0) := Rat.not_le.mpr hx
  simp only [pade03Alpha, hnotle, ↓reduceIte]
  have h1x_pos : (0 : Rat) < 1 + x := rat_add_pos_of_pos_of_nonneg (by decide +kernel) (Rat.le_of_lt hx)
  have hden_gt : 1 + x < pade03Den x := by
    unfold pade03Den
    have hrem : (0 : Rat) < (x * x) / 2 + (x * x * x) / 6 :=
      rat_add_pos_of_pos_of_nonneg
        (rat_div_pos_e (rat_mul_pos_e hx hx) (by decide +kernel))
        (Rat.le_of_lt (rat_div_pos_e (rat_mul_pos_e (rat_mul_pos_e hx hx) hx) (by decide +kernel)))
    rw [Rat.add_assoc (1 + x)]
    have h := (Rat.add_lt_add_left (c := 1 + x)).mpr hrem
    rwa [Rat.add_zero] at h
  have hden_pos : (0 : Rat) < pade03Den x :=
    rat_lt_of_le_ne' (Rat.le_trans (Rat.le_of_lt h1x_pos) (Rat.le_of_lt hden_gt))
      (fun h0 => Rat.ne_of_lt h1x_pos (Rat.le_antisymm (Rat.le_of_lt h1x_pos) (h0 ▸ Rat.le_of_lt hden_gt)))
  apply rat_div_lt_div_iff_pos hden_pos h1x_pos
  rwa [Rat.one_mul, Rat.one_mul]

/-- **Padé `[0/3]` Strict Monotonicity of `α(x)`**: `0 < x < y → pade03Alpha y < pade03Alpha x`! -/
theorem pade03Alpha_strictAnti {x y : Rat} (hx : (0 : Rat) < x) (hxy : x < y) :
    pade03Alpha y < pade03Alpha x := by
  have hy : (0 : Rat) < y := rat_lt_of_le_ne' (Rat.le_trans (Rat.le_of_lt hx) (Rat.le_of_lt hxy))
    (fun h0 => Rat.ne_of_lt hx (Rat.le_antisymm (Rat.le_of_lt hx) (h0 ▸ Rat.le_of_lt hxy)))
  have hnx : ¬ (x ≤ 0) := Rat.not_le.mpr hx
  have hny : ¬ (y ≤ 0) := Rat.not_le.mpr hy
  simp only [pade03Alpha, hnx, hny, ↓reduceIte]
  have hdx0 : (0 : Rat) < pade03Den x := rat_pos_of_gt_one (pade03Den_gt_one hx)
  have hdy0 : (0 : Rat) < pade03Den y := rat_pos_of_gt_one (pade03Den_gt_one hy)
  have hsq_le : x * x ≤ y * y := by
    have h1 : x * x ≤ x * y := mul_le_mul_of_nonneg_left (α := Rat) (Rat.le_of_lt hxy) (Rat.le_of_lt hx)
    have h2 : x * y ≤ y * y := mul_le_mul_of_nonneg_right (α := Rat) (Rat.le_of_lt hxy) (Rat.le_of_lt hy)
    exact Rat.le_trans h1 h2
  have hcu_le : x * x * x ≤ y * y * y := by
    have h1 : (x * x) * x ≤ (y * y) * x := mul_le_mul_of_nonneg_right (α := Rat) hsq_le (Rat.le_of_lt hx)
    have h2 : (y * y) * x ≤ (y * y) * y := mul_le_mul_of_nonneg_left (α := Rat) (Rat.le_of_lt hxy)
      (Rat.le_of_lt (rat_mul_pos_e hy hy))
    exact Rat.le_trans h1 h2
  have hden_lt : pade03Den x < pade03Den y := by
    unfold pade03Den
    have h1 : 1 + x < 1 + y := (Rat.add_lt_add_left (c := 1)).mpr hxy
    have h2 : (x * x) / 2 ≤ (y * y) / 2 := by
      rw [Rat.div_def, Rat.div_def]
      exact mul_le_mul_of_nonneg_right (α := Rat) hsq_le (show (0 : Rat) ≤ (2 : Rat)⁻¹ by decide +kernel)
    have h3 : (x * x * x) / 6 ≤ (y * y * y) / 6 := by
      rw [Rat.div_def, Rat.div_def]
      exact mul_le_mul_of_nonneg_right (α := Rat) hcu_le (show (0 : Rat) ≤ (6 : Rat)⁻¹ by decide +kernel)
    exact rat_add_lt_add_of_lt_of_le (rat_add_lt_add_of_lt_of_le h1 h2) h3
  apply rat_div_lt_div_iff_pos hdy0 hdx0
  rwa [Rat.one_mul, Rat.one_mul]

/-- **Padé `[0/3]` Strict Monotonicity of `β(x)`**: `0 < x < y → pade03Beta y < pade03Beta x`! -/
theorem pade03Beta_strictAnti {x y : Rat} (hx : (0 : Rat) < x) (hxy : x < y) :
    pade03Beta y < pade03Beta x := by
  have hy : (0 : Rat) < y := rat_lt_of_le_ne' (Rat.le_trans (Rat.le_of_lt hx) (Rat.le_of_lt hxy))
    (fun h0 => Rat.ne_of_lt hx (Rat.le_antisymm (Rat.le_of_lt hx) (h0 ▸ Rat.le_of_lt hxy)))
  rw [pade03Beta_eq_polyP_div_den hy, pade03Beta_eq_polyP_div_den hx]
  have hdx0 : (0 : Rat) < pade03Den x := rat_pos_of_gt_one (pade03Den_gt_one hx)
  have hdy0 : (0 : Rat) < pade03Den y := rat_pos_of_gt_one (pade03Den_gt_one hy)
  apply rat_div_lt_div_iff_pos hdy0 hdx0
  rw [pade03Den_eq_one_add_mul_P x, pade03Den_eq_one_add_mul_P y]
  have hyx_pos : (0 : Rat) < y - x :=
    rat_lt_of_le_ne' (r_sub_nonneg (Rat.le_of_lt hxy)) (fun h => Rat.ne_of_lt hxy (by
      have := congrArg (· + x) h
      rw [Rat.zero_add, r_sub_add_cancel] at this; exact this))
  have hPdiff : pade03PolyP y - pade03PolyP x = (y - x) * ((1 : Rat) / 2 + (y + x) / 6) := by
    unfold pade03PolyP
    have hlin : (1 + y / 2) - (1 + x / 2) = (y - x) * ((1 : Rat) / 2) := by
      calc (1 + y / 2) - (1 + x / 2)
          = (y / 2 + 1) + (-1 + -(x / 2)) := by
              rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_comm 1 (y / 2)]
        _ = y / 2 + (1 + -1) + -(x / 2) := by
              rw [← Rat.add_assoc (y / 2 + 1) (-1) (-(x / 2)), Rat.add_assoc (y / 2) 1 (-1)]
        _ = y / 2 - x / 2 := by
              rw [Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
        _ = (y - x) * ((1 : Rat) / 2) := by
              rw [Rat.div_def y, Rat.div_def x, Rat.div_def 1, Rat.one_mul,
                  Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
    have hquad : (y * y) / 6 - (x * x) / 6 = (y - x) * ((y + x) / 6) := by
      have hdiff_sq : y * y - x * x = (y - x) * (y + x) := by
        symm
        calc (y - x) * (y + x)
            = (y * y + -(x * y)) + (y * x + -(x * x)) := by
                rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.add_mul, Rat.add_mul, Rat.neg_mul, Rat.neg_mul]
          _ = y * y + (-(y * x) + y * x) + -(x * x) := by
                rw [Rat.mul_comm x y, ← Rat.add_assoc (y * y + -(y * x)) (y * x) (-(x * x)),
                    Rat.add_assoc (y * y) (-(y * x)) (y * x)]
          _ = y * y - x * x := by
                rw [Rat.add_comm (-(y * x)) (y * x), Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
      rw [Rat.div_def (y * y), Rat.div_def (x * x), Rat.sub_eq_add_neg, ← Rat.neg_mul,
          ← Rat.add_mul, ← Rat.sub_eq_add_neg, hdiff_sq, Rat.div_def (y + x), Rat.mul_assoc]
    have hsplit : (1 + y / 2 + (y * y) / 6) - (1 + x / 2 + (x * x) / 6) =
        ((1 + y / 2) - (1 + x / 2)) + ((y * y) / 6 - (x * x) / 6) := by
      let A := 1 + y / 2; let B := (y * y) / 6; let C := 1 + x / 2; let D := (x * x) / 6
      change (A + B) - (C + D) = (A - C) + (B - D)
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc A B (-C + -D),
          ← Rat.add_assoc B (-C) (-D), Rat.add_comm B (-C), Rat.add_assoc (-C) B (-D),
          ← Rat.add_assoc A (-C) (B + -D), ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
    rw [hsplit, hlin, hquad, ← Rat.mul_add]
  have hPx_ge : 1 + x / 2 ≤ pade03PolyP x := by
    unfold pade03PolyP
    have hsq0 : (0 : Rat) ≤ (x * x) / 6 := Rat.le_of_lt (rat_div_pos_e (rat_mul_pos_e hx hx) (by decide +kernel))
    have h := (Rat.add_le_add_left (c := 1 + x / 2)).mpr hsq0
    rwa [Rat.add_zero] at h
  have hPy_ge : 1 + y / 2 ≤ pade03PolyP y := by
    unfold pade03PolyP
    have hsq0 : (0 : Rat) ≤ (y * y) / 6 := Rat.le_of_lt (rat_div_pos_e (rat_mul_pos_e hy hy) (by decide +kernel))
    have h := (Rat.add_le_add_left (c := 1 + y / 2)).mpr hsq0
    rwa [Rat.add_zero] at h
  have hProd_gt : (1 : Rat) / 2 + (y + x) / 6 < pade03PolyP x * pade03PolyP y := by
    have h1x_pos : (0 : Rat) ≤ 1 + x / 2 :=
      Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg (by decide +kernel) (Rat.le_of_lt (rat_div_pos_e hx (by decide +kernel))))
    have hPy_pos : (0 : Rat) ≤ pade03PolyP y := Rat.le_trans
      (Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg (by decide +kernel) (Rat.le_of_lt (rat_div_pos_e hy (by decide +kernel)))))
      hPy_ge
    have hm1 : (1 + x / 2) * (1 + y / 2) ≤ pade03PolyP x * pade03PolyP y :=
      Rat.le_trans (mul_le_mul_of_nonneg_left (α := Rat) hPy_ge h1x_pos)
                   (mul_le_mul_of_nonneg_right (α := Rat) hPx_ge hPy_pos)
    have hm2 : 1 + (y + x) / 2 ≤ (1 + x / 2) * (1 + y / 2) := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc]
      have hxy4 : (0 : Rat) ≤ (x / 2) * (y / 2) :=
        Rat.le_of_lt (rat_mul_pos_e (rat_div_pos_e hx (by decide +kernel)) (rat_div_pos_e hy (by decide +kernel)))
      have hsum_half : 1 + x / 2 + y / 2 = 1 + (y + x) / 2 := by
        rw [Rat.add_assoc 1 (x / 2) (y / 2), Rat.add_comm (x / 2) (y / 2),
            Rat.div_def y, Rat.div_def x, ← Rat.add_mul, ← Rat.div_def]
      rw [hsum_half]
      have h := (Rat.add_le_add_left (c := 1 + (y + x) / 2)).mpr hxy4
      rwa [Rat.add_zero] at h
    have hlt_lin : (1 : Rat) / 2 + (y + x) / 6 < 1 + (y + x) / 2 := by
      have h12 : ((1 : Rat) / 2 : Rat) < 1 := by decide +kernel
      have h62 : (y + x) / 6 ≤ (y + x) / 2 := by
        rw [Rat.div_def, Rat.div_def]
        exact mul_le_mul_of_nonneg_left (α := Rat) (show ((6 : Rat)⁻¹ : Rat) ≤ (2 : Rat)⁻¹ by decide +kernel)
          (Rat.le_of_lt (rat_add_pos_of_pos_of_nonneg hy (Rat.le_of_lt hx)))
      exact rat_add_lt_add_of_lt_of_le h12 h62
    exact rat_lt_of_le_ne' (Rat.le_trans (Rat.le_of_lt hlt_lin) (Rat.le_trans hm2 hm1))
      (fun heq => Rat.ne_of_lt hlt_lin (Rat.le_antisymm (Rat.le_of_lt hlt_lin) (heq ▸ Rat.le_trans hm2 hm1)))
  have hmul_lt : pade03PolyP y - pade03PolyP x < (y - x) * (pade03PolyP x * pade03PolyP y) := by
    rw [hPdiff]
    have hd_pos : (0 : Rat) < (y - x) * (pade03PolyP x * pade03PolyP y - ((1 : Rat) / 2 + (y + x) / 6)) :=
      rat_mul_pos_e hyx_pos (rat_lt_of_le_ne' (r_sub_nonneg (Rat.le_of_lt hProd_gt))
        (fun h => Rat.ne_of_lt hProd_gt (by
          have := congrArg (· + ((1 : Rat) / 2 + (y + x) / 6)) h
          rw [Rat.zero_add, r_sub_add_cancel] at this; exact this)))
    rw [Rat.sub_eq_add_neg (pade03PolyP x * pade03PolyP y), Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg] at hd_pos
    have h := (Rat.add_lt_add_left (c := (y - x) * ((1 : Rat) / 2 + (y + x) / 6))).mpr hd_pos
    rwa [Rat.add_zero, Rat.add_comm ((y - x) * _), r_sub_add_cancel] at h
  have hadd1 := (Rat.add_lt_add_left (c := pade03PolyP x + x * (pade03PolyP x * pade03PolyP y))).mpr hmul_lt
  have hlhs : (pade03PolyP x + x * (pade03PolyP x * pade03PolyP y)) + (pade03PolyP y - pade03PolyP x) =
      pade03PolyP y * (1 + x * pade03PolyP x) := by
    let Px := pade03PolyP x; let Py := pade03PolyP y
    calc (Px + x * (Px * Py)) + (Py - Px)
        = x * (Px * Py) + (Py - Px + Px) := by
            rw [Rat.add_comm Px (x * _), Rat.add_assoc, Rat.add_comm (Py - Px) Px]
      _ = Py * 1 + Py * (x * Px) := by
            rw [r_sub_add_cancel, Rat.mul_one, Rat.add_comm (x * (Px * Py)) Py,
                ← Rat.mul_assoc x Px Py, Rat.mul_comm (x * Px) Py]
      _ = Py * (1 + x * Px) := (Rat.mul_add Py 1 (x * Px)).symm
  have hrhs : (pade03PolyP x + x * (pade03PolyP x * pade03PolyP y)) + (y - x) * (pade03PolyP x * pade03PolyP y) =
      pade03PolyP x * (1 + y * pade03PolyP y) := by
    let Px := pade03PolyP x; let Py := pade03PolyP y
    calc (Px + x * (Px * Py)) + (y - x) * (Px * Py)
        = Px * 1 + (y - x + x) * (Px * Py) := by
            rw [Rat.mul_one, Rat.add_assoc, ← Rat.add_mul x (y - x), Rat.add_comm x (y - x)]
      _ = Px * 1 + Px * (y * Py) := by
            rw [r_sub_add_cancel, ← Rat.mul_assoc y Px Py, Rat.mul_comm y Px, Rat.mul_assoc]
      _ = Px * (1 + y * Py) := (Rat.mul_add Px 1 (y * Py)).symm
  rwa [hlhs, hrhs] at hadd1

/-! ### N1 `normalizeMatches` Exact Preservation, Unity Saturation & Locus Invariance Theorems -/

theorem normalizeMatches_loci_eq {Locus : Type} (ms : List (MatchReport Locus)) :
    (normalizeMatches ms).map (·.hitLocus) = ms.map (·.hitLocus) := by
  unfold normalizeMatches
  dsimp only
  split
  · rw [List.map_map]; rfl
  · rw [List.map_map, List.map_map]; rfl

theorem normalizeMatches_eq_self {Locus : Type} (ms : List (MatchReport Locus))
    (hnn : ∀ r ∈ ms, (0 : Rat) ≤ r.gain)
    (hsum : sumList (ms.map (·.gain)) ≤ 1) :
    normalizeMatches ms = ms := by
  unfold normalizeMatches
  have hcl : ms.map (fun r => { r with gain := clampNonneg r.gain }) = ms := by
    induction ms with
    | nil => rfl
    | cons r rs ih =>
      have hr0 : (0 : Rat) ≤ r.gain := hnn r (List.Mem.head _)
      have hrc : clampNonneg r.gain = r.gain := by
        unfold clampNonneg
        have hnotlt : ¬ (r.gain < 0) := Rat.not_lt.mpr hr0
        simp [hnotlt]
      simp only [List.map_cons, hrc]
      congr 1
      exact ih (fun x hx => hnn x (List.Mem.tail _ hx))
        (by
          simp only [List.map_cons, sumList] at hsum
          have h1 : (0 : Rat) + sumList (rs.map (·.gain)) ≤ r.gain + sumList (rs.map (·.gain)) := by
            rw [Rat.add_comm 0, Rat.add_comm r.gain]
            exact (Rat.add_le_add_left (c := sumList (rs.map (·.gain)))).mpr hr0
          rw [Rat.zero_add] at h1
          exact Rat.le_trans h1 hsum)
  dsimp only
  simp only [hcl, hsum, ↓reduceIte]

theorem normalizeMatches_sum_eq_one_of_gt_one {Locus : Type} (ms : List (MatchReport Locus))
    (hgt : (1 : Rat) < sumList ((ms.map (fun r => { r with gain := clampNonneg r.gain })).map (·.gain))) :
    sumList ((normalizeMatches ms).map (·.gain)) = 1 := by
  unfold normalizeMatches
  dsimp only
  let nonneg := ms.map (fun r => { r with gain := clampNonneg r.gain })
  let total := sumList (nonneg.map (·.gain))
  have hnotle : ¬ (total ≤ 1) := Rat.not_le.mpr hgt
  have hne0 : total ≠ 0 := fun h0 => hnotle (by rw [h0]; decide +kernel)
  change sumList ((if total ≤ 1 then nonneg else nonneg.map (fun r => { r with gain := r.gain / total })).map (·.gain)) = 1
  simp only [hnotle, ↓reduceIte]
  have hmap : ∀ (xs : List (MatchReport Locus)),
      (xs.map (fun r => { r with gain := r.gain / total })).map (·.gain) =
      (xs.map (·.gain)).map (fun g => g * total⁻¹) := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons]; rw [ih, Rat.div_def]
  rw [hmap nonneg]
  have hsm := sumList_map_mul (α := Rat) (nonneg.map (·.gain)) total⁻¹
  change sumList ((nonneg.map (·.gain)).map (fun g => g * total⁻¹)) = total * total⁻¹ at hsm
  rw [hsm, Rat.mul_inv_cancel total hne0]

/-! ### Universal Zero-Held Exact Conservation at `.finished`, Terminal No-Ops, Zero-Callback Creation & `ChannelIdInv` -/

/-- **Theorem (`engine_finished_zero_held`)**:
    Whenever an active Run transitions to `.finished` via `vrCheckTerminationAndFlush`,
    **`held = 0` AND `inflow + convIn = absorbed + unhandled + convOut` on EVERY measure `m`!** -/
theorem engine_finished_zero_held {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (hwas : vr.run.status = .active)
    (hfin : (vrCheckTerminationAndFlush adp vr).run.status = .finished) :
    ∀ m : Fin nM,
      ((vrCheckTerminationAndFlush adp vr).run.ledger m).held = 0 ∧
      ((vrCheckTerminationAndFlush adp vr).run.ledger m).inflow +
        ((vrCheckTerminationAndFlush adp vr).run.ledger m).convIn =
      ((vrCheckTerminationAndFlush adp vr).run.ledger m).absorbed +
        ((vrCheckTerminationAndFlush adp vr).run.ledger m).unhandled +
        ((vrCheckTerminationAndFlush adp vr).run.ledger m).convOut := by
  let res := vrCheckTerminationAndFlush adp vr
  have hInv := res.inv
  unfold vrCheckTerminationAndFlush at hfin
  dsimp only at hfin
  split at hfin
  · rw [hwas] at hfin; cases hfin
  · rename_i hcond
    have hnoOut : vr.run.outChannels.any (fun c => !c.closed) = false := by
      cases h1 : vr.run.outChannels.any (fun c => !c.closed)
      · rfl
      · simp [h1] at hcond
    have hnoInt : vr.run.intBufs.any (fun b => decide (b.q > 0)) = false := by
      cases h1 : vr.run.intBufs.any (fun b => decide (b.q > 0))
      · rfl
      · simp [h1] at hcond
    have hnoPend : (!vr.run.pendingTokens.isEmpty) = false := by
      cases h1 : vr.run.pendingTokens.isEmpty
      · simp [h1] at hcond
      · rfl
    have hpendNil : vr.run.pendingTokens = [] :=
      List.isEmpty_iff.mp (by cases h1 : vr.run.pendingTokens.isEmpty <;> simp_all)
    have hnc : vr.run.status ≠ .cancelled := by rw [hwas]; decide
    -- Every `vr.run.outChannels` is closed, hence has `q = 0` by `ClosedOutZeroQ`!
    have houtZero : ∀ c ∈ vr.run.outChannels, c.q = 0 := by
      intro c hc
      have hm := List.any_eq_false.mp hnoOut c hc
      have hcl : c.closed = true := by cases hcc : c.closed <;> simp_all
      exact vr.inv.2.2.2 hnc c hc hcl
    -- Every `vr.run.intBufs` has `¬(b.q > 0)` and `0 ≤ b.q`, hence `b.q = 0`!
    have hintZero : ∀ b ∈ vr.run.intBufs, b.q = 0 := by
      intro b hb
      have hm := List.any_eq_false.mp hnoInt b hb
      have hnotgt : ¬ (b.q > 0) := fun hgt => hm (decide_eq_true hgt)
      exact Rat.le_antisymm (Rat.not_lt.mp hnotgt) (vr.inv.2.2.1.2.1 b hb)
    -- Folding dead-state flush sets `nodeAcc v = 0` for all `v ∈ l`, preserving `intBufs`, `outChannels`, `pendingTokens`!
    let flushStep (cur : VerifiedRun cg W Locus) (v : Fin nCV) : VerifiedRun cg W Locus :=
      let a := cur.run.nodeAcc v
      if a > 0 then vrLeakNode adp cur v a 0 false else cur
    have hflushOne : ∀ (cur : VerifiedRun cg W Locus) (v : Fin nCV),
        (flushStep cur v).run.nodeAcc v = 0 ∧
        (∀ u : Fin nCV, u ≠ v → (flushStep cur v).run.nodeAcc u = cur.run.nodeAcc u) ∧
        (flushStep cur v).run.intBufs = cur.run.intBufs ∧
        (flushStep cur v).run.outChannels = cur.run.outChannels ∧
        (flushStep cur v).run.pendingTokens = cur.run.pendingTokens := by
      intro cur v
      dsimp only [flushStep]
      split
      · rename_i hgt
        have hclamp_self : fclamp (cur.run.nodeAcc v) 0 (cur.run.nodeAcc v) = cur.run.nodeAcc v :=
          fclamp_eq_self (α := Rat) (Rat.le_of_lt hgt) Rat.le_refl
        have hnotle : ¬ (fclamp (cur.run.nodeAcc v) 0 (cur.run.nodeAcc v) ≤ 0) := by
          rw [hclamp_self]; exact Rat.not_le.mpr hgt
        have hleak_run :
            (vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false).run.nodeAcc =
              (fun u => if u = v then cur.run.nodeAcc u + (-(fclamp (cur.run.nodeAcc v) 0 (cur.run.nodeAcc v))) else cur.run.nodeAcc u) ∧
            (vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false).run.intBufs = cur.run.intBufs ∧
            (vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false).run.outChannels = cur.run.outChannels ∧
            (vrLeakNode adp cur v (cur.run.nodeAcc v) 0 false).run.pendingTokens = cur.run.pendingTokens := by
          unfold vrLeakNode; dsimp only; split
          · rename_i hbad; exact False.elim (hnotle hbad)
          · exact ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨?_, ?_, hleak_run.2.1, hleak_run.2.2.1, hleak_run.2.2.2⟩
        · rw [hleak_run.1]; simp [hclamp_self, Rat.add_neg_cancel]
        · intro u hu; rw [hleak_run.1]; simp [hu]
      · rename_i hnotgt
        have h0 : cur.run.nodeAcc v = 0 := Rat.le_antisymm (Rat.not_lt.mp hnotgt) (cur.inv.2.2.1.1 v)
        exact ⟨h0, fun _ _ => rfl, rfl, rfl, rfl⟩
    have hflushAll :
        (∀ v : Fin nCV, ((List.finRange nCV).foldl flushStep vr).run.nodeAcc v = 0) ∧
        ((List.finRange nCV).foldl flushStep vr).run.intBufs = vr.run.intBufs ∧
        ((List.finRange nCV).foldl flushStep vr).run.outChannels = vr.run.outChannels ∧
        ((List.finRange nCV).foldl flushStep vr).run.pendingTokens = vr.run.pendingTokens := by
      have hgen : ∀ (l : List (Fin nCV)) (cur : VerifiedRun cg W Locus),
          (∀ u : Fin nCV, (u ∈ l → (l.foldl flushStep cur).run.nodeAcc u = 0) ∧
                          (u ∉ l → (l.foldl flushStep cur).run.nodeAcc u = cur.run.nodeAcc u)) ∧
          (l.foldl flushStep cur).run.intBufs = cur.run.intBufs ∧
          (l.foldl flushStep cur).run.outChannels = cur.run.outChannels ∧
          (l.foldl flushStep cur).run.pendingTokens = cur.run.pendingTokens := by
        intro l; induction l with
        | nil =>
          intro cur
          exact ⟨fun _ => ⟨(fun h => by cases h), fun _ => rfl⟩, rfl, rfl, rfl⟩
        | cons v vs ih =>
          intro cur
          simp only [List.foldl_cons]
          have h1 := hflushOne cur v
          have h2 := ih (flushStep cur v)
          refine ⟨?_, h2.2.1.trans h1.2.2.1, h2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.trans h1.2.2.2.2⟩
          intro u
          refine ⟨?_, ?_⟩
          · intro hu
            rw [List.mem_cons] at hu
            cases hu with
            | inl heq =>
              by_cases hm : u ∈ vs
              · exact (h2.1 u).1 hm
              · rw [(h2.1 u).2 hm, heq]; exact h1.1
            | inr hm => exact (h2.1 u).1 hm
          · intro hunot
            have huv : u ≠ v := fun he => hunot (he ▸ List.Mem.head _)
            have hunvs : u ∉ vs := fun hm => hunot (List.Mem.tail _ hm)
            rw [(h2.1 u).2 hunvs, h1.2.1 u huv]
      have hf := hgen (List.finRange nCV) vr
      exact ⟨fun v => (hf.1 v).1 (List.mem_finRange v), hf.2.1, hf.2.2.1, hf.2.2.2⟩
    intro m
    have hphys0 : physicalHeld cg res.run m = 0 := by
      dsimp only [res, vrCheckTerminationAndFlush]
      simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
      change physicalHeld cg { ((List.finRange nCV).foldl flushStep vr).run with status := .finished } m = 0
      unfold physicalHeld
      dsimp only
      rw [hflushAll.2.1, hflushAll.2.2.1, hflushAll.2.2.2, hpendNil]
      have hN0 : sumNodesAcc cg ((List.finRange nCV).foldl flushStep vr).run.nodeAcc m = 0 := by
        unfold sumNodesAcc
        have hz : ∀ (l : List (Fin nCV)),
            l.foldl (fun acc v => if (cg.nodes v).measure = m then acc + ((List.finRange nCV).foldl flushStep vr).run.nodeAcc v else acc) 0 = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons v vs ih =>
            simp only [List.foldl_cons, hflushAll.1 v, Rat.add_zero]
            split <;> exact ih
        exact hz (List.finRange nCV)
      have hI0 : sumIntBufs vr.run.intBufs m = 0 := by
        unfold sumIntBufs
        have hz : ∀ (bs : List (IntBuf nM nCV Locus)), (∀ b ∈ bs, b.q = 0) →
            bs.foldl (fun acc b => if b.measureId = m then acc + b.q else acc) 0 = 0 := by
          intro bs; induction bs with
          | nil => intro _; rfl
          | cons b bs ih =>
            intro hbs; simp only [List.foldl_cons, hbs b (List.Mem.head _), Rat.add_zero]
            split <;> exact ih (fun x hx => hbs x (List.Mem.tail _ hx))
        exact hz vr.run.intBufs hintZero
      have hO0 : sumOutBufs vr.run.outChannels m = 0 := by
        unfold sumOutBufs
        have hz : ∀ (cs : List (OutChState nM nC nCV Locus)), (∀ c ∈ cs, c.q = 0) →
            cs.foldl (fun acc c => if c.measureId = m then acc + c.q else acc) 0 = 0 := by
          intro cs; induction cs with
          | nil => intro _; rfl
          | cons c cs ih =>
            intro hcs; simp only [List.foldl_cons, hcs c (List.Mem.head _), Rat.add_zero]
            split <;> exact ih (fun x hx => hcs x (List.Mem.tail _ hx))
        exact hz vr.run.outChannels houtZero
      have hT0 : sumTokens ([] : List (Token nM nCV Locus)) m = 0 := rfl
      rw [hN0, hI0, hO0, hT0]
      decide +kernel
    have hheld0 : (res.run.ledger m).held = 0 := by
      rw [← hInv.2.1 m]; exact hphys0
    have hbal := hInv.1 m
    unfold LedgerBalanced at hbal
    change (res.run.ledger m).inflow + (res.run.ledger m).convIn =
           (((res.run.ledger m).absorbed + (res.run.ledger m).held) + (res.run.ledger m).unhandled) +
           (res.run.ledger m).convOut at hbal
    rw [hheld0, Rat.add_zero] at hbal
    exact ⟨hheld0, hbal⟩

private theorem vrSettleOutChAt_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus)
    (cid : Nat) (dt0 : Rat) (fc wz : Bool) (crd : Rat) (coo : Bool) :
    (vrSettleOutChAt adp cur cid dt0 fc wz crd coo).run.status = cur.run.status := by
  unfold vrSettleOutChAt; split <;> rfl

private theorem vrLeakNode_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (v : Fin nCV) (d dt0 : Rat) (ic : Bool) :
    (vrLeakNode adp cur v d dt0 ic).run.status = cur.run.status := by
  unfold vrLeakNode; dsimp only; split <;> rfl

private theorem vrFireWhileReady_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (v : Fin nCV) (th rdt : Rat) (cur : VerifiedRun cg W Locus) (fl : Nat) :
    (vrFireWhileReady adp v th rdt cur fl).1.run.status = cur.run.status := by
  induction fl generalizing cur with
  | zero => rfl
  | succ fl ih =>
    unfold vrFireWhileReady; split
    · rw [ih]; rfl
    · rfl

private theorem vrConvertHeadHop_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (e : ConvEdge nM Rat) (dt0 : Rat) (ht) :
    (vrConvertHeadHop adp cur e dt0 ht).run.status = cur.run.status := by
  unfold vrConvertHeadHop; split
  · rename_i hnil; rcases ht with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
  · rfl

private theorem vrConvertHeadAlong_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (rt : List (ConvEdge nM Rat)) (cur : VerifiedRun cg W Locus) (dt0 : Rat) :
    (vrConvertHeadAlong adp cur rt dt0).run.status = cur.run.status := by
  induction rt generalizing cur with
  | nil => rfl
  | cons e es ih =>
    unfold vrConvertHeadAlong; split
    · rfl
    · dsimp only; split
      · rw [ih]; exact vrConvertHeadHop_status adp cur e dt0 _
      · rfl

private theorem vrAccumulateHeadToNode_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (dm : DecayModel) (cur : VerifiedRun cg W Locus) (gm : Rat) (ht) :
    (vrAccumulateHeadToNode adp dm cur gm ht).run.status = cur.run.status := by
  unfold vrAccumulateHeadToNode; split
  · rename_i hnil; rcases ht with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
  · rfl

private theorem vrRouteHeadInternal_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt0 qe : Rat) (ht) :
    (vrRouteHeadInternal adp cur dt0 qe ht).run.status = cur.run.status := by
  unfold vrRouteHeadInternal; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · dsimp only; split <;> rfl

private theorem vrFeedHeadToOutCh_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (ht)
    (cid0 : Fin nC) (ps : List Rat) (tb : Bandwidth Rat) (ii oi : Nat) (tdt : Rat) :
    (vrFeedHeadToOutCh adp cur ht cid0 ps tb ii oi tdt).1.run.status = cur.run.status := by
  unfold vrFeedHeadToOutCh; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · dsimp only; split <;> rfl

private theorem vrSplitHeadToken_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (cur : VerifiedRun cg W Locus) (a1 t0 r2 : Rat) (ht) :
    (vrSplitHeadToken cur a1 t0 r2 ht).run.status = cur.run.status := by
  unfold vrSplitHeadToken; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · rfl

private theorem vrDecaySingleLifNode_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (cur : VerifiedRun cg W Locus)
    (v : Fin nCV) (th gm t0 tdt : Rat) :
    (vrDecaySingleLifNode adp cfg cur v th gm t0 tdt).run.status = cur.run.status := by
  unfold vrDecaySingleLifNode; dsimp only; split
  · rfl
  · split
    · exact vrLeakNode_status adp _ _ _ _ _
    · rfl

private theorem vrResolveCascade_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (fl : Nat) (cur : VerifiedRun cg W Locus) (tdt : Rat) :
    (vrResolveCascade clex adp cfg cur tdt fl).1.run.status = cur.run.status := by
  induction fl using Nat.strongRecOn generalizing cur with
  | ind fl ih =>
    cases fl with
    | zero => unfold vrResolveCascade; rfl
    | succ fl' =>
      unfold vrResolveCascade
      split
      · dsimp only
        split
        · rfl
        · split
          · split
            · rw [ih fl' (Nat.lt_succ_self _)]; rfl
            · rfl
          · rfl
      · dsimp only
        split
        · split
          · rw [ih fl' (Nat.lt_succ_self _)]; exact vrConvertHeadAlong_status adp _ cur _
          · rw [ih fl' (Nat.lt_succ_self _)]
        · split
          · rw [ih fl' (Nat.lt_succ_self _)]; exact vrRouteHeadInternal_status adp cur _ _ _
          · cases cfg.stepMode with
            | fixed =>
              rw [ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)), vrFireWhileReady_status]
              exact vrAccumulateHeadToNode_status adp cfg.decayModel cur _ _
            | exactSubstep =>
              have hite : ∀ {α : Type} (P : α → Prop) (c : Prop) [Decidable c] (a b : α),
                  P a → P b → P (if c then a else b) := by
                intro α P c _ a b ha hb; by_cases hc : c <;> simp [hc, ha, hb]
              dsimp only
              apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.status = cur.run.status)
              · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => x.1.run.status = cur.run.status)
                · split
                  · rw [ih fl' (Nat.lt_succ_self _), vrDecaySingleLifNode_status, vrSplitHeadToken_status]
                  · split
                    · rw [ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)), vrFireWhileReady_status,
                          vrAccumulateHeadToNode_status, vrDecaySingleLifNode_status, vrSplitHeadToken_status]
                    · rw [ih fl' (Nat.lt_succ_self _), vrDecaySingleLifNode_status, vrSplitHeadToken_status]
                · split
                  · rw [ih fl' (Nat.lt_succ_self _), vrDecaySingleLifNode_status]
                  · split
                    · rw [ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)), vrFireWhileReady_status,
                          vrAccumulateHeadToNode_status, vrDecaySingleLifNode_status]
                    · rw [ih fl' (Nat.lt_succ_self _), vrDecaySingleLifNode_status]
              · rw [ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)), vrFireWhileReady_status,
                    vrAccumulateHeadToNode_status]
          · split
            · rw [ih fl' (Nat.lt_succ_self _)]
            · rw [ih fl' (Nat.lt_succ_self _)]; exact vrFeedHeadToOutCh_status adp cur _ _ _ _ _ _ _

private theorem vrRunStage2Wave_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (wf : Nat) (cur : VerifiedRun cg W Locus) (tdt : Rat) (se : List Nat) (fl : Nat) :
    (vrRunStage2Wave clex adp cfg cur tdt se fl wf).1.run.status = cur.run.status := by
  induction wf generalizing cur se fl with
  | zero => rfl
  | succ wf ih =>
    unfold vrRunStage2Wave; split
    · rfl
    · cases cur.run.intBufs.find? _ with
      | some ib =>
        dsimp only; rw [ih, vrResolveCascade_status]; rfl
      | none =>
        cases cur.run.outChannels.find? _ with
        | some ch =>
          dsimp only; rw [ih, vrResolveCascade_status]
          split <;> exact vrSettleOutChAt_status adp cur _ _ _ _ _ _
        | none =>
          cases cur.run.outChannels.find? _ with
          | some ch =>
            dsimp only; rw [ih, vrResolveCascade_status, vrSettleOutChAt_status]
          | none => rfl

private theorem vrEnsureInEntriesOpened_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    (vrEnsureInEntriesOpened adp vr).run.status = vr.run.status := by
  unfold vrEnsureInEntriesOpened; split <;> rfl

private theorem vrResetTickFlags_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (dt : Rat) :
    (vrResetTickFlags vr dt).run.status = vr.run.status := rfl

private theorem vrWakeInChannels_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) :
    (vrWakeInChannels adp cur).run.status = cur.run.status := by
  unfold vrWakeInChannels
  dsimp only
  generalize (cur.run.inChannels.filterMap (fun c => if (!c.closed && c.woken) = true then some c.channelId else none)) = ids
  induction ids generalizing cur with
  | nil => rfl
  | cons cid ids ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases cur.run.inChannels.find? _ <;> rfl

private theorem vrStepInChannels_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt0 : Rat) :
    (vrStepInChannels adp cur dt0).run.status = cur.run.status := by
  unfold vrStepInChannels
  dsimp only
  generalize (cur.run.inChannels.filterMap (fun c => if (!c.closed) = true then some c.channelId else none)) = ids
  induction ids generalizing cur with
  | nil => rfl
  | cons cid ids ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases cur.run.inChannels.find? _ with
    | none => rfl
    | some ch =>
      have hdite : ∀ (p : Prop) [Decidable p] (c2 : VerifiedRun cg W Locus)
          (tn : Fin nCV) (m0 : Fin nM) (sup : Rat) (loc : Locus) (ic : Bool) (sk : StreamKey) (dt1 : Rat)
          (hfn : p → (0 : Rat) ≤ sup),
          (if h : p then vrInflow c2 tn m0 sup loc ic sk dt1 (hfn h) else c2).run.status = c2.run.status := by
        intros; split <;> rfl
      dsimp only
      rw [hdite]

private theorem vrDecayAllNodes_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (cur : VerifiedRun cg W Locus) (dt0 : Rat) (ou : Bool) :
    (vrDecayAllNodes adp cfg cur dt0 ou).run.status = cur.run.status := by
  unfold vrDecayAllNodes; split
  · rfl
  · dsimp only
    generalize ((cur.run.inChannels.any (fun c => !c.closed)) ||
      (cur.run.intBufs.any (fun b => decide (b.q > 0))) ||
      (!cur.run.pendingTokens.isEmpty) ||
      (cur.run.outChannels.any (fun c => !c.closed && decide (c.q > 0)))) = ul
    generalize List.finRange nCV = vs
    induction vs generalizing cur with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.foldl_cons]; rw [ih]
      generalize (if ou then clampNonneg (dt0 - cur.run.nodeDecayedDt v) else dt0) = effDt
      split
      · rfl
      · cases cg.nodes v with
        | router _ => rfl
        | worldOut _ _ _ _ _ _ => rfl
        | lif _ th gm =>
          by_cases hcond : gm > 0 ∧ cur.run.nodeAcc v > 0 ∧ cur.run.nodeAcc v < th
          · simp only [hcond]
            exact vrLeakNode_status adp cur v _ _ true
          · simp only [hcond, ↓reduceIte]

private theorem foldSettleOutCh_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (ids : List Nat) (cur : VerifiedRun cg W Locus)
    (dt0 : Rat) (fc wz : Bool) (crd : Rat) :
    (ids.foldl (fun c1 cid => vrSettleOutChAt adp c1 cid dt0 fc wz crd) cur).run.status = cur.run.status := by
  induction ids generalizing cur with
  | nil => rfl
  | cons cid ids ih =>
    simp only [List.foldl_cons]; rw [ih, vrSettleOutChAt_status]

private theorem vrCloseDrainedChannels_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt0 : Rat) :
    (vrCloseDrainedChannels adp cur dt0).run.status = cur.run.status := by
  unfold vrCloseDrainedChannels; dsimp only
  exact foldSettleOutCh_status adp _ cur 0 true false 0

private theorem vrWakeOutChannels_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt : Rat) :
    (vrWakeOutChannels adp cur dt).run.status = cur.run.status :=
  foldSettleOutCh_status adp _ cur 0 false true dt

private theorem vrEmitMaxActDiag_status {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (se : List Nat) (ff : Nat) (vraw : VerifiedRun cg W Locus) :
    (vrEmitMaxActDiag adp se ff vraw).run.status = vraw.run.status := by
  unfold vrEmitMaxActDiag; dsimp only; split <;> rfl

private theorem stepRunStage0_status {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus) (dt : Rat) :
    (stepRunStage0 clex adp cfg vr dt).1.run.status = vr.run.status := by
  unfold stepRunStage0
  rw [vrResolveCascade_status, vrWakeOutChannels_status, vrWakeInChannels_status,
      vrResetTickFlags_status, vrEnsureInEntriesOpened_status]

private theorem stepRunStage1_status {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig) (p0 : VerifiedRun cg W Locus × Nat) (dt : Rat) :
    (stepRunStage1 clex adp cfg p0 dt).1.run.status = p0.1.run.status := by
  unfold stepRunStage1
  cases cfg.stepMode with
  | fixed =>
    rw [vrResolveCascade_status, vrDecayAllNodes_status, vrStepInChannels_status]
  | exactSubstep =>
    rw [vrResolveCascade_status, vrStepInChannels_status]

private theorem stepRunStage2_status {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig) (p1 : VerifiedRun cg W Locus × Nat) (dt : Rat) :
    (stepRunStage2 clex adp cfg p1 dt).run.status = p1.1.run.status := by
  unfold stepRunStage2
  dsimp only
  rw [vrEmitMaxActDiag_status]
  cases cfg.stepMode with
  | fixed =>
    rw [vrResolveCascade_status, vrRunStage2Wave_status]
  | exactSubstep =>
    rw [vrDecayAllNodes_status, vrResolveCascade_status, vrRunStage2Wave_status]

/-- **Theorem (`engine_stepRunCore_finished_exact_conservation`)**:
    Whenever `stepRunCore` transitions an active Run to `.finished`,
    ALL boundary channels (`IN`, `OUT`, `OUT(NONE)`) are closed, `held = 0`,
    and `inflow + convIn = absorbed + unhandled + convOut` holds identically on EVERY measure! -/
theorem engine_stepRunCore_finished_exact_conservation
    {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat)
    (hact : vr.run.status = .active)
    (hfin : (stepRunCore clex cg adp cfg vr dTau).run.status = .finished) :
    let res := stepRunCore clex cg adp cfg vr dTau
    AllBoundaryClosed res.run ∧
    ∀ m : Fin nM,
      (res.run.ledger m).held = 0 ∧
      (res.run.ledger m).inflow + (res.run.ledger m).convIn =
        (res.run.ledger m).absorbed + (res.run.ledger m).unhandled + (res.run.ledger m).convOut := by
  dsimp only
  unfold stepRunCore at hfin ⊢
  have hne : ¬ (vr.run.status ≠ .active) := fun h => h hact
  simp only [hne, ↓reduceIte] at hfin ⊢
  let dt := clampNonneg dTau
  let vr7 := vrCloseDrainedChannels adp
    (stepRunStage2 clex adp cfg (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr dt) dt) dt) dt
  have h7 : vr7.run.status = .active := by
    dsimp only [vr7]
    rw [vrCloseDrainedChannels_status, stepRunStage2_status, stepRunStage1_status, stepRunStage0_status, hact]
  exact ⟨engine_finished_all_closed adp vr7 h7 hfin, engine_finished_zero_held adp vr7 h7 hfin⟩

/-- **Theorem (`engine_terminal_state_rejects_invalid_state`, SPEC-3)**:
    Once a Run reaches `.finished` or `.cancelled` (`vr.run.status ≠ .active`),
    the status-checked C11 API mirrors `stepRunChecked` (for valid `0 ≤ dTau`), `cancelRunChecked`,
    and `wakeChannelChecked` (for non-zero `cid ≠ 0`) ALL reject the call with `.error .invalidState`
    (`OGMR_STATUS_INVALID_STATE`, firing zero Adapter callbacks), while total internal cores guard safely! -/
theorem engine_terminal_state_rejects_invalid_state {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (hterm : vr.run.status ≠ .active)
    (dTau : Rat) (hd : 0 ≤ dTau) (cid : Nat) (hcid : cid ≠ 0) :
    stepRunChecked clex cg adp cfg vr dTau = .error .invalidState ∧
    cancelRunChecked cg adp vr = .error .invalidState ∧
    wakeChannelChecked vr cid = .error .invalidState ∧
    stepRunCore clex cg adp cfg vr dTau = vr ∧
    wakeChannelCore vr cid = vr ∧
    cancelRunCore cg adp vr = vr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stepRunChecked; simp [Rat.not_lt.mpr hd, hterm]
  · unfold cancelRunChecked; simp [hterm]
  · unfold wakeChannelChecked; simp [hcid, hterm]
  · unfold stepRunCore; simp [hterm]
  · unfold wakeChannelCore; simp [hterm]
  · unfold cancelRunCore; simp [hterm]

/-- **Theorem (`engine_createRunCore_zero_callbacks`)**:
    `createRunCore` executes ZERO Adapter callbacks (does not even take an `Adapter`!),
    preserving `world = w0`, initializing `nextChannelId = 1`, `status = .active`, and `zeroLedger`! -/
theorem engine_createRunCore_zero_callbacks {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (w0 : W) (initLocus : Locus) (tag : Nat := 0) :
    let vr0 := createRunCore cg w0 initLocus tag
    vr0.world = w0 ∧
    vr0.run.status = .active ∧
    vr0.run.inEntriesOpened = false ∧
    vr0.run.nextChannelId = 1 ∧
    vr0.run.sourceTag = tag ∧
    (∀ m : Fin nM, vr0.run.ledger m = zeroLedger) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **Theorem (`engine_unhandled_unrefusable_firewall`)**:
    Terminal `OUT(NONE)` channels (`emitUnhandled`) are **100% unrefusable**:
    regardless of what raw `effectiveB`, `amount`, `newLocus`, `matchList`, or `shouldClose` an
    adversarial Adapter returns on `openChannel` or `stepChannel` for `conceptId = none`,
    the returned `nextChannelId` and `UnhandledChState` list depend ONLY on `(nextId, chs, m, amt, locus, persistKey)`! -/
theorem engine_unhandled_unrefusable_firewall {nM nC : Nat} {W1 W2 Locus : Type}
    (adp1 : Adapter nM nC W1 Locus) (w1 : W1)
    (adp2 : Adapter nM nC W2 Locus) (w2 : W2)
    (nextId : Nat) (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dTau amt : Rat) (locus : Locus)
    (persistKey : Option UnhandledKey) (srcTag : Nat := 0) :
    (emitUnhandled adp1 w1 nextId chs m dTau amt locus persistKey srcTag).2 =
    (emitUnhandled adp2 w2 nextId chs m dTau amt locus persistKey srcTag).2 := by
  unfold emitUnhandled
  split
  · rfl
  · cases persistKey with
    | none => rfl
    | some key =>
      dsimp only; split
      · rfl
      · rfl

/-- **Theorem (`ChannelIdInv`)**:
    1-based monotonic, collision-free `OgmrChannelId` invariant across `inChannels`, `outChannels`, and `unhandledChs`! -/
def allRunChannelIds {nM nC nCV : Nat} {Locus : Type} (r : RunState nM nC nCV Locus) : List Nat :=
  (r.inChannels.map InChState.channelId) ++
  (r.outChannels.map OutChState.channelId) ++
  (r.unhandledChs.map UnhandledChState.channelId)

def ChannelIdInv {nM nC nCV : Nat} {Locus : Type} (r : RunState nM nC nCV Locus) : Prop :=
  1 ≤ r.nextChannelId ∧
  (∀ cid ∈ allRunChannelIds r, 1 ≤ cid ∧ cid < r.nextChannelId) ∧
  (allRunChannelIds r).Nodup

theorem engine_createRunCore_channelIdInv {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (w0 : W) (initLocus : Locus) (tag : Nat := 0) :
    ChannelIdInv (createRunCore cg w0 initLocus tag).run := by
  refine ⟨Nat.le_refl 1, ?_, List.Pairwise.nil⟩
  intro _ h; cases h

theorem engine_status_checks_exact {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) :
    (∀ dTau : Rat, dTau < 0 → stepRunChecked clex cg adp cfg vr dTau = .error .invalidArgument) ∧
    (vr.run.status = .active → ∀ dTau : Rat, 0 ≤ dTau →
      stepRunChecked clex cg adp cfg vr dTau = .ok (stepRunCore clex cg adp cfg vr dTau)) ∧
    (vr.run.status = .active → cancelRunChecked cg adp vr = .ok (cancelRunCore cg adp vr)) ∧
    (wakeChannelChecked vr 0 = .error .invalidArgument) ∧
    (vr.run.status = .active → ∀ cid : Nat, cid ≠ 0 →
      wakeChannelChecked vr cid =
        if isOpenWakeTarget vr.run cid then .ok (wakeChannelCore vr cid) else .error .notFound) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro dTau hneg; unfold stepRunChecked; simp [hneg]
  · intro hact dTau hnn; unfold stepRunChecked; simp [Rat.not_lt.mpr hnn, hact]
  · intro hact; unfold cancelRunChecked; simp [hact]
  · unfold wakeChannelChecked; simp
  · intro hact cid hcid; unfold wakeChannelChecked; simp [hcid, hact]
    cases isOpenWakeTarget vr.run cid <;> rfl

/-! ### Inductive Preservation of `ChannelIdInv`, `dTau = 0` Pure Event Drain, and `closedOnOpen` Immediate Close -/

private def IdsValid (nextId : Nat) (ids : List Nat) : Prop :=
  1 ≤ nextId ∧ (∀ cid ∈ ids, 1 ≤ cid ∧ cid < nextId) ∧ ids.Nodup

private theorem idsValid_bump {nextId : Nat} {ids : List Nat} (h : IdsValid nextId ids) :
    IdsValid (nextId + 1) ids :=
  ⟨Nat.le_succ_of_le h.1, fun cid hm => ⟨(h.2.1 cid hm).1, Nat.lt_succ_of_lt (h.2.1 cid hm).2⟩, h.2.2⟩

private theorem nodup_insert_mid : ∀ (L R : List Nat) (a : Nat),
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

private theorem nodup_drop_prefix : ∀ (P S : List Nat), (P ++ S).Nodup → S.Nodup
  | [], _, h => h
  | _ :: ps, S, h => by
    cases h with
    | cons _ htl => exact nodup_drop_prefix ps S htl

private theorem idsValid_snoc_end {nextId : Nat} {A B C : List Nat}
    (h : IdsValid nextId (A ++ B ++ C)) :
    IdsValid (nextId + 1) (A ++ B ++ (C ++ [nextId])) := by
  have h1 : 1 ≤ nextId + 1 := Nat.le_succ_of_le h.1
  have heq : A ++ B ++ (C ++ [nextId]) = (A ++ B ++ C) ++ [nextId] ++ [] := by simp [List.append_assoc]
  rw [heq]
  refine ⟨h1, ?_, ?_⟩
  · intro cid hm
    rw [List.append_nil, List.mem_append, List.mem_singleton] at hm
    cases hm with
    | inl hmem => exact ⟨(h.2.1 cid hmem).1, Nat.lt_succ_of_lt (h.2.1 cid hmem).2⟩
    | inr hmeq => rw [hmeq]; exact ⟨h.1, Nat.lt_succ_self nextId⟩
  · apply nodup_insert_mid (A ++ B ++ C) [] nextId
    · simpa using h.2.2
    · intro x hx he
      rw [List.append_nil] at hx
      exact Nat.lt_irrefl nextId (he ▸ (h.2.1 x hx).2)

private theorem idsValid_snoc_mid {nextId : Nat} {A B C : List Nat}
    (h : IdsValid nextId (A ++ B ++ C)) :
    IdsValid (nextId + 1) (A ++ (B ++ [nextId]) ++ C) := by
  have heq : A ++ (B ++ [nextId]) ++ C = (A ++ B) ++ [nextId] ++ C := by simp [List.append_assoc]
  rw [heq]
  refine ⟨Nat.le_succ_of_le h.1, ?_, ?_⟩
  · intro cid hm
    rw [List.mem_append, List.mem_append, List.mem_singleton] at hm
    rcases hm with (h1 | h2) | h3
    · have hm0 : cid ∈ A ++ B ++ C := List.mem_append_left _ h1
      exact ⟨(h.2.1 cid hm0).1, Nat.lt_succ_of_lt (h.2.1 cid hm0).2⟩
    · rw [h2]; exact ⟨h.1, Nat.lt_succ_self nextId⟩
    · have hm0 : cid ∈ A ++ B ++ C := List.mem_append_right _ h3
      exact ⟨(h.2.1 cid hm0).1, Nat.lt_succ_of_lt (h.2.1 cid hm0).2⟩
  · exact nodup_insert_mid (A ++ B) C nextId h.2.2 (fun x hx he => Nat.lt_irrefl nextId (he ▸ (h.2.1 x hx).2))

private theorem idsValid_snoc_front {nextId : Nat} {A B C : List Nat}
    (h : IdsValid nextId (A ++ B ++ C)) :
    IdsValid (nextId + 1) ((A ++ [nextId]) ++ B ++ C) := by
  have heq0 : A ++ B ++ C = A ++ (B ++ C) := by simp [List.append_assoc]
  have heq1 : (A ++ [nextId]) ++ B ++ C = A ++ [nextId] ++ (B ++ C) := by simp [List.append_assoc]
  rw [heq1]
  refine ⟨Nat.le_succ_of_le h.1, ?_, ?_⟩
  · intro cid hm
    rw [List.mem_append, List.mem_append, List.mem_singleton] at hm
    rcases hm with (h1 | h2) | h3
    · have hm0 : cid ∈ A ++ B ++ C := List.mem_append_left _ (List.mem_append_left _ h1)
      exact ⟨(h.2.1 cid hm0).1, Nat.lt_succ_of_lt (h.2.1 cid hm0).2⟩
    · rw [h2]; exact ⟨h.1, Nat.lt_succ_self nextId⟩
    · rw [heq0] at h
      have hm0 : cid ∈ A ++ (B ++ C) := List.mem_append_right _ h3
      exact ⟨(h.2.1 cid hm0).1, Nat.lt_succ_of_lt (h.2.1 cid hm0).2⟩
  · rw [heq0] at h
    exact nodup_insert_mid A (B ++ C) nextId h.2.2 (fun x hx he => Nat.lt_irrefl nextId (he ▸ (h.2.1 x hx).2))

private theorem emitUnhandled_idsValid {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (nextId : Nat)
    (inIds outIds : List Nat) (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dTau amt : Rat) (locus : Locus)
    (persistKey : Option UnhandledKey) (srcTag : Nat)
    (h : IdsValid nextId (inIds ++ outIds ++ chs.map UnhandledChState.channelId)) :
    let eu := emitUnhandled adp w nextId chs m dTau amt locus persistKey srcTag
    IdsValid eu.2.1 (inIds ++ outIds ++ eu.2.2.map UnhandledChState.channelId) := by
  dsimp only
  unfold emitUnhandled
  split
  · exact h
  · cases persistKey with
    | none => exact idsValid_bump h
    | some key =>
      dsimp only
      split
      · dsimp only
        have hmap : ∀ (eid : Nat),
            (chs.map (fun (c : UnhandledChState nM Locus) =>
              if c.channelId = eid then { c with locus := locus, fedThisTick := true } else c)).map
              UnhandledChState.channelId = chs.map UnhandledChState.channelId := by
          intro eid; rw [List.map_map]
          apply List.map_congr_left
          intro c _; dsimp only [Function.comp]; split <;> rfl
        rw [hmap]; exact h
      · dsimp only
        rw [List.map_append]; exact idsValid_snoc_end h

private theorem refillOutCh_map_id {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w w' : W) (t : Token nM nCV Locus) (tickDt : Rat)
    (cs cs' : List (OutChState nM nC nCV Locus)) (cid : Nat)
    (h : refillOutCh adp w t tickDt cs = some (w', cs', cid)) :
    cs'.map OutChState.channelId = cs.map OutChState.channelId := by
  induction cs generalizing w' cs' cid with
  | nil => cases h
  | cons c cs ih =>
    unfold refillOutCh at h
    split at h
    · cases h; rfl
    · cases hr : refillOutCh adp w t tickDt cs with
      | none => rw [hr] at h; cases h
      | some p => rw [hr] at h; cases h; simp [ih p.1 p.2.1 p.2.2 hr]

private theorem foldl_snoc_map_id {W α : Type} (idOf : α → Nat)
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

private theorem channelIdInv_of_same_ids {nM nC nCV : Nat} {Locus : Type}
    (r1 r2 : RunState nM nC nCV Locus)
    (hn : r2.nextChannelId = r1.nextChannelId)
    (hi : r2.inChannels.map InChState.channelId = r1.inChannels.map InChState.channelId)
    (ho : r2.outChannels.map OutChState.channelId = r1.outChannels.map OutChState.channelId)
    (hu : r2.unhandledChs.map UnhandledChState.channelId = r1.unhandledChs.map UnhandledChState.channelId)
    (h1 : ChannelIdInv r1) : ChannelIdInv r2 := by
  change IdsValid r2.nextChannelId (allRunChannelIds r2)
  unfold allRunChannelIds
  rw [hn, hi, ho, hu]; exact h1

private theorem vrLeakNode_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (v : Fin nCV) (d dt0 : Rat) (ic : Bool)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrLeakNode adp cur v d dt0 ic).run := by
  unfold vrLeakNode; dsimp only; split
  · exact hc
  · exact emitUnhandled_idsValid adp cur.world cur.run.nextChannelId _ _ cur.run.unhandledChs _ _ _ _ _ _ hc

private theorem vrFireFromNode_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus)
    (v : Fin nCV) (amt dt0 : Rat) (loc : Locus) (es : List (CoreEdge nCV)) (ha)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrFireFromNode adp cur v amt dt0 loc es ha).run :=
  emitUnhandled_idsValid adp _ cur.run.nextChannelId _ _ cur.run.unhandledChs _ _ _ _ _ _ hc

private theorem vrFireWhileReady_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (v : Fin nCV) (th rdt : Rat) (cur : VerifiedRun cg W Locus) (fl : Nat)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrFireWhileReady adp v th rdt cur fl).1.run := by
  induction fl generalizing cur with
  | zero => exact hc
  | succ fl ih =>
    unfold vrFireWhileReady; split
    · exact ih _ (vrFireFromNode_cidInv adp cur v th rdt _ _ _ hc)
    · exact hc

private theorem vrConvertHeadHop_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (e : ConvEdge nM Rat) (dt0 : Rat) (ht)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrConvertHeadHop adp cur e dt0 ht).run := by
  unfold vrConvertHeadHop; split
  · rename_i hnil; rcases ht with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
  · exact emitUnhandled_idsValid adp cur.world cur.run.nextChannelId _ _ cur.run.unhandledChs _ _ _ _ _ _ hc

private theorem vrConvertHeadAlong_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (rt : List (ConvEdge nM Rat)) (cur : VerifiedRun cg W Locus) (dt0 : Rat)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrConvertHeadAlong adp cur rt dt0).run := by
  induction rt generalizing cur with
  | nil => exact hc
  | cons e es ih =>
    unfold vrConvertHeadAlong; split
    · exact hc
    · dsimp only; split
      · exact ih _ (vrConvertHeadHop_cidInv adp cur e dt0 _ hc)
      · exact hc

private theorem vrAccumulateHeadToNode_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (dm : DecayModel) (cur : VerifiedRun cg W Locus) (gm : Rat) (ht)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrAccumulateHeadToNode adp dm cur gm ht).run := by
  unfold vrAccumulateHeadToNode; split
  · rename_i hnil; rcases ht with ⟨_, _, heq, _⟩; rw [hnil] at heq; cases heq
  · exact emitUnhandled_idsValid adp cur.world cur.run.nextChannelId _ _ cur.run.unhandledChs _ _ _ _ _ _ hc

private theorem vrRouteHeadInternal_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt0 qe : Rat) (ht)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrRouteHeadInternal adp cur dt0 qe ht).run := by
  unfold vrRouteHeadInternal; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · dsimp only; split
    · exact emitUnhandled_idsValid adp cur.world cur.run.nextChannelId _ _ cur.run.unhandledChs _ _ _ _ _ _ hc
    · exact emitUnhandled_idsValid adp _ cur.run.nextChannelId _ _ cur.run.unhandledChs _ _ _ _ _ _ hc

private theorem vrFeedHeadToOutCh_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (ht)
    (cid0 : Fin nC) (ps : List Rat) (tb : Bandwidth Rat) (ii oi : Nat) (tdt : Rat)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrFeedHeadToOutCh adp cur ht cid0 ps tb ii oi tdt).1.run := by
  unfold vrFeedHeadToOutCh; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · rename_i t ts h
    dsimp only; split
    · rename_i w1 chs' cid href
      exact channelIdInv_of_same_ids cur.run _ rfl rfl
        (refillOutCh_map_id adp cur.world w1 t tdt cur.run.outChannels chs' cid href) rfl hc
    · change IdsValid (cur.run.nextChannelId + 1)
        (cur.run.inChannels.map InChState.channelId ++
         (cur.run.outChannels ++ [_]).map OutChState.channelId ++
         cur.run.unhandledChs.map UnhandledChState.channelId)
      rw [List.map_append]; exact idsValid_snoc_mid hc

private theorem vrSplitHeadToken_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (cur : VerifiedRun cg W Locus) (a1 t0 r2 : Rat) (ht)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrSplitHeadToken cur a1 t0 r2 ht).run := by
  unfold vrSplitHeadToken; split
  · rename_i hnil; rcases ht with ⟨_, _, heq⟩; rw [hnil] at heq; cases heq
  · exact channelIdInv_of_same_ids cur.run _ rfl rfl rfl rfl hc

private theorem vrDecaySingleLifNode_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (cur : VerifiedRun cg W Locus)
    (v : Fin nCV) (th gm t0 tdt : Rat) (hc : ChannelIdInv cur.run) :
    ChannelIdInv (vrDecaySingleLifNode adp cfg cur v th gm t0 tdt).run := by
  unfold vrDecaySingleLifNode; dsimp only; split
  · exact hc
  · split
    · exact vrLeakNode_cidInv adp _ _ _ _ _ (channelIdInv_of_same_ids cur.run _ rfl rfl rfl rfl hc)
    · exact channelIdInv_of_same_ids cur.run _ rfl rfl rfl rfl hc

private theorem vrSettleOutChAt_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus)
    (cid0 : Nat) (dt0 : Rat) (fc wz : Bool) (crd : Rat) (coo : Bool)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrSettleOutChAt adp cur cid0 dt0 fc wz crd coo).run := by
  unfold vrSettleOutChAt vrSettleOutChWorldRun; split
  · exact hc
  · rename_i pre ch suf hsp
    dsimp only
    apply pred_letIn_snd ChannelIdInv; intro outCall _
    apply pred_letIn_snd ChannelIdInv; intro rt1 _
    apply pred_letIn_snd ChannelIdInv; intro rm2 _
    apply pred_letIn_snd ChannelIdInv; intro rt3 _
    apply pred_letIn_snd ChannelIdInv; intro eu2 heu2
    apply pred_letIn_snd ChannelIdInv; intro eu3 heu3
    subst heu3; subst heu2
    have hcs_eq := splitActiveOutCh_eq cid0 cur.run.outChannels pre suf ch hsp
    have hout_map : ∀ (ch1 : OutChState nM nC nCV Locus), ch1.channelId = ch.channelId →
        (pre ++ (ch1 :: suf)).map OutChState.channelId = cur.run.outChannels.map OutChState.channelId := by
      intro ch1 hcid; rw [hcs_eq, List.map_append, List.map_append]; simp [hcid]
    unfold ChannelIdInv allRunChannelIds
    dsimp only
    rw [hout_map]
    · have hfold : ∀ (items : List (Nat × (Locus × Rat))) (acc : W × Nat × List (UnhandledChState nM Locus))
          (m0 : Fin nM) (erDt : Rat) (mc : Bool) (vIdx : Nat) (sk0 : StreamKey),
          IdsValid acc.2.1 (cur.run.inChannels.map InChState.channelId ++ cur.run.outChannels.map OutChState.channelId ++ acc.2.2.map UnhandledChState.channelId) →
          let eu := items.foldl (fun a ip =>
            let mpk := if mc then some (.matchSpill vIdx ip.1 sk0) else none
            emitUnhandled adp a.1 a.2.1 a.2.2 m0 erDt ip.2.2 ip.2.1 mpk cur.run.sourceTag) acc
          IdsValid eu.2.1 (cur.run.inChannels.map InChState.channelId ++ cur.run.outChannels.map OutChState.channelId ++ eu.2.2.map UnhandledChState.channelId) := by
        intro items; induction items with
        | nil => intro _ _ _ _ _ _ ha; exact ha
        | cons q qs ih =>
          intro acc m0 erDt mc vIdx sk0 ha; simp only [List.foldl_cons]
          exact ih _ m0 erDt mc vIdx sk0
            (emitUnhandled_idsValid adp acc.1 acc.2.1 _ _ acc.2.2 m0 erDt q.2.2 q.2.1 _ cur.run.sourceTag ha)
      exact emitUnhandled_idsValid adp _ _ _ _ _ _ _ _ _ _ _
        (hfold _ (_, cur.run.nextChannelId, cur.run.unhandledChs) _ _ _ _ _ hc)
    · rfl

private theorem vrResolveCascade_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (fl : Nat) (cur : VerifiedRun cg W Locus) (tdt : Rat) (hc : ChannelIdInv cur.run) :
    ChannelIdInv (vrResolveCascade clex adp cfg cur tdt fl).1.run := by
  induction fl using Nat.strongRecOn generalizing cur with
  | ind fl ih =>
    cases fl with
    | zero => unfold vrResolveCascade; exact hc
    | succ fl' =>
      unfold vrResolveCascade
      split
      · dsimp only
        split
        · exact hc
        · split
          · split
            · exact ih fl' (Nat.lt_succ_self _) _ (vrFireFromNode_cidInv adp cur _ _ tdt _ _ _ hc)
            · exact hc
          · exact hc
      · dsimp only
        split
        · split
          · exact ih fl' (Nat.lt_succ_self _) _ (vrConvertHeadAlong_cidInv adp _ cur _ hc)
          · exact ih fl' (Nat.lt_succ_self _) _
              (emitUnhandled_idsValid adp cur.world cur.run.nextChannelId _ _ cur.run.unhandledChs _ _ _ _ _ _ hc)
        · split
          · exact ih fl' (Nat.lt_succ_self _) _ (vrRouteHeadInternal_cidInv adp cur _ _ _ hc)
          · cases cfg.stepMode with
            | fixed =>
              exact ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _)) _
                (vrFireWhileReady_cidInv adp _ _ _ _ fl'
                  (vrAccumulateHeadToNode_cidInv adp cfg.decayModel cur _ _ hc))
            | exactSubstep =>
              have hite : ∀ {α : Type} (P : α → Prop) (c : Prop) [Decidable c] (a b : α),
                  P a → P b → P (if c then a else b) := by
                intro α P c _ a b ha hb; by_cases hc : c <;> simp [hc, ha, hb]
              dsimp only
              apply hite (fun (x : VerifiedRun cg W Locus × Nat) => ChannelIdInv x.1.run)
              · apply hite (fun (x : VerifiedRun cg W Locus × Nat) => ChannelIdInv x.1.run)
                · split
                  · apply ih fl' (Nat.lt_succ_self _)
                    apply vrDecaySingleLifNode_cidInv
                    apply vrSplitHeadToken_cidInv; exact hc
                  · split
                    · apply ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _))
                      apply vrFireWhileReady_cidInv
                      apply vrAccumulateHeadToNode_cidInv
                      apply vrDecaySingleLifNode_cidInv
                      apply vrSplitHeadToken_cidInv; exact hc
                    · apply ih fl' (Nat.lt_succ_self _)
                      apply vrDecaySingleLifNode_cidInv
                      apply vrSplitHeadToken_cidInv; exact hc
                · split
                  · apply ih fl' (Nat.lt_succ_self _)
                    apply vrDecaySingleLifNode_cidInv; exact hc
                  · split
                    · apply ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _))
                      apply vrFireWhileReady_cidInv
                      apply vrAccumulateHeadToNode_cidInv
                      apply vrDecaySingleLifNode_cidInv; exact hc
                    · apply ih fl' (Nat.lt_succ_self _)
                      apply vrDecaySingleLifNode_cidInv; exact hc
              · apply ih _ (Nat.lt_succ_of_le (Nat.min_le_right _ _))
                apply vrFireWhileReady_cidInv
                apply vrAccumulateHeadToNode_cidInv; exact hc
          · split
            · exact ih fl' (Nat.lt_succ_self _) _
                (emitUnhandled_idsValid adp cur.world cur.run.nextChannelId _ _ cur.run.unhandledChs _ _ _ _ _ _ hc)
            · exact ih fl' (Nat.lt_succ_self _) _ (vrFeedHeadToOutCh_cidInv adp cur _ _ _ _ _ _ _ hc)

private theorem vrRunStage2Wave_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (wf : Nat) (cur : VerifiedRun cg W Locus) (tdt : Rat) (se : List Nat) (fl : Nat)
    (hc : ChannelIdInv cur.run) :
    ChannelIdInv (vrRunStage2Wave clex adp cfg cur tdt se fl wf).1.run := by
  induction wf generalizing cur se fl with
  | zero => exact hc
  | succ wf ih =>
    unfold vrRunStage2Wave; split
    · exact hc
    · cases cur.run.intBufs.find? _ with
      | some ib =>
        exact ih _ _ _ (vrResolveCascade_cidInv clex adp cfg fl (vrStepOneIntBuf cur ib.edgeId) tdt
          (channelIdInv_of_same_ids cur.run _ rfl rfl rfl rfl hc))
      | none =>
        cases cur.run.outChannels.find? _ with
        | some ch =>
          dsimp only; apply ih; apply vrResolveCascade_cidInv
          split <;> exact vrSettleOutChAt_cidInv adp cur _ _ _ _ _ _ hc
        | none =>
          cases cur.run.outChannels.find? _ with
          | some ch =>
            exact ih _ _ _ (vrResolveCascade_cidInv clex adp cfg (fl - 1) _ tdt
              (vrSettleOutChAt_cidInv adp cur _ _ _ _ _ _ hc))
          | none => exact hc

private theorem vrEnsureInEntriesOpened_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (hinv : ChannelIdInv vr.run) :
    ChannelIdInv (vrEnsureInEntriesOpened adp vr).run := by
  unfold vrEnsureInEntriesOpened; split
  · exact hinv
  · dsimp only
    have h0 : IdsValid vr.run.nextChannelId
        (([] : List (InChState nM nCV Locus)).map InChState.channelId ++
         vr.run.outChannels.map OutChState.channelId ++
         vr.run.unhandledChs.map UnhandledChState.channelId) := by
      refine ⟨hinv.1, ?_, ?_⟩
      · intro cid0 hm
        simp only [List.map_nil, List.nil_append] at hm
        have hm0 : cid0 ∈ allRunChannelIds vr.run := by
          unfold allRunChannelIds; rw [List.append_assoc]; exact List.mem_append_right _ hm
        exact hinv.2.1 cid0 hm0
      · simp only [List.map_nil, List.nil_append]
        have hnd := hinv.2.2
        unfold allRunChannelIds at hnd
        rw [List.append_assoc] at hnd
        exact nodup_drop_prefix _ _ hnd
    generalize cg.inEntries = es
    have hf : ∀ (l : List (InEntryDef nM nCV)) (acc : W × List (InChState nM nCV Locus) × Nat),
        IdsValid acc.2.2 (acc.2.1.map InChState.channelId ++ vr.run.outChannels.map OutChState.channelId ++ vr.run.unhandledChs.map UnhandledChState.channelId) →
        let res := l.foldl (fun (a : W × List (InChState nM nCV Locus) × Nat) p =>
          let cid1 := a.2.2
          let openInfo : ChannelOpenInfo nM nC Locus :=
            { channelId := cid1, direction := .inp, instanceId := p.instanceId, nodeId := p.originNodeId
            , measureId := p.measure, conceptId := none, params := []
            , topologyBandwidth := p.topoB, locus := vr.run.initLocus, sourceTag := vr.run.sourceTag }
          let (w1raw, rep) := adp.openChannel a.1 openInfo
          let w1 := match rep.effectiveB with
            | .finite b => if b < 0 then adp.onDiagnostic w1raw { code := .bandwidthClamped, channelId := cid1 } else w1raw
            | .infinite => w1raw
          let effB := clampBandwidth rep.effectiveB
          let loc1 := rep.newLocus.getD vr.run.initLocus
          let closed0 := rep.shouldClose
          let w2 := if closed0 then adp.closeChannel w1
            { channelId := cid1, direction := .inp, measureId := p.measure
            , conceptId := none, reason := .byWorld, params := [], locus := loc1
            , sourceTag := vr.run.sourceTag } else w1
          let ch : InChState nM nCV Locus :=
            { channelId := cid1, targetNode := p.targetNode, measureId := p.measure
            , effB := effB, locus := loc1, closed := closed0 }
          (w2, a.2.1 ++ [ch], cid1 + 1)) acc
        IdsValid res.2.2 (res.2.1.map InChState.channelId ++ vr.run.outChannels.map OutChState.channelId ++ vr.run.unhandledChs.map UnhandledChState.channelId) := by
      intro l; induction l with
      | nil => intro _ ha; exact ha
      | cons p ps ih =>
        intro acc ha; simp only [List.foldl_cons]
        apply ih; dsimp only
        rw [List.map_append]; exact idsValid_snoc_front ha
    exact hf es (vr.world, [], vr.run.nextChannelId) h0

private theorem vrResetTickFlags_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (cur : VerifiedRun cg W Locus) (dt0 : Rat) (hc : ChannelIdInv cur.run) :
    ChannelIdInv (vrResetTickFlags cur dt0).run :=
  channelIdInv_of_same_ids cur.run (vrResetTickFlags cur dt0).run
    rfl rfl (by dsimp only [vrResetTickFlags]; rw [List.map_map]; rfl)
    (by dsimp only [vrResetTickFlags]; rw [List.map_map]; rfl) hc

private theorem vrWakeInChannels_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (hc : ChannelIdInv cur.run) :
    ChannelIdInv (vrWakeInChannels adp cur).run := by
  unfold vrWakeInChannels; dsimp only
  generalize (cur.run.inChannels.filterMap (fun c => if (!c.closed && c.woken) = true then some c.channelId else none)) = ids
  induction ids generalizing cur with
  | nil => exact hc
  | cons cid1 ids ih =>
    simp only [List.foldl_cons]
    apply ih
    cases cur.run.inChannels.find? _ with
    | none => exact hc
    | some _ =>
      refine channelIdInv_of_same_ids cur.run _ rfl ?_ rfl rfl hc
      dsimp only; rw [List.map_map]
      apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl

private theorem vrStepInChannels_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt0 : Rat) (hc : ChannelIdInv cur.run) :
    ChannelIdInv (vrStepInChannels adp cur dt0).run := by
  unfold vrStepInChannels; dsimp only
  generalize (cur.run.inChannels.filterMap (fun c => if (!c.closed) = true then some c.channelId else none)) = ids
  induction ids generalizing cur with
  | nil => exact hc
  | cons cid1 ids ih =>
    simp only [List.foldl_cons]
    apply ih
    cases cur.run.inChannels.find? _ with
    | none => exact hc
    | some ch =>
      have hmap : ∀ (loc1 : Locus) (isCl : Bool),
          (cur.run.inChannels.map (fun (c : InChState nM nCV Locus) =>
            if c.channelId = cid1 then { c with locus := loc1, closed := isCl, woken := false } else c)).map
            InChState.channelId = cur.run.inChannels.map InChState.channelId := by
        intro loc1 isCl; rw [List.map_map]
        apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl
      have hdite : ∀ (p : Prop) [Decidable p] (c2 : VerifiedRun cg W Locus)
          (tn : Fin nCV) (m0 : Fin nM) (sup : Rat) (loc : Locus) (ic : Bool) (sk : StreamKey) (dt1 : Rat)
          (hfn : p → (0 : Rat) ≤ sup),
          ChannelIdInv c2.run →
          ChannelIdInv (if h : p then vrInflow c2 tn m0 sup loc ic sk dt1 (hfn h) else c2).run := by
        intro p _ c2 tn m0 sup loc ic sk dt1 hfn hc2
        split
        · exact channelIdInv_of_same_ids c2.run _ rfl rfl rfl rfl hc2
        · exact hc2
      dsimp only
      apply hdite
      exact channelIdInv_of_same_ids cur.run _ rfl (hmap _ _) rfl rfl hc

private theorem vrDecayAllNodes_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (cur : VerifiedRun cg W Locus) (dt0 : Rat) (ou : Bool)
    (hc : ChannelIdInv cur.run) : ChannelIdInv (vrDecayAllNodes adp cfg cur dt0 ou).run := by
  unfold vrDecayAllNodes; split
  · exact hc
  · dsimp only
    generalize ((cur.run.inChannels.any (fun c => !c.closed)) ||
      (cur.run.intBufs.any (fun b => decide (b.q > 0))) ||
      (!cur.run.pendingTokens.isEmpty) ||
      (cur.run.outChannels.any (fun c => !c.closed && decide (c.q > 0)))) = ul
    generalize List.finRange nCV = vs
    induction vs generalizing cur with
    | nil => exact hc
    | cons v vs ih =>
      simp only [List.foldl_cons]; apply ih
      generalize (if ou then clampNonneg (dt0 - cur.run.nodeDecayedDt v) else dt0) = effDt
      split
      · exact hc
      · cases cg.nodes v with
        | router _ => exact hc
        | worldOut _ _ _ _ _ _ => exact hc
        | lif _ th gm =>
          by_cases hcond : gm > 0 ∧ cur.run.nodeAcc v > 0 ∧ cur.run.nodeAcc v < th
          · simp only [hcond]
            exact vrLeakNode_cidInv adp cur v _ _ true hc
          · simp only [hcond, ↓reduceIte]
            exact hc

private theorem foldSettleOutCh_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (ids : List Nat) (cur : VerifiedRun cg W Locus)
    (dt0 : Rat) (fc wz : Bool) (crd : Rat) (hc : ChannelIdInv cur.run) :
    ChannelIdInv (ids.foldl (fun c1 cid1 => vrSettleOutChAt adp c1 cid1 dt0 fc wz crd) cur).run := by
  induction ids generalizing cur with
  | nil => exact hc
  | cons cid1 ids ih =>
    simp only [List.foldl_cons]
    exact ih _ (vrSettleOutChAt_cidInv adp cur cid1 dt0 fc wz crd false hc)

private theorem vrCloseDrainedChannels_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt0 : Rat) (hc : ChannelIdInv cur.run) :
    ChannelIdInv (vrCloseDrainedChannels adp cur dt0).run := by
  unfold vrCloseDrainedChannels
  have h1 : ∀ (ids : List Nat),
      let vr1 := ids.foldl (fun c cid => vrSettleOutChAt adp c cid 0 true) cur
      ChannelIdInv vr1.run := fun ids => foldSettleOutCh_cidInv adp ids cur 0 true false 0 hc
  have h2 : ∀ (vr1 : VerifiedRun cg W Locus) (anyAct timeEl tr1 : Bool),
      ChannelIdInv vr1.run →
      let (w', uch') := vr1.run.unhandledChs.foldl
        (fun (acc : W × List (UnhandledChState nM Locus)) u =>
          if !u.closed ∧ (!anyAct || (timeEl && !u.fedThisTick && !tr1)) then
            let w1 := adp.closeChannel acc.1
              { channelId := u.channelId, direction := .out, measureId := u.measureId
              , conceptId := none, reason := .depleted, params := [], locus := u.locus
              , sourceTag := vr1.run.sourceTag }
            (w1, acc.2 ++ [{ u with closed := true }])
          else (acc.1, acc.2 ++ [u])) (vr1.world, [])
      ChannelIdInv ({ world := w', run := { vr1.run with unhandledChs := uch' }, inv := vr1.inv } : VerifiedRun cg W Locus).run := by
    intro vr1 anyAct timeEl tr1 hc1
    dsimp only
    refine channelIdInv_of_same_ids vr1.run _ rfl rfl rfl ?_ hc1
    dsimp only
    simpa using foldl_snoc_map_id UnhandledChState.channelId _
      (fun acc u => by split; exact ⟨{ u with closed := true }, rfl, rfl⟩; exact ⟨u, rfl, rfl⟩) vr1.run.unhandledChs vr1.world []
  exact h2 _ _ _ _ (h1 _)

private theorem vrCheckTerminationAndFlush_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (hc : ChannelIdInv cur.run) :
    ChannelIdInv (vrCheckTerminationAndFlush adp cur).run := by
  unfold vrCheckTerminationAndFlush; dsimp only; split
  · exact hc
  · have hfl : ∀ (vs : List (Fin nCV)) (c0 : VerifiedRun cg W Locus),
        ChannelIdInv c0.run →
        ChannelIdInv (vs.foldl (fun c1 v => if c1.run.nodeAcc v > 0 then vrLeakNode adp c1 v (c1.run.nodeAcc v) 0 false else c1) c0).run := by
      intro vs; induction vs with
      | nil => intro _ h0; exact h0
      | cons v vs ih =>
        intro c0 h0; simp only [List.foldl_cons]; apply ih
        split
        · exact vrLeakNode_cidInv adp c0 v _ 0 false h0
        · exact h0
    exact channelIdInv_of_same_ids _ _ rfl rfl rfl rfl (hfl (List.finRange nCV) cur hc)

private theorem vrWakeOutChannels_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cur : VerifiedRun cg W Locus) (dt : Rat) (hc : ChannelIdInv cur.run) :
    ChannelIdInv (vrWakeOutChannels adp cur dt).run :=
  foldSettleOutCh_cidInv adp _ cur 0 false true dt hc

private theorem vrEmitMaxActDiag_cidInv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (se : List Nat) (ff : Nat) (vraw : VerifiedRun cg W Locus)
    (hc : ChannelIdInv vraw.run) : ChannelIdInv (vrEmitMaxActDiag adp se ff vraw).run := by
  unfold vrEmitMaxActDiag; dsimp only; split <;> exact hc

private theorem stepRunStage0_cidInv {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus) (dt : Rat)
    (hc : ChannelIdInv vr.run) : ChannelIdInv (stepRunStage0 clex adp cfg vr dt).1.run :=
  vrResolveCascade_cidInv clex adp cfg _ _ dt
    (vrWakeOutChannels_cidInv adp _ dt
      (vrWakeInChannels_cidInv adp _
        (vrResetTickFlags_cidInv _ dt
          (vrEnsureInEntriesOpened_cidInv adp vr hc))))

private theorem stepRunStage1_cidInv {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig) (p0 : VerifiedRun cg W Locus × Nat) (dt : Rat)
    (hc : ChannelIdInv p0.1.run) : ChannelIdInv (stepRunStage1 clex adp cfg p0 dt).1.run := by
  unfold stepRunStage1
  have h1 := vrStepInChannels_cidInv adp p0.1 dt hc
  cases cfg.stepMode with
  | fixed =>
    exact vrResolveCascade_cidInv clex adp cfg p0.2 _ dt (vrDecayAllNodes_cidInv adp cfg _ dt false h1)
  | exactSubstep =>
    exact vrResolveCascade_cidInv clex adp cfg p0.2 _ dt h1

private theorem stepRunStage2_cidInv {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig) (p1 : VerifiedRun cg W Locus × Nat) (dt : Rat)
    (hc : ChannelIdInv p1.1.run) : ChannelIdInv (stepRunStage2 clex adp cfg p1 dt).run := by
  unfold stepRunStage2; dsimp only
  apply vrEmitMaxActDiag_cidInv
  cases cfg.stepMode with
  | fixed =>
    exact vrResolveCascade_cidInv clex adp cfg _ _ dt
      (vrRunStage2Wave_cidInv clex adp cfg _ p1.1 dt [] p1.2 hc)
  | exactSubstep =>
    exact vrDecayAllNodes_cidInv adp cfg _ dt true
      (vrResolveCascade_cidInv clex adp cfg _ _ dt
        (vrRunStage2Wave_cidInv clex adp cfg _ p1.1 dt [] p1.2 hc))

/-- **Theorem (`engine_lifecycle_preserves_channelIdInv`)**:
    1-based monotonic, collision-free `ChannelIdInv` is inductively preserved by
    `wakeChannelCore`, `stepRunCore`, and `cancelRunCore` across all arbitrary execution traces! -/
theorem engine_lifecycle_preserves_channelIdInv {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (hinv : ChannelIdInv vr.run)
    (dTau : Rat) (cid : Nat) :
    ChannelIdInv (wakeChannelCore vr cid).run ∧
    ChannelIdInv (stepRunCore clex cg adp cfg vr dTau).run ∧
    ChannelIdInv (cancelRunCore cg adp vr).run := by
  have hWake : ChannelIdInv (wakeChannelCore vr cid).run := by
    unfold wakeChannelCore; split
    · exact hinv
    · refine channelIdInv_of_same_ids vr.run _ rfl ?_ ?_ rfl hinv
      · dsimp only; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl
      · dsimp only; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl
  have hCancel : ChannelIdInv (cancelRunCore cg adp vr).run := by
    unfold cancelRunCore; split
    · exact hinv
    · refine channelIdInv_of_same_ids vr.run _ rfl ?_ ?_ ?_ hinv
      · simpa using foldl_snoc_map_id InChState.channelId _
          (fun acc c => by split; exact ⟨{ c with closed := true, woken := false }, rfl, rfl⟩; exact ⟨c, rfl, rfl⟩) vr.run.inChannels vr.world []
      · simpa using foldl_snoc_map_id OutChState.channelId _
          (fun acc c => by split; exact ⟨{ c with closed := true, woken := false }, rfl, rfl⟩; exact ⟨c, rfl, rfl⟩) vr.run.outChannels _ []
      · simpa using foldl_snoc_map_id UnhandledChState.channelId _
          (fun acc u => by split; exact ⟨{ u with closed := true }, rfl, rfl⟩; exact ⟨u, rfl, rfl⟩) vr.run.unhandledChs _ []
  have hStep : ChannelIdInv (stepRunCore clex cg adp cfg vr dTau).run := by
    unfold stepRunCore; split
    · exact hinv
    · exact vrCheckTerminationAndFlush_cidInv adp _
        (vrCloseDrainedChannels_cidInv adp _ _
          (stepRunStage2_cidInv clex adp cfg _ _
            (stepRunStage1_cidInv clex adp cfg _ _
              (stepRunStage0_cidInv clex adp cfg vr _ hinv))))
  exact ⟨hWake, hStep, hCancel⟩

/-- **Theorem (`engine_dt_zero_no_decay_or_finite_drain`)**:
    When `dTau ≤ 0`, `vrDecayAllNodes` is an exact identity (`zero` leak on all `.lif` nodes),
    and every finite-bandwidth channel/buffer (`Bandwidth.finite b`) slices `0` measure at `dt = 0`! -/
theorem engine_dt_zero_no_decay_or_finite_drain {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (dTau : Rat) (hd0 : dTau ≤ 0) (onlyUnvisited : Bool) (q b : Rat) (hq : 0 ≤ q) :
    vrDecayAllNodes adp cfg vr dTau onlyUnvisited = vr ∧
    sliceQty q 0 (Bandwidth.finite b) = 0 := by
  refine ⟨?_, ?_⟩
  · unfold vrDecayAllNodes; simp [hd0]
  · change fmin q (b * 0) = 0
    rw [Rat.mul_zero]
    exact fmin_eq_right (α := Rat) hq

/-- Replace `adp.stepChannel` on ALL `conceptId = some c` channels with a pure `(w, {})` no-op. -/
def adapterNoConceptStep {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) : Adapter nM nC W Locus :=
  { adp with stepChannel := fun w info => if info.conceptId.isSome then (w, {}) else adp.stepChannel w info }

/-- **Theorem (`engine_closedOnOpen_skips_concept_step`)**:
    When an `OUT(concept)` channel is closed immediately inside `openChannel` (`closedOnOpen = true`),
    `vrSettleOutChAt` is **100% invariant under replacing `adp.stepChannel` on all concept channels with a no-op**
    (proving `stepChannel` is NEVER invoked on that concept channel!) and absorbs `0` measure into `ledger.absorbed`! -/
theorem engine_closedOnOpen_skips_concept_step {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) (cid : Nat) (dTau : Rat) (fc wz : Bool) (crd : Rat) :
    let res := vrSettleOutChAt adp vr cid dTau fc wz crd true
    let resNoStep := vrSettleOutChAt (adapterNoConceptStep adp) vr cid dTau fc wz crd true
    res.world = resNoStep.world ∧
    res.run = resNoStep.run ∧
    ∀ m : Fin nM, (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed := by
  have hEmitEq : ∀ (w : W) (nid : Nat) (chs : List (UnhandledChState nM Locus))
      (m0 : Fin nM) (dt amt : Rat) (loc : Locus) (pk : Option UnhandledKey) (st : Nat),
      emitUnhandled adp w nid chs m0 dt amt loc pk st =
      emitUnhandled (adapterNoConceptStep adp) w nid chs m0 dt amt loc pk st := by
    intro w nid chs m0 dt amt loc pk st
    unfold emitUnhandled adapterNoConceptStep
    split
    · rfl
    · cases pk with
      | none => rfl
      | some key => rfl
  have hAddBufEq : ∀ (w : W) (eid : Nat) (m0 : Fin nM) (sh : Rat) (loc : Locus) (rdt : Rat) (bs : List (IntBuf nM nCV Locus)),
      addToIntBuf adp w eid m0 sh loc rdt bs = addToIntBuf (adapterNoConceptStep adp) w eid m0 sh loc rdt bs := by
    intro w eid m0 sh loc rdt bs
    induction bs generalizing w with
    | nil => rfl
    | cons ib ibs ih =>
      unfold addToIntBuf; split
      · rfl
      · rw [ih]
  have hRouteEq : ∀ (w : W) (m0 : Fin nM) (loc : Locus) (ic : Bool) (sk : StreamKey) (rdt : Rat)
      (al : List (CoreEdge nCV × Rat)) (bs : List (IntBuf nM nCV Locus)) (ts : List (Token nM nCV Locus)) (zh : Nat),
      routeAllocated adp w m0 loc ic sk rdt al bs ts zh =
      routeAllocated (adapterNoConceptStep adp) w m0 loc ic sk rdt al bs ts zh := by
    intro w m0 loc ic sk rdt al
    induction al generalizing w with
    | nil => intros; rfl
    | cons p rest ih =>
      intro bs ts zh; rcases p with ⟨e, sh⟩
      simp only [routeAllocated]; split
      · exact ih w bs ts zh
      · cases e.bandwidth with
        | infinite => exact ih w bs _ zh
        | finite _ =>
          rw [hAddBufEq]
          cases addToIntBuf (adapterNoConceptStep adp) w e.edgeId m0 sh loc rdt bs <;> exact ih _ _ _ zh
  have hMatchEq : ∀ (w : W) (m0 : Fin nM) (ic : Bool) (sk : StreamKey) (rdt : Rat) (mes : List (CoreEdge nCV))
      (items : List (MatchReport Locus × Rat)) (bs : List (IntBuf nM nCV Locus)) (ts : List (Token nM nCV Locus)),
      routeMatchList adp w m0 ic sk rdt mes items bs ts =
      routeMatchList (adapterNoConceptStep adp) w m0 ic sk rdt mes items bs ts := by
    intro w m0 ic sk rdt mes items
    induction items generalizing w with
    | nil => intros; rfl
    | cons item rest ih =>
      intro bs ts; rcases item with ⟨rep, mu⟩
      simp only [routeMatchList, hRouteEq, ih]
  have hEmitFn : @emitUnhandled nM nC W Locus adp = @emitUnhandled nM nC W Locus (adapterNoConceptStep adp) := by
    funext w nid chs m0 dt amt loc pk st; exact hEmitEq w nid chs m0 dt amt loc pk st
  have hRouteFn : @routeAllocated nM nC nCV W Locus adp = @routeAllocated nM nC nCV W Locus (adapterNoConceptStep adp) := by
    funext w m0 loc ic sk rdt al bs ts zh; exact hRouteEq w m0 loc ic sk rdt al bs ts zh
  have hMatchFn : @routeMatchList nM nC nCV W Locus adp = @routeMatchList nM nC nCV W Locus (adapterNoConceptStep adp) := by
    funext w m0 ic sk rdt mes items bs ts; exact hMatchEq w m0 ic sk rdt mes items bs ts
  have hCloseFn : (adapterNoConceptStep adp).closeChannel = adp.closeChannel := rfl
  dsimp only
  unfold vrSettleOutChAt
  split
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  · rename_i pre ch suf hsp
    have hWR :
        vrSettleOutChWorldRun adp vr pre ch suf dTau fc wz crd true =
        vrSettleOutChWorldRun (adapterNoConceptStep adp) vr pre ch suf dTau fc wz crd true := by
      unfold vrSettleOutChWorldRun
      simp (config := { zeta := false }) only [vrCallOutStep, ↓reduceIte]
      rw [hRouteFn, hMatchFn, hEmitFn, hCloseFn]
    refine ⟨congrArg Prod.fst hWR, congrArg Prod.snd hWR, ?_⟩
    · intro m
      dsimp only
      unfold vrSettleOutChWorldRun
      dsimp only
      apply absorbed_letIn_snd; intro outCall houtCall
      apply absorbed_letIn_snd; intro rt1 _
      apply absorbed_letIn_snd; intro rm2 _
      apply absorbed_letIn_snd; intro rt3 _
      apply absorbed_letIn_snd; intro eu2 _
      apply absorbed_letIn_snd; intro eu3 _
      subst houtCall
      have hcons0 : fclamp ({} : StepReply Locus).amount 0
          ((1 - fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1) *
           sliceQty ch.q 0 (Bandwidth.finite 0)) = 0 := by
        have h0 : ({} : StepReply Locus).amount = 0 := rfl
        have hsq0 : sliceQty ch.q 0 (Bandwidth.finite 0) = 0 := by
          change fmin ch.q ((0 : Rat) * 0) = 0
          rw [Rat.mul_zero]
          have hch_mem : ch ∈ vr.run.outChannels := by
            rw [splitActiveOutCh_eq cid vr.run.outChannels pre suf ch hsp, List.mem_append]
            exact Or.inr (List.Mem.head _)
          exact fmin_eq_right (α := Rat) (vr.inv.2.2.1.2.2.1 ch hch_mem)
        rw [h0, hsq0, Rat.mul_zero]
        exact fclamp_eq_self (α := Rat) Rat.le_refl Rat.le_refl
      dsimp only [vrCallOutStep, ledgerWorldSettle]
      by_cases hm : m = ch.measureId
      · rw [hm]; simp only [↓reduceIte, Bool.true_or]
        change (vr.run.ledger ch.measureId).absorbed + fclamp ({} : StepReply Locus).amount 0
          ((1 - fclamp (cleanWeightSum (coreExitEdges cg ch.nodeId .flow)) 0 1) *
           sliceQty ch.q 0 (Bandwidth.finite 0)) = (vr.run.ledger ch.measureId).absorbed
        rw [hcons0, Rat.add_zero]
      · simp [hm]

end OGMR
